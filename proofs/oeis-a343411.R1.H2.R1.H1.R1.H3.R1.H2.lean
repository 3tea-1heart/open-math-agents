import OMAReductions.R_oeis_a343411_R1_H2_R1_H1_R1_H3_R1

/-!
For each residue r modulo 128 with r % 4 = 2 the bit numbered b certifies the value
1000000000 + r - 128b. Combine the two floor terms first, shifting the longer
row by each member of the shorter one. Use row pairs with at least one group of
size 26 or larger. For x divisible by four we use the larger selection
with threshold 10, since each such pair is reused more often.
Then add even cubes and powers of two
with exponent at least seven. The final 14611 tuples are packed in 37-bit
fields. A kernel check for each residue covers 3515626 consecutive quotients,
including the boundary on either side if the residue extends past the interval.

Source: https://oeis.org/A343411 (Zhi-Wei Sun, numerical verification by Giovanni Resta).
The checker is adapted from @para1lel's proof for residue 1 modulo 4, building on
the reversed bitsets of @Ho2ru and @teeverc and the packed tuples of @sunidhiashtekar.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a343411.R1.H2.R1.H1.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/181335 (via LTS Wiki)
-- Credit: @para1lel (original verifier), @Falcury (adaptation and new tables)
-/

namespace CubeStrips

private def collect (f : ℕ → ℕ) (base : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, p => if p = 0 then 0 else f (p % base) ||| collect f base k (p / base)

private theorem collect_sound {f : ℕ → ℕ} {base k p b : ℕ}
    (h : (collect f base k p).testBit b = true) : ∃ j, (f j).testBit b = true := by
  induction k generalizing p with
  | zero => simp [collect] at h
  | succ k ih =>
    rw [collect] at h
    split at h
    · simp at h
    · rw [Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (fun hv => ⟨_, hv⟩) ih

/-- With entries in increasing order the two subtrees have short bitsets.
The bound at each leaf is checked, so the order itself need not be trusted. -/
private def tree (f : ℕ → ℕ) (width r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, top, p =>
    let v := f (p % (1 <<< width))
    if v % 128 = r ∧ v / 128 ≤ top then 1 <<< (top - v / 128) else 0
  | d+1, top, p =>
    let len := width <<< d
    let v := f ((p >>> (len-width)) % (1 <<< width))
    let mid := min top (if p >>> len = 0 then top else v / 128)
    let left := tree f width r d mid (p % (1 <<< len))
    let right := p >>> len
    (left <<< (top-mid)) ||| (if right = 0 then 0 else tree f width r d top right)

private theorem tree_sound {f : ℕ → ℕ} {width r d top p b : ℕ}
    (h : (tree f width r d top p).testBit b = true) :
    ∃ i, f i + 128*b = 128*top + r := by
  induction d generalizing top p b with
  | zero =>
    rw [tree] at h
    split at h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h.2
      exact ⟨p % (1 <<< width), by omega⟩
    · simp at h
  | succ d ih =>
    rw [tree] at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hl | hr
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hl
      obtain ⟨i, hi⟩ := ih hl.2
      exact ⟨i, by omega⟩
    · split at hr
      · simp at hr
      · exact ih hr

private def Y (i : ℕ) : ℕ := (i+1)^3 / 2
private def Z (i : ℕ) : ℕ := (i+1)^3 / 3
private def X (i : ℕ) : ℕ := (i+1)^3

private structure Row (f : ℕ → ℕ) where
  rem : ℕ
  bits : ℕ
  sound : ∀ b, bits.testBit b = true → ∃ j, f j + 128*b = 1000000000 + rem

private def mkRow (f : ℕ → ℕ) (r p : ℕ) : Row f where
  rem := r
  bits := tree f 11 r 8 7812500 p
  sound := by
    intro b h
    exact tree_sound h

private def moved (word s r v : ℕ) : ℕ :=
  if (v+s) % 128 = r then word >>> ((v+s) / 128) else 0

private theorem moved_sound {word s r v b : ℕ} (h : (moved word s r v).testBit b = true) :
    ∃ c, word.testBit c = true ∧ ∀ a, a + 128*c = 1000000000 + s →
      a + v + 128*b = 1000000000 + r := by
  unfold moved at h
  split at h
  · rw [Nat.testBit_shiftRight] at h
    exact ⟨_, h, by omega⟩
  · simp at h

private def joinRows {f : ℕ → ℕ} (g : ℕ → ℕ) (r : ℕ) (a : Row f) (p : ℕ) : ℕ :=
  collect (fun j => moved a.bits a.rem r (g j)) 2048 160 p

private theorem joinRows_sound {f g : ℕ → ℕ} {a : Row f} {r p b : ℕ}
    (h : (joinRows g r a p).testBit b = true) :
    ∃ i j, f i + g j + 128*b = 1000000000 + r := by
  obtain ⟨j, hj⟩ := collect_sound h
  obtain ⟨c, hc, add⟩ := moved_sound hj
  obtain ⟨i, hi⟩ := a.sound c hc
  exact ⟨i, j, add _ hi⟩


private def powers : ℕ := 0x5ab49ca307b9ac5a928398a418820
private def pairRep (a : ℕ) : Prop := ∃ y z, Y y + Z z = a
private def sumRep (a : ℕ) : Prop := ∃ x y z, X x + Y y + Z z = a

private structure Strip (P : ℕ → Prop) (r : ℕ) where
  bits : ℕ
  sound : ∀ b, bits.testBit b = true → ∃ a, P a ∧ a + 128*b = 1000000000 + r

private def fromY (r : ℕ) (row : Row Y) (p : ℕ) : Strip pairRep r where
  bits := joinRows Z r row p
  sound := by
    intro b h
    obtain ⟨y,z,hv⟩ := joinRows_sound h
    exact ⟨_, ⟨y,z,rfl⟩, hv⟩

private def fromZ (r : ℕ) (row : Row Z) (p : ℕ) : Strip pairRep r where
  bits := joinRows Y r row p
  sound := by
    intro b h
    obtain ⟨z,y,hv⟩ := joinRows_sound h
    rw [Nat.add_comm (Z z)] at hv
    exact ⟨_, ⟨y,z,rfl⟩, hv⟩

private def gather {P : ℕ → Prop} {r : ℕ} : List (Strip P r) → ℕ
  | [] => 0
  | a::as => a.bits ||| gather as

private theorem gather_sound {P : ℕ → Prop} {r b : ℕ} {l : List (Strip P r)}
    (h : (gather l).testBit b = true) : ∃ v, P v ∧ v + 128*b = 1000000000 + r := by
  induction l with
  | nil => simp [gather] at h
  | cons a l ih =>
    rw [gather, Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim (a.sound _) ih

private def shiftX (r : ℕ) {s : ℕ} (pairs : List (Strip pairRep s)) (p : ℕ) : Strip sumRep r where
  bits := collect (fun i => moved (gather pairs) s r (X i)) 2048 125 p
  sound := by
    intro b h
    obtain ⟨i,hi⟩ := collect_sound h
    obtain ⟨c,hc,add⟩ := moved_sound hi
    obtain ⟨a,⟨y,z,ha⟩,hv⟩ := gather_sound hc
    have hsum := add a hv
    refine ⟨X i + Y y + Z z, ⟨i,y,z,rfl⟩, ?_⟩
    omega

private def regular {r : ℕ} (rows : List (Strip sumRep r)) : ℕ :=
  collect (fun w => gather rows >>> (2^w)) 32 23 powers

private def represented (n : ℕ) : Prop :=
  ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^3 + y^3/2 + z^3/3 + 2^w = n

private theorem regular_sound {r b n : ℕ} {rows : List (Strip sumRep r)}
    (he : n + 128*b = 1000000000 + r) (h : (regular rows).testBit b = true) : represented n := by
  obtain ⟨w, hw⟩ := collect_sound h
  rw [Nat.testBit_shiftRight] at hw
  obtain ⟨a,⟨x,y,z,ha⟩,hsum⟩ := gather_sound hw
  refine ⟨x+1,y+1,z+1,w+7, Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, ?_⟩
  change X x + Y y + Z z + 2^(w+7) = n
  rw [pow_add, show (2:ℕ)^7 = 128 by decide]
  omega

private def extra (v : ℕ) : ℕ :=
  X (v%1024) + Y (v/1024%2048) + Z (v/2097152%2048) + 2^(v/4294967296)

private def checked {r : ℕ} (rows : List (Strip sumRep r)) (p : ℕ) : Prop :=
  let patches := tree extra 37 r 11 7812500 p
  let mask := 2^3515626 - 1
  (regular rows ||| patches) &&& mask = mask

private def goal (r : ℕ) : Prop := ∀ n : ℕ, 550000000 < n → n ≤ 1000000000 →
    n % 4 = 2 → n % 128 = r → represented n

private theorem of_checked {r : ℕ} (rows : List (Strip sumRep r)) (p : ℕ)
    (h : checked rows p) : goal r := by
  intro n lo hi hpos hr
  let b := 7812500 - n/128
  have he : n + 128*b = 1000000000 + r := by dsimp [b]; omega
  have hb : b < 3515626 := by unfold b; omega
  have hm : ((2^3515626-1 : ℕ).testBit b) = true := by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact hb
  unfold checked at h
  have hbit := congrArg (fun w : ℕ => w.testBit b) h
  rw [Nat.testBit_and, hm, Bool.and_true, Nat.testBit_or, Bool.or_eq_true] at hbit
  rcases hbit with hit | hit
  · exact regular_sound he hit
  · obtain ⟨j, hval⟩ := tree_sound hit
    change extra j + 128*b = 1000000000 + r at hval
    exact ⟨j%1024+1, j/1024%2048+1, j/2097152%2048+1, j/4294967296,
      Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, Nat.add_right_cancel (hval.trans he.symm)⟩

private def rowY0 := mkRow Y 0 0x273cdf9af33e63cbf96f2be53c9f92f23e43c7f8ef1be33c5f8af13e23c3f86f0be13c1f82f03e03c007fefddf7be77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b07600bfd7baef5ceb7d6bacf58eafd5baaf54ea7d4ba8f50e9fd3ba6f4ce97d2ba4f48e8fd1ba2f44e87d0ba0f40e800ff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c800ff1ee3bc738df1ae33c638bf16e2bc5389f12e23c4387f0ee1bc3385f0ae13c2383f06e0bc1381f02e03c03800
private def z2 := 0xb435068b4e1903085e0b966c2c0550a4142c784c092118225830801
private def rowZ0 := mkRow Z 0 0xb3f61eb7d57a7f49e87cf79bf31e57c979011fe33c4f86f07e03bef7aeefdd3b8f6eed7da3b2f62ec017fae759eadd4fa874de95d1fa2741e7dcef9c735e65cc017f2ce53c9b91f20e3bc6b8bf14e23c3b85f08e0bc0b800
private def y2 := 0x45c6b8970ae05c
private def rowZ106 := mkRow Z 106 0x166ec1d6baa74ee91d0b9e736e61cab9271ee31c4b87d0ce0dc037d6f4dddba3716dcdadb43656c4d7dae3596af959a9b5069ad29a3b44682cf99db3866acc997b2c652c9f13323640c758d317628c458730b610c15813
private def y24 := 0x41062084088010
private def rowY32 := mkRow Y 32 0x9c734e61cc096728e49c838e718e29c4386708e09c037e6f8de9bc3780ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586b0159aa3526a0d39a634a690d19a2342680cf99e33a670ce01b334664cc19732c654ca193324644c818f31c634c618c016628c498830e618c2984306608c09803
private def z98 := 0x15daaccf99330e5fb3d96f2c655ca764b27e4cc9391ec3643c819
private def rowZ85 := mkRow Z 85 0xb2f602bfd7eacf53e9bd1fa0f3be6bcbf94f23e3bc5f88f0be0bc007feff9f3bcf76ee7dc3b6f6aecfd93b0f5eeb7d63aaf52ea013fa7e4ce93d1ba1f40e7bceb9bf34e63cbb95f28e4bc8b9001fe3f8738cf16e27c4386f0ae0fc1380f
private def y45 := 0x4c2784b08e10c2
private def rowZ64 := mkRow Z 64 0xb275eeb1d4ba814ce8dd039d734e5dca39171ce2dc4385704dfdbe3796f01d9b9b706dada9b3b646c2d79adb586aad49a7b4c692d2023343680cf59d337668cc59732b650c959131f638c658c016626c4186b0a60ec1180b
private def y66 := 0x4dc7b8b70ee0dc
private def rowZ42 := mkRow Z 42 0xb1f5deafd47a5f45e7fcfe9cf33e5bc9f90f1be2bc3f84f03dfbbdf78eebdcbb7f6fcd9da7b3763ec1d77ad757ea9d47a774be91d17a173fe7f8f39cf36e67cc396f2ae4fc9390f1ee37c638af12e1fc3f06709e0dc0f807
private def y88 := 0x490720a40c8090
private def rowY96 := mkRow Y 96 0x136e65cbb95726e45c7b8d716e25c408770ae0dc0b7f6fadedbcb776eadcdb8b6f6dadadb4b680ced95b1b616bed75adb596aed55a9b5169ed35a5b4969011da2b43682cfd9eb3b672cdd9ab33662cbd96b2b652ca013b25646c858fb1d636c658bb15626c4587b0d616c258400760ac0d80b
private def z34 := 0x162694cc996d1a604ba9692cd974a89452724db1692122a424836
private def rowZ21 := mkRow Z 21 0xb175ceadd43a5744e7dce39973025f4b393720e35c5387708e05bf37b6f0dd5b936f6d8da5b4067cccd8db035d6b4d5daa35169cd2da4345684cfd9e3396700df1b333660cb595327648c858f31b630c558930f618c2584007c0cc0d803
private def y109 := 0x442684908a1042
private def pairs2_0 := ([
    fromY 2 rowY0 z2,
    fromZ 2 rowZ0 y2,
    fromZ 2 rowZ106 y24,
    fromY 2 rowY32 z98,
    fromZ 2 rowZ85 y45,
    fromZ 2 rowZ64 y66,
    fromZ 2 rowZ42 y88,
    fromY 2 rowY96 z34,
    fromZ 2 rowZ21 y109] : List (Strip pairRep 2))
private def z6 := 0x954ca8d502a
private def y6 := 0x4b4768ad0da0b4
private def y28 := 0x95b1b616c287daeb5b6b2d650bb556a6d45a8a0f69ad2da4b4940ed15a1b416828
private def z102 := 0xa14e290508a
private def y49 := 0x49a734a68cd09a
private def y70 := 0x4346688d09a034
private def y92 := 0x4cd95123626c0d79aea1c6b4d61ab355428d49a834e69a831a534868cd1502342680d
private def z38 := 0x11296514a
private def y113 := 0x41a6348688d01a
private def pairs6_0 := ([
    fromY 6 rowY0 z6,
    fromZ 6 rowZ0 y6,
    fromZ 6 rowZ106 y28,
    fromY 6 rowY32 z102,
    fromZ 6 rowZ85 y49,
    fromZ 6 rowZ64 y70,
    fromZ 6 rowZ42 y92,
    fromY 6 rowY96 z38,
    fromZ 6 rowZ21 y113] : List (Strip pairRep 6))
private def z10 := 0xabcf792f0de
private def y10 := 0x48c718a30c608c
private def z106 := 0x166ec1d6baa74ee91d0b9e736e61cab9271ee31c4b87d0ce0dc037d6f4dddba3716dcdadb43656c4d7dae3596af959a9b5069ad29a3b44682cf99db3866acc997b2c652c9f13323640c758d317628c458730b610c15813
private def y53 := 0x7e4bc8f90f2
private def y74 := 0x40c6188308600c
private def z42 := 0xb1f5deafd47a5f45e7fcfe9cf33e5bc9f90f1be2bc3f84f03dfbbdf78eebdcbb7f6fcd9da7b3763ec1d77ad757ea9d47a774be91d17a173fe7f8f39cf36e67cc396f2ae4fc9390f1ee37c638af12e1fc3f06709e0dc0f807
private def y117 := 0x4726e49c8b9072
private def pairs10_0 := ([
    fromY 10 rowY0 z10,
    fromZ 10 rowZ0 y10,
    fromY 10 rowY32 z106,
    fromZ 10 rowZ85 y53,
    fromZ 10 rowZ64 y74,
    fromY 10 rowY96 z42,
    fromZ 10 rowZ21 y117] : List (Strip pairRep 10))
private def z14 := 0x10c959132
private def y14 := 0x4e47c8b90f20e4
private def z110 := 0x924c48c9012
private def y36 := 0x9b12c638c317e2f61d8b71662bc56c2b14e28c4f89d83625c4988f11b02c438831
private def y57 := 0x4ca794b28e50ca
private def y78 := 0x4646c8990b2064
private def z46 := 0xaa4f49290d2
private def y100 := 0x4d192316228c117a2e45ac351622b4548a584a2844e89912b0544888d112216028811
private def y121 := 0x44a694928a504a
private def pairs14_0 := ([
    fromY 14 rowY0 z14,
    fromZ 14 rowZ0 y14,
    fromY 14 rowY32 z110,
    fromZ 14 rowZ106 y36,
    fromZ 14 rowZ85 y57,
    fromZ 14 rowZ64 y78,
    fromY 14 rowY96 z46,
    fromZ 14 rowZ42 y100,
    fromZ 14 rowZ21 y121] : List (Strip pairRep 14))
private def z18 := 0x2a6ced91b0b6133cd6dac3556aa649a7b4c692d24c3343680d
private def y18 := 0x4bc778af0de0bc
private def z114 := 0x159682ca590d115f2b8564ac1962a6540a694c31451ca21412806
private def y40 := 0x4706e09c0b8070
private def y61 := 0x42264488891022
private def y82 := 0x43c6788f09e03c
private def z50 := 0x1656a35359ab1d60abc676ad557aa9548c8d4ea97522a3185a855
private def y104 := 0x7e0bc0f80f0
private def y125 := 0x4a2744a88d10a2
private def pairs18_0 := ([
    fromY 18 rowY0 z18,
    fromZ 18 rowZ0 y18,
    fromY 18 rowY32 z114,
    fromZ 18 rowZ106 y40,
    fromZ 18 rowZ85 y61,
    fromZ 18 rowZ64 y82,
    fromY 18 rowY96 z50,
    fromZ 18 rowZ42 y104,
    fromZ 18 rowZ21 y125] : List (Strip pairRep 18))
private def z22 := 0xa74ee91d0ba
private def y1 := 0x47a6f49e8bd07a
private def y22 := 0x4146288508a014
private def z118 := 0xb350694d11a
private def y44 := 0x4e594b22232c257cae95c436564ab9552a884ca894f29a5310594928e514a22032825
private def y65 := 0x7f4be8fd0fa
private def y86 := 0x494728a50ca094
private def z54 := 0x9b4d68ed05a
private def y108 := 0x4c590b1160440578ae15a2b0860ab1542a45410814e298528a420828c510a11404005
private def pairs22_0 := ([
    fromY 22 rowY0 z22,
    fromZ 22 rowZ21 y1,
    fromZ 22 rowZ0 y22,
    fromY 22 rowY32 z118,
    fromZ 22 rowZ106 y44,
    fromZ 22 rowZ85 y65,
    fromZ 22 rowZ64 y86,
    fromY 22 rowY96 z54,
    fromZ 22 rowZ42 y108] : List (Strip pairRep 22))
private def z26 := 0x11b97716e
private def y5 := 0x4d27a4b48e90d2
private def y26 := 0x7d8bb0f60ec
private def z122 := 0x99cd38e704e
private def y48 := 0x42064088090020
private def y69 := 0x4526a4948a9052
private def y90 := 0x46c6d89b0b606c
private def z58 := 0xb1d0394710e
private def y112 := 0x4a0740a80d00a0
private def pairs26_0 := ([
    fromY 26 rowY0 z26,
    fromZ 26 rowZ21 y5,
    fromZ 26 rowZ0 y26,
    fromY 26 rowY32 z122,
    fromZ 26 rowZ106 y48,
    fromZ 26 rowZ85 y69,
    fromZ 26 rowZ64 y90,
    fromY 26 rowY96 z58,
    fromZ 26 rowZ42 y112] : List (Strip pairRep 26))
private def z30 := 0x984d08e1042
private def y9 := 0x4aa754aa8d50aa
private def y30 := 0x444688910a2044
private def z126 := 0xa44e89110a2
private def y52 := 0x4e99531a61c4297d2ea5b4b38652ba554a694708a4f49a92d24e0948e91521a41c029
private def y73 := 0x42a6548a89502a
private def y94 := 0x4c4788b10e20c4
private def z62 := 0x118971162
private def y116 := 0x4c997122624c09792ee1c4b49612b255c289492824e49b8312524848c917022424809
private def pairs30_0 := ([
    fromY 30 rowY0 z30,
    fromZ 30 rowZ21 y9,
    fromZ 30 rowZ0 y30,
    fromY 30 rowY32 z126,
    fromZ 30 rowZ106 y52,
    fromZ 30 rowZ85 y73,
    fromZ 30 rowZ64 y94,
    fromY 30 rowY96 z62,
    fromZ 30 rowZ42 y116] : List (Strip pairRep 30))
private def y13 := 0x40260480881002
private def y34 := 0x41c6388708e01c
private def y56 := 0x4d07a0b40e80d0
private def y77 := 0x482704a08c1082
private def z66 := 0x2b8d1196315a28bf1722cc56b2d14e2844d89562a23c448831
private def y98 := 0x49c738a70ce09c
private def y120 := 0x4506a0940a8050
private def pairs34_0 := ([
    fromY 34 rowY0 z34,
    fromZ 34 rowZ21 y13,
    fromY 34 rowY32 z2,
    fromZ 34 rowZ0 y34,
    fromZ 34 rowZ106 y56,
    fromZ 34 rowZ85 y77,
    fromY 34 rowY96 z66,
    fromZ 34 rowZ64 y98,
    fromZ 34 rowZ42 y120] : List (Strip pairRep 34))
private def y17 := 0x4da7b4b68ed0da
private def y38 := 0x4746e89d0ba074
private def y60 := 0x4e89bb2762ec1d7d0f75ceb5d63aba16ea9d4ba874f41dd33a5748e8e81ba2742e81d
private def y81 := 0x45a6b4968ad05a
private def z70 := 0xad4fa9350ea
private def y102 := 0x7e8bd0fa0f4
private def y124 := 0x97b1f63443d7faef5beb6867abf55ea7d4d08f4fe9bd2fa5a09e8fd17a1f43403d
private def pairs38_0 := ([
    fromY 38 rowY0 z38,
    fromZ 38 rowZ21 y17,
    fromY 38 rowY32 z6,
    fromZ 38 rowZ0 y38,
    fromZ 38 rowZ106 y60,
    fromZ 38 rowZ85 y81,
    fromY 38 rowY96 z70,
    fromZ 38 rowZ64 y102,
    fromZ 38 rowZ42 y124] : List (Strip pairRep 38))
private def y21 := 0x4326648c899032
private def y42 := 0x44c698930a604c
private def y64 := 0x480700a00c0080
private def y85 := 0x4b2764ac8d90b2
private def z74 := 0x93cc78cf01e
private def y106 := 0x4cc798b30e60cc
private def pairs42_0 := ([
    fromY 42 rowY0 z42,
    fromZ 42 rowZ21 y21,
    fromY 42 rowY32 z10,
    fromZ 42 rowZ0 y42,
    fromZ 42 rowZ106 y64,
    fromZ 42 rowZ85 y85,
    fromY 42 rowY96 z74,
    fromZ 42 rowZ64 y106] : List (Strip pairRep 42))
private def y4 := 0x4c19031060c401782e05a0b18602b0540a41430804e0981282460808c11021040c001
private def y25 := 0x40a6148288500a
private def y46 := 0x4a4748a90d20a4
private def y68 := 0x4e194326230c217c2e85cc361642b8550a984c2884f09a1330584908e114226030821
private def y89 := 0x48a714a28c508a
private def z78 := 0x9e4dc8f9072
private def y110 := 0x42464889092024
private def pairs46_0 := ([
    fromY 46 rowY0 z46,
    fromZ 46 rowZ42 y4,
    fromZ 46 rowZ21 y25,
    fromY 46 rowY32 z14,
    fromZ 46 rowZ0 y46,
    fromZ 46 rowZ106 y68,
    fromZ 46 rowZ85 y89,
    fromY 46 rowY96 z78,
    fromZ 46 rowZ64 y110] : List (Strip pairRep 46))
private def y8 := 0x4b0760ac0d80b0
private def y29 := 0x4626c4988b1062
private def y50 := 0x47c6f89f0be07c
private def y72 := 0x4306608c098030
private def y93 := 0x4e27c4b88f10e2
private def z82 := 0x15f68ece697b175feb9d6cccf56ea7d43a798de95d1fa2743303d
private def y114 := 0x7f8bf0fe0fc
private def pairs50_0 := ([
    fromY 50 rowY0 z50,
    fromZ 50 rowZ42 y8,
    fromZ 50 rowZ21 y29,
    fromY 50 rowY32 z18,
    fromZ 50 rowZ0 y50,
    fromZ 50 rowZ106 y72,
    fromZ 50 rowZ85 y93,
    fromY 50 rowY96 z82,
    fromZ 50 rowZ64 y114] : List (Strip pairRep 50))
private def y12 := 0x9912d63ac357eaf21dab7566abd5642b54ea8d4fa9c836a5d49a8f51902d43a835
private def y33 := 0x43a6748e89d03a
private def y54 := 0x4d47a8b50ea0d4
private def y76 := 0x4d592b156244157aae55aab4862ab554aa55490854ea9952aa5208a8d512a15424015
private def z86 := 0x11e97d17a
private def y97 := 0x4ba774ae8dd0ba
private def y118 := 0x4546a8950aa054
private def pairs54_0 := ([
    fromY 54 rowY0 z54,
    fromZ 54 rowZ42 y12,
    fromY 54 rowY32 z22,
    fromZ 54 rowZ21 y33,
    fromZ 54 rowZ0 y54,
    fromZ 54 rowZ106 y76,
    fromY 54 rowY96 z86,
    fromZ 54 rowZ85 y97,
    fromZ 54 rowZ64 y118] : List (Strip pairRep 54))
private def y16 := 0x4606c0980b0060
private def y37 := 0x492724a48c9092
private def y58 := 0x4ac758ab0d60ac
private def y80 := 0x4e07c0b80f00e0
private def z90 := 0xa5ceb9170ae
private def y101 := 0x41262484889012
private def y122 := 0x42c6588b09602c
private def pairs58_0 := ([
    fromY 58 rowY0 z58,
    fromZ 58 rowZ42 y16,
    fromY 58 rowY32 z26,
    fromZ 58 rowZ21 y37,
    fromZ 58 rowZ0 y58,
    fromZ 58 rowZ106 y80,
    fromY 58 rowY96 z90,
    fromZ 58 rowZ85 y101,
    fromZ 58 rowZ64 y122] : List (Strip pairRep 58))
private def y20 := 0x9731e63c4397f2ee5bcb78672be55ca794f08e4fc9b92f25e09c8f91721e43c039
private def y41 := 0x46a6d49a8b506a
private def y62 := 0x40460881082004
private def y84 := 0x9b32662cc197f0f65ccb59632be16ca994b2864fc1d93325648c8f81b22642c819
private def z94 := 0xb0500941102
private def y105 := 0x4ea7d4ba8f50ea
private def y126 := 0x484708a10c2084
private def pairs62_0 := ([
    fromY 62 rowY0 z62,
    fromZ 62 rowZ42 y20,
    fromY 62 rowY32 z30,
    fromZ 62 rowZ21 y41,
    fromZ 62 rowZ0 y62,
    fromZ 62 rowZ106 y84,
    fromY 62 rowY96 z94,
    fromZ 62 rowZ85 y105,
    fromZ 62 rowZ64 y126] : List (Strip pairRep 62))
private def pairs66_0 := ([
    fromY 66 rowY0 z66,
    fromZ 66 rowZ64 y2,
    fromZ 66 rowZ42 y24,
    fromY 66 rowY32 z34,
    fromZ 66 rowZ21 y45,
    fromZ 66 rowZ0 y66,
    fromZ 66 rowZ106 y88,
    fromY 66 rowY96 z98,
    fromZ 66 rowZ85 y109] : List (Strip pairRep 66))
private def pairs70_0 := ([
    fromY 70 rowY0 z70,
    fromZ 70 rowZ64 y6,
    fromZ 70 rowZ42 y28,
    fromY 70 rowY32 z38,
    fromZ 70 rowZ21 y49,
    fromZ 70 rowZ0 y70,
    fromZ 70 rowZ106 y92,
    fromY 70 rowY96 z102,
    fromZ 70 rowZ85 y113] : List (Strip pairRep 70))
private def pairs74_0 := ([
    fromY 74 rowY0 z74,
    fromZ 74 rowZ64 y10,
    fromY 74 rowY32 z42,
    fromZ 74 rowZ21 y53,
    fromZ 74 rowZ0 y74,
    fromY 74 rowY96 z106,
    fromZ 74 rowZ85 y117] : List (Strip pairRep 74))
private def pairs78_0 := ([
    fromY 78 rowY0 z78,
    fromZ 78 rowZ64 y14,
    fromY 78 rowY32 z46,
    fromZ 78 rowZ42 y36,
    fromZ 78 rowZ21 y57,
    fromZ 78 rowZ0 y78,
    fromY 78 rowY96 z110,
    fromZ 78 rowZ106 y100,
    fromZ 78 rowZ85 y121] : List (Strip pairRep 78))
private def pairs82_0 := ([
    fromY 82 rowY0 z82,
    fromZ 82 rowZ64 y18,
    fromY 82 rowY32 z50,
    fromZ 82 rowZ42 y40,
    fromZ 82 rowZ21 y61,
    fromZ 82 rowZ0 y82,
    fromY 82 rowY96 z114,
    fromZ 82 rowZ106 y104,
    fromZ 82 rowZ85 y125] : List (Strip pairRep 82))
private def pairs86_0 := ([
    fromY 86 rowY0 z86,
    fromZ 86 rowZ85 y1,
    fromZ 86 rowZ64 y22,
    fromY 86 rowY32 z54,
    fromZ 86 rowZ42 y44,
    fromZ 86 rowZ21 y65,
    fromZ 86 rowZ0 y86,
    fromY 86 rowY96 z118,
    fromZ 86 rowZ106 y108] : List (Strip pairRep 86))
private def pairs90_0 := ([
    fromY 90 rowY0 z90,
    fromZ 90 rowZ85 y5,
    fromZ 90 rowZ64 y26,
    fromY 90 rowY32 z58,
    fromZ 90 rowZ42 y48,
    fromZ 90 rowZ21 y69,
    fromZ 90 rowZ0 y90,
    fromY 90 rowY96 z122,
    fromZ 90 rowZ106 y112] : List (Strip pairRep 90))
private def pairs94_0 := ([
    fromY 94 rowY0 z94,
    fromZ 94 rowZ85 y9,
    fromZ 94 rowZ64 y30,
    fromY 94 rowY32 z62,
    fromZ 94 rowZ42 y52,
    fromZ 94 rowZ21 y73,
    fromZ 94 rowZ0 y94,
    fromY 94 rowY96 z126,
    fromZ 94 rowZ106 y116] : List (Strip pairRep 94))
private def pairs98_0 := ([
    fromY 98 rowY0 z98,
    fromZ 98 rowZ85 y13,
    fromY 98 rowY32 z66,
    fromZ 98 rowZ64 y34,
    fromZ 98 rowZ42 y56,
    fromZ 98 rowZ21 y77,
    fromY 98 rowY96 z2,
    fromZ 98 rowZ0 y98,
    fromZ 98 rowZ106 y120] : List (Strip pairRep 98))
private def pairs102_0 := ([
    fromY 102 rowY0 z102,
    fromZ 102 rowZ85 y17,
    fromY 102 rowY32 z70,
    fromZ 102 rowZ64 y38,
    fromZ 102 rowZ42 y60,
    fromZ 102 rowZ21 y81,
    fromY 102 rowY96 z6,
    fromZ 102 rowZ0 y102,
    fromZ 102 rowZ106 y124] : List (Strip pairRep 102))
private def pairs106_0 := ([
    fromY 106 rowY0 z106,
    fromZ 106 rowZ85 y21,
    fromY 106 rowY32 z74,
    fromZ 106 rowZ64 y42,
    fromZ 106 rowZ42 y64,
    fromZ 106 rowZ21 y85,
    fromY 106 rowY96 z10,
    fromZ 106 rowZ0 y106] : List (Strip pairRep 106))
private def pairs110_0 := ([
    fromY 110 rowY0 z110,
    fromZ 110 rowZ106 y4,
    fromZ 110 rowZ85 y25,
    fromY 110 rowY32 z78,
    fromZ 110 rowZ64 y46,
    fromZ 110 rowZ42 y68,
    fromZ 110 rowZ21 y89,
    fromY 110 rowY96 z14,
    fromZ 110 rowZ0 y110] : List (Strip pairRep 110))
private def pairs114_0 := ([
    fromY 114 rowY0 z114,
    fromZ 114 rowZ106 y8,
    fromZ 114 rowZ85 y29,
    fromY 114 rowY32 z82,
    fromZ 114 rowZ64 y50,
    fromZ 114 rowZ42 y72,
    fromZ 114 rowZ21 y93,
    fromY 114 rowY96 z18,
    fromZ 114 rowZ0 y114] : List (Strip pairRep 114))
private def pairs118_0 := ([
    fromY 118 rowY0 z118,
    fromZ 118 rowZ106 y12,
    fromY 118 rowY32 z86,
    fromZ 118 rowZ85 y33,
    fromZ 118 rowZ64 y54,
    fromZ 118 rowZ42 y76,
    fromY 118 rowY96 z22,
    fromZ 118 rowZ21 y97,
    fromZ 118 rowZ0 y118] : List (Strip pairRep 118))
private def pairs122_0 := ([
    fromY 122 rowY0 z122,
    fromZ 122 rowZ106 y16,
    fromY 122 rowY32 z90,
    fromZ 122 rowZ85 y37,
    fromZ 122 rowZ64 y58,
    fromZ 122 rowZ42 y80,
    fromY 122 rowY96 z26,
    fromZ 122 rowZ21 y101,
    fromZ 122 rowZ0 y122] : List (Strip pairRep 122))
private def pairs126_0 := ([
    fromY 126 rowY0 z126,
    fromZ 126 rowZ106 y20,
    fromY 126 rowY32 z94,
    fromZ 126 rowZ85 y41,
    fromZ 126 rowZ64 y62,
    fromZ 126 rowZ42 y84,
    fromY 126 rowY96 z30,
    fromZ 126 rowZ21 y105,
    fromZ 126 rowZ0 y126] : List (Strip pairRep 126))
private def rowY4 := mkRow Y 4 0x4c19031060c401782e05a0b18602b0540a41430804e0981282460808c11021040c001
private def rowZ125 := mkRow Z 125 0x1676b4566a7b3763ec1d7d0f99deb5d5faa753426647a774be91d1d03985e85d
private def rowZ120 := mkRow Z 120 0x2b4d099531261c3e9712ca564ab84d2824d49492703a444829
private def rowY12 := mkRow Y 12 0x9912d63ac357eaf21dab7566abd5642b54ea8d4fa9c836a5d49a8f51902d43a835
private def rowZ114 := mkRow Z 114 0x159682ca590d115f2b8564ac1962a6540a694c31451ca21412806
private def rowY20 := mkRow Y 20 0x9731e63c4397f2ee5bcb78672be55ca794f08e4fc9b92f25e09c8f91721e43c039
private def rowZ109 := mkRow Z 109 0x164698cd89ad34638c11762d61ab3515e2a45189d83ac744b89111621602b051
private def rowZ104 := mkRow Z 104 0x163696d2899b1b606bad750d3576a8d45a8a0e696d21a2b45404d
private def rowY28 := mkRow Y 28 0x95b1b616c287daeb5b6b2d650bb556a6d45a8a0f69ad2da4b4940ed15a1b416828
private def rowY36 := mkRow Y 36 0x9b12c638c317e2f61d8b71662bc56c2b14e28c4f89d83625c4988f11b02c438831
private def rowZ93 := mkRow Z 93 0x5559eb2562444686af55bab15590b195aa553ea654a414626a3543a815
private def rowZ88 := mkRow Z 88 0x160690cc193118600ba1682c6170a81442704cc16120228420818
private def rowY44 := mkRow Y 44 0x4e594b22232c257cae95c436564ab9552a884ca894f29a5310594928e514a22032825
private def rowZ82 := mkRow Z 82 0x15f68ece697b175feb9d6cccf56ea7d43a798de95d1fa2743303d
private def rowY52 := mkRow Y 52 0x4e99531a61c4297d2ea5b4b38652ba554a694708a4f49a92d24e0948e91521a41c029
private def rowZ77 := mkRow Z 77 0x15269c5369d322614bc9770ed9b4b095529251c2363d2624948c91702d834809
private def rowZ72 := mkRow Z 72 0x1622a2ce590b096043c56cac1552a8848a794c292521031432805
private def rowY60 := mkRow Y 60 0x4e89bb2762ec1d7d0f75ceb5d63aba16ea9d4ba874f41dd33a5748e8e81ba2742e81d
private def rowZ66 := mkRow Z 66 0x2b8d1196315a28bf1722cc56b2d14e2844d89562a23c448831
private def rowY68 := mkRow Y 68 0x4e194326230c217c2e85cc361642b8550a984c2884f09a1330584908e114226030821
private def rowZ61 := mkRow Z 61 0x15b686cad95129a26bed71acb59432659a9b5069ad350698a68ed11a0b414026
private def rowZ56 := mkRow Z 56 0x16669ccf89b31e60cbb96f0d657ca994727e0ec9792322e43c059
private def rowY76 := mkRow Y 76 0x4d592b156244157aae55aab4862ab554aa55490854ea9952aa5208a8d512a15424015
private def rowZ50 := mkRow Z 50 0x1656a35359ab1d60abc676ad557aa9548c8d4ea97522a3185a855
private def rowY84 := mkRow Y 84 0x9b32662cc197f0f65ccb59632be16ca994b2864fc1d93325648c8f81b22642c819
private def rowZ45 := mkRow Z 45 0x1662cb561a0328620c1882cf85c0b21582a614b261402684a091822c38440821
private def rowZ40 := mkRow Z 40 0x2aecfd93b1a21ebdd6fac75742bd4ba7f4ce96827a3743e81d
private def rowY92 := mkRow Y 92 0x4cd95123626c0d79aea1c6b4d61ab355428d49a834e69a831a534868cd1502342680d
private def rowY100 := mkRow Y 100 0x4d192316228c117a2e45ac351622b4548a584a2844e89912b0544888d112216028811
private def rowZ29 := mkRow Z 29 0x161692d08a0d31632c0574ae21c33455caa1512a0840c714b290514a22043045
private def rowZ24 := mkRow Z 24 0x1562a8cf19230c5ec3d16e2c4558a584a27c4c89311b034438811
private def rowY108 := mkRow Y 108 0x4c590b1160440578ae15a2b0860ab1542a45410814e298528a420828c510a11404005
private def rowZ18 := mkRow Z 18 0x2a6ced91b0b6133cd6dac3556aa649a7b4c692d24c3343680d
private def rowY116 := mkRow Y 116 0x4c997122624c09792ee1c4b49612b255c289492824e49b8312524848c917022424809
private def rowZ13 := mkRow Z 13 0x579a332e63c4768b2fe5ccb395f0bd96ca794326e4bc1762b23e44c839
private def rowZ8 := mkRow Z 8 0x15d68acc896b155fab95690cd56aa7542a720da9551ea25424035
private def rowY124 := mkRow Y 124 0x97b1f63443d7faef5beb6867abf55ea7d4d08f4fe9bd2fa5a09e8fd17a1f43403d
private def pairs2_1 := ([
    fromY 2 rowY0 z2,
    fromZ 2 rowZ0 y2,
    fromY 2 rowY4 z126,
    fromZ 2 rowZ125 y5,
    fromZ 2 rowZ120 y10,
    fromY 2 rowY12 z118,
    fromZ 2 rowZ114 y16,
    fromY 2 rowY20 z110,
    fromZ 2 rowZ109 y21,
    fromZ 2 rowZ106 y24,
    fromZ 2 rowZ104 y26,
    fromY 2 rowY28 z102,
    fromY 2 rowY32 z98,
    fromY 2 rowY36 z94,
    fromZ 2 rowZ93 y37,
    fromZ 2 rowZ88 y42,
    fromY 2 rowY44 z86,
    fromZ 2 rowZ85 y45,
    fromZ 2 rowZ82 y48,
    fromY 2 rowY52 z78,
    fromZ 2 rowZ77 y53,
    fromZ 2 rowZ72 y58,
    fromY 2 rowY60 z70,
    fromZ 2 rowZ66 y64,
    fromZ 2 rowZ64 y66,
    fromY 2 rowY68 z62,
    fromZ 2 rowZ61 y69,
    fromZ 2 rowZ56 y74,
    fromY 2 rowY76 z54,
    fromZ 2 rowZ50 y80,
    fromY 2 rowY84 z46,
    fromZ 2 rowZ45 y85,
    fromZ 2 rowZ42 y88,
    fromZ 2 rowZ40 y90,
    fromY 2 rowY92 z38,
    fromY 2 rowY96 z34,
    fromY 2 rowY100 z30,
    fromZ 2 rowZ29 y101,
    fromZ 2 rowZ24 y106,
    fromY 2 rowY108 z22,
    fromZ 2 rowZ21 y109,
    fromZ 2 rowZ18 y112,
    fromY 2 rowY116 z14,
    fromZ 2 rowZ13 y117,
    fromZ 2 rowZ8 y122,
    fromY 2 rowY124 z6] : List (Strip pairRep 2))
private def pairs6_1 := ([
    fromY 6 rowY0 z6,
    fromY 6 rowY4 z2,
    fromZ 6 rowZ0 y6,
    fromZ 6 rowZ125 y9,
    fromY 6 rowY12 z122,
    fromZ 6 rowZ120 y14,
    fromY 6 rowY20 z114,
    fromZ 6 rowZ109 y25,
    fromZ 6 rowZ106 y28,
    fromZ 6 rowZ104 y30,
    fromY 6 rowY32 z102,
    fromY 6 rowY36 z98,
    fromZ 6 rowZ93 y41,
    fromY 6 rowY44 z90,
    fromZ 6 rowZ88 y46,
    fromZ 6 rowZ85 y49,
    fromY 6 rowY52 z82,
    fromZ 6 rowZ77 y57,
    fromY 6 rowY60 z74,
    fromZ 6 rowZ72 y62,
    fromY 6 rowY68 z66,
    fromZ 6 rowZ64 y70,
    fromZ 6 rowZ61 y73,
    fromY 6 rowY76 z58,
    fromZ 6 rowZ56 y78,
    fromY 6 rowY84 z50,
    fromZ 6 rowZ45 y89,
    fromZ 6 rowZ42 y92,
    fromZ 6 rowZ40 y94,
    fromY 6 rowY96 z38,
    fromY 6 rowY100 z34,
    fromZ 6 rowZ29 y105,
    fromY 6 rowY108 z26,
    fromZ 6 rowZ24 y110,
    fromZ 6 rowZ21 y113,
    fromY 6 rowY116 z18,
    fromZ 6 rowZ13 y121,
    fromY 6 rowY124 z10,
    fromZ 6 rowZ8 y126] : List (Strip pairRep 6))
private def rowZ2 := mkRow Z 2 0xb435068b4e1903085e0b966c2c0550a4142c784c092118225830801
private def rowZ98 := mkRow Z 98 0x15daaccf99330e5fb3d96f2c655ca764b27e4cc9391ec3643c819
private def rowZ34 := mkRow Z 34 0x162694cc996d1a604ba9692cd974a89452724db1692122a424836
private def pairs10_1 := ([
    fromY 10 rowY0 z10,
    fromZ 10 rowZ8 y2,
    fromY 10 rowY4 z6,
    fromZ 10 rowZ2 y8,
    fromZ 10 rowZ0 y10,
    fromY 10 rowY12 z126,
    fromZ 10 rowZ125 y13,
    fromZ 10 rowZ120 y18,
    fromY 10 rowY20 z118,
    fromZ 10 rowZ114 y24,
    fromY 10 rowY28 z110,
    fromZ 10 rowZ109 y29,
    fromY 10 rowY32 z106,
    fromZ 10 rowZ104 y34,
    fromY 10 rowY36 z102,
    fromZ 10 rowZ98 y40,
    fromY 10 rowY44 z94,
    fromZ 10 rowZ93 y45,
    fromZ 10 rowZ88 y50,
    fromY 10 rowY52 z86,
    fromZ 10 rowZ85 y53,
    fromZ 10 rowZ82 y56,
    fromY 10 rowY60 z78,
    fromZ 10 rowZ77 y61,
    fromZ 10 rowZ72 y66,
    fromY 10 rowY68 z70,
    fromZ 10 rowZ66 y72,
    fromZ 10 rowZ64 y74,
    fromY 10 rowY76 z62,
    fromZ 10 rowZ61 y77,
    fromZ 10 rowZ56 y82,
    fromY 10 rowY84 z54,
    fromZ 10 rowZ50 y88,
    fromY 10 rowY92 z46,
    fromZ 10 rowZ45 y93,
    fromY 10 rowY96 z42,
    fromZ 10 rowZ40 y98,
    fromY 10 rowY100 z38,
    fromZ 10 rowZ34 y104,
    fromY 10 rowY108 z30,
    fromZ 10 rowZ29 y109,
    fromZ 10 rowZ24 y114,
    fromY 10 rowY116 z22,
    fromZ 10 rowZ21 y117,
    fromZ 10 rowZ18 y120,
    fromY 10 rowY124 z14,
    fromZ 10 rowZ13 y125] : List (Strip pairRep 10))
private def pairs14_1 := ([
    fromY 14 rowY0 z14,
    fromZ 14 rowZ13 y1,
    fromY 14 rowY4 z10,
    fromZ 14 rowZ8 y6,
    fromY 14 rowY12 z2,
    fromZ 14 rowZ0 y14,
    fromZ 14 rowZ125 y17,
    fromY 14 rowY20 z122,
    fromZ 14 rowZ120 y22,
    fromY 14 rowY28 z114,
    fromY 14 rowY32 z110,
    fromZ 14 rowZ109 y33,
    fromZ 14 rowZ106 y36,
    fromZ 14 rowZ104 y38,
    fromY 14 rowY44 z98,
    fromZ 14 rowZ93 y49,
    fromY 14 rowY52 z90,
    fromZ 14 rowZ88 y54,
    fromZ 14 rowZ85 y57,
    fromY 14 rowY60 z82,
    fromZ 14 rowZ77 y65,
    fromY 14 rowY68 z74,
    fromZ 14 rowZ72 y70,
    fromY 14 rowY76 z66,
    fromZ 14 rowZ64 y78,
    fromZ 14 rowZ61 y81,
    fromY 14 rowY84 z58,
    fromZ 14 rowZ56 y86,
    fromY 14 rowY92 z50,
    fromY 14 rowY96 z46,
    fromZ 14 rowZ45 y97,
    fromZ 14 rowZ42 y100,
    fromZ 14 rowZ40 y102,
    fromY 14 rowY108 z34,
    fromZ 14 rowZ29 y113,
    fromY 14 rowY116 z26,
    fromZ 14 rowZ24 y118,
    fromZ 14 rowZ21 y121,
    fromY 14 rowY124 z18] : List (Strip pairRep 14))
private def pairs18_1 := ([
    fromY 18 rowY0 z18,
    fromY 18 rowY4 z14,
    fromZ 18 rowZ13 y5,
    fromZ 18 rowZ8 y10,
    fromY 18 rowY12 z6,
    fromZ 18 rowZ2 y16,
    fromZ 18 rowZ0 y18,
    fromY 18 rowY20 z126,
    fromZ 18 rowZ125 y21,
    fromZ 18 rowZ120 y26,
    fromY 18 rowY28 z118,
    fromY 18 rowY32 z114,
    fromY 18 rowY36 z110,
    fromZ 18 rowZ109 y37,
    fromZ 18 rowZ106 y40,
    fromZ 18 rowZ104 y42,
    fromY 18 rowY44 z102,
    fromZ 18 rowZ98 y48,
    fromY 18 rowY52 z94,
    fromZ 18 rowZ93 y53,
    fromZ 18 rowZ88 y58,
    fromY 18 rowY60 z86,
    fromZ 18 rowZ85 y61,
    fromZ 18 rowZ82 y64,
    fromY 18 rowY68 z78,
    fromZ 18 rowZ77 y69,
    fromZ 18 rowZ72 y74,
    fromY 18 rowY76 z70,
    fromZ 18 rowZ66 y80,
    fromZ 18 rowZ64 y82,
    fromY 18 rowY84 z62,
    fromZ 18 rowZ61 y85,
    fromZ 18 rowZ56 y90,
    fromY 18 rowY92 z54,
    fromY 18 rowY96 z50,
    fromY 18 rowY100 z46,
    fromZ 18 rowZ45 y101,
    fromZ 18 rowZ42 y104,
    fromZ 18 rowZ40 y106,
    fromY 18 rowY108 z38,
    fromZ 18 rowZ34 y112,
    fromY 18 rowY116 z30,
    fromZ 18 rowZ29 y117,
    fromZ 18 rowZ24 y122,
    fromY 18 rowY124 z22,
    fromZ 18 rowZ21 y125] : List (Strip pairRep 18))
private def pairs22_1 := ([
    fromY 22 rowY0 z22,
    fromZ 22 rowZ21 y1,
    fromY 22 rowY4 z18,
    fromZ 22 rowZ13 y9,
    fromY 22 rowY12 z10,
    fromZ 22 rowZ8 y14,
    fromY 22 rowY20 z2,
    fromZ 22 rowZ0 y22,
    fromZ 22 rowZ125 y25,
    fromY 22 rowY28 z122,
    fromZ 22 rowZ120 y30,
    fromY 22 rowY32 z118,
    fromY 22 rowY36 z114,
    fromZ 22 rowZ109 y41,
    fromZ 22 rowZ106 y44,
    fromZ 22 rowZ104 y46,
    fromY 22 rowY52 z98,
    fromZ 22 rowZ93 y57,
    fromY 22 rowY60 z90,
    fromZ 22 rowZ88 y62,
    fromZ 22 rowZ85 y65,
    fromY 22 rowY68 z82,
    fromZ 22 rowZ77 y73,
    fromY 22 rowY76 z74,
    fromZ 22 rowZ72 y78,
    fromY 22 rowY84 z66,
    fromZ 22 rowZ64 y86,
    fromZ 22 rowZ61 y89,
    fromY 22 rowY92 z58,
    fromZ 22 rowZ56 y94,
    fromY 22 rowY96 z54,
    fromY 22 rowY100 z50,
    fromZ 22 rowZ45 y105,
    fromZ 22 rowZ42 y108,
    fromZ 22 rowZ40 y110,
    fromY 22 rowY116 z34,
    fromZ 22 rowZ29 y121,
    fromY 22 rowY124 z26,
    fromZ 22 rowZ24 y126] : List (Strip pairRep 22))
private def pairs26_1 := ([
    fromY 26 rowY0 z26,
    fromZ 26 rowZ24 y2,
    fromY 26 rowY4 z22,
    fromZ 26 rowZ21 y5,
    fromZ 26 rowZ18 y8,
    fromY 26 rowY12 z14,
    fromZ 26 rowZ13 y13,
    fromZ 26 rowZ8 y18,
    fromY 26 rowY20 z6,
    fromZ 26 rowZ2 y24,
    fromZ 26 rowZ0 y26,
    fromY 26 rowY28 z126,
    fromZ 26 rowZ125 y29,
    fromY 26 rowY32 z122,
    fromZ 26 rowZ120 y34,
    fromY 26 rowY36 z118,
    fromZ 26 rowZ114 y40,
    fromY 26 rowY44 z110,
    fromZ 26 rowZ109 y45,
    fromZ 26 rowZ106 y48,
    fromZ 26 rowZ104 y50,
    fromY 26 rowY52 z102,
    fromZ 26 rowZ98 y56,
    fromY 26 rowY60 z94,
    fromZ 26 rowZ93 y61,
    fromZ 26 rowZ88 y66,
    fromY 26 rowY68 z86,
    fromZ 26 rowZ85 y69,
    fromZ 26 rowZ82 y72,
    fromY 26 rowY76 z78,
    fromZ 26 rowZ77 y77,
    fromZ 26 rowZ72 y82,
    fromY 26 rowY84 z70,
    fromZ 26 rowZ66 y88,
    fromZ 26 rowZ64 y90,
    fromY 26 rowY92 z62,
    fromZ 26 rowZ61 y93,
    fromY 26 rowY96 z58,
    fromZ 26 rowZ56 y98,
    fromY 26 rowY100 z54,
    fromZ 26 rowZ50 y104,
    fromY 26 rowY108 z46,
    fromZ 26 rowZ45 y109,
    fromZ 26 rowZ42 y112,
    fromZ 26 rowZ40 y114,
    fromY 26 rowY116 z38,
    fromZ 26 rowZ34 y120,
    fromY 26 rowY124 z30,
    fromZ 26 rowZ29 y125] : List (Strip pairRep 26))
private def pairs30_1 := ([
    fromY 30 rowY0 z30,
    fromZ 30 rowZ29 y1,
    fromY 30 rowY4 z26,
    fromZ 30 rowZ24 y6,
    fromZ 30 rowZ21 y9,
    fromY 30 rowY12 z18,
    fromZ 30 rowZ13 y17,
    fromY 30 rowY20 z10,
    fromZ 30 rowZ8 y22,
    fromY 30 rowY28 z2,
    fromZ 30 rowZ0 y30,
    fromY 30 rowY32 z126,
    fromZ 30 rowZ125 y33,
    fromY 30 rowY36 z122,
    fromZ 30 rowZ120 y38,
    fromY 30 rowY44 z114,
    fromZ 30 rowZ109 y49,
    fromZ 30 rowZ106 y52,
    fromZ 30 rowZ104 y54,
    fromY 30 rowY60 z98,
    fromZ 30 rowZ93 y65,
    fromY 30 rowY68 z90,
    fromZ 30 rowZ88 y70,
    fromZ 30 rowZ85 y73,
    fromY 30 rowY76 z82,
    fromZ 30 rowZ77 y81,
    fromY 30 rowY84 z74,
    fromZ 30 rowZ72 y86,
    fromY 30 rowY92 z66,
    fromZ 30 rowZ64 y94,
    fromY 30 rowY96 z62,
    fromZ 30 rowZ61 y97,
    fromY 30 rowY100 z58,
    fromZ 30 rowZ56 y102,
    fromY 30 rowY108 z50,
    fromZ 30 rowZ45 y113,
    fromZ 30 rowZ42 y116,
    fromZ 30 rowZ40 y118,
    fromY 30 rowY124 z34] : List (Strip pairRep 30))
private def pairs34_1 := ([
    fromY 34 rowY0 z34,
    fromY 34 rowY4 z30,
    fromZ 34 rowZ29 y5,
    fromZ 34 rowZ24 y10,
    fromY 34 rowY12 z22,
    fromZ 34 rowZ21 y13,
    fromZ 34 rowZ18 y16,
    fromY 34 rowY20 z14,
    fromZ 34 rowZ13 y21,
    fromZ 34 rowZ8 y26,
    fromY 34 rowY28 z6,
    fromY 34 rowY32 z2,
    fromZ 34 rowZ0 y34,
    fromY 34 rowY36 z126,
    fromZ 34 rowZ125 y37,
    fromZ 34 rowZ120 y42,
    fromY 34 rowY44 z118,
    fromZ 34 rowZ114 y48,
    fromY 34 rowY52 z110,
    fromZ 34 rowZ109 y53,
    fromZ 34 rowZ106 y56,
    fromZ 34 rowZ104 y58,
    fromY 34 rowY60 z102,
    fromZ 34 rowZ98 y64,
    fromY 34 rowY68 z94,
    fromZ 34 rowZ93 y69,
    fromZ 34 rowZ88 y74,
    fromY 34 rowY76 z86,
    fromZ 34 rowZ85 y77,
    fromZ 34 rowZ82 y80,
    fromY 34 rowY84 z78,
    fromZ 34 rowZ77 y85,
    fromZ 34 rowZ72 y90,
    fromY 34 rowY92 z70,
    fromY 34 rowY96 z66,
    fromZ 34 rowZ64 y98,
    fromY 34 rowY100 z62,
    fromZ 34 rowZ61 y101,
    fromZ 34 rowZ56 y106,
    fromY 34 rowY108 z54,
    fromZ 34 rowZ50 y112,
    fromY 34 rowY116 z46,
    fromZ 34 rowZ45 y117,
    fromZ 34 rowZ42 y120,
    fromZ 34 rowZ40 y122,
    fromY 34 rowY124 z38] : List (Strip pairRep 34))
private def pairs38_1 := ([
    fromY 38 rowY0 z38,
    fromY 38 rowY4 z34,
    fromZ 38 rowZ29 y9,
    fromY 38 rowY12 z26,
    fromZ 38 rowZ24 y14,
    fromZ 38 rowZ21 y17,
    fromY 38 rowY20 z18,
    fromZ 38 rowZ13 y25,
    fromY 38 rowY28 z10,
    fromZ 38 rowZ8 y30,
    fromY 38 rowY32 z6,
    fromY 38 rowY36 z2,
    fromZ 38 rowZ0 y38,
    fromZ 38 rowZ125 y41,
    fromY 38 rowY44 z122,
    fromZ 38 rowZ120 y46,
    fromY 38 rowY52 z114,
    fromZ 38 rowZ109 y57,
    fromZ 38 rowZ106 y60,
    fromZ 38 rowZ104 y62,
    fromY 38 rowY68 z98,
    fromZ 38 rowZ93 y73,
    fromY 38 rowY76 z90,
    fromZ 38 rowZ88 y78,
    fromZ 38 rowZ85 y81,
    fromY 38 rowY84 z82,
    fromZ 38 rowZ77 y89,
    fromY 38 rowY92 z74,
    fromZ 38 rowZ72 y94,
    fromY 38 rowY96 z70,
    fromY 38 rowY100 z66,
    fromZ 38 rowZ64 y102,
    fromZ 38 rowZ61 y105,
    fromY 38 rowY108 z58,
    fromZ 38 rowZ56 y110,
    fromY 38 rowY116 z50,
    fromZ 38 rowZ45 y121,
    fromZ 38 rowZ42 y124,
    fromZ 38 rowZ40 y126] : List (Strip pairRep 38))
private def pairs42_1 := ([
    fromY 42 rowY0 z42,
    fromZ 42 rowZ40 y2,
    fromY 42 rowY4 z38,
    fromZ 42 rowZ34 y8,
    fromY 42 rowY12 z30,
    fromZ 42 rowZ29 y13,
    fromZ 42 rowZ24 y18,
    fromY 42 rowY20 z22,
    fromZ 42 rowZ21 y21,
    fromZ 42 rowZ18 y24,
    fromY 42 rowY28 z14,
    fromZ 42 rowZ13 y29,
    fromY 42 rowY32 z10,
    fromZ 42 rowZ8 y34,
    fromY 42 rowY36 z6,
    fromZ 42 rowZ2 y40,
    fromZ 42 rowZ0 y42,
    fromY 42 rowY44 z126,
    fromZ 42 rowZ125 y45,
    fromZ 42 rowZ120 y50,
    fromY 42 rowY52 z118,
    fromZ 42 rowZ114 y56,
    fromY 42 rowY60 z110,
    fromZ 42 rowZ109 y61,
    fromZ 42 rowZ106 y64,
    fromZ 42 rowZ104 y66,
    fromY 42 rowY68 z102,
    fromZ 42 rowZ98 y72,
    fromY 42 rowY76 z94,
    fromZ 42 rowZ93 y77,
    fromZ 42 rowZ88 y82,
    fromY 42 rowY84 z86,
    fromZ 42 rowZ85 y85,
    fromZ 42 rowZ82 y88,
    fromY 42 rowY92 z78,
    fromZ 42 rowZ77 y93,
    fromY 42 rowY96 z74,
    fromZ 42 rowZ72 y98,
    fromY 42 rowY100 z70,
    fromZ 42 rowZ66 y104,
    fromZ 42 rowZ64 y106,
    fromY 42 rowY108 z62,
    fromZ 42 rowZ61 y109,
    fromZ 42 rowZ56 y114,
    fromY 42 rowY116 z54,
    fromZ 42 rowZ50 y120,
    fromY 42 rowY124 z46,
    fromZ 42 rowZ45 y125] : List (Strip pairRep 42))
private def pairs46_1 := ([
    fromY 46 rowY0 z46,
    fromZ 46 rowZ45 y1,
    fromZ 46 rowZ42 y4,
    fromZ 46 rowZ40 y6,
    fromY 46 rowY12 z34,
    fromZ 46 rowZ29 y17,
    fromY 46 rowY20 z26,
    fromZ 46 rowZ24 y22,
    fromZ 46 rowZ21 y25,
    fromY 46 rowY28 z18,
    fromY 46 rowY32 z14,
    fromZ 46 rowZ13 y33,
    fromY 46 rowY36 z10,
    fromZ 46 rowZ8 y38,
    fromY 46 rowY44 z2,
    fromZ 46 rowZ0 y46,
    fromZ 46 rowZ125 y49,
    fromY 46 rowY52 z122,
    fromZ 46 rowZ120 y54,
    fromY 46 rowY60 z114,
    fromZ 46 rowZ109 y65,
    fromZ 46 rowZ106 y68,
    fromZ 46 rowZ104 y70,
    fromY 46 rowY76 z98,
    fromZ 46 rowZ93 y81,
    fromY 46 rowY84 z90,
    fromZ 46 rowZ88 y86,
    fromZ 46 rowZ85 y89,
    fromY 46 rowY92 z82,
    fromY 46 rowY96 z78,
    fromZ 46 rowZ77 y97,
    fromY 46 rowY100 z74,
    fromZ 46 rowZ72 y102,
    fromY 46 rowY108 z66,
    fromZ 46 rowZ64 y110,
    fromZ 46 rowZ61 y113,
    fromY 46 rowY116 z58,
    fromZ 46 rowZ56 y118,
    fromY 46 rowY124 z50] : List (Strip pairRep 46))
private def pairs50_1 := ([
    fromY 50 rowY0 z50,
    fromY 50 rowY4 z46,
    fromZ 50 rowZ45 y5,
    fromZ 50 rowZ42 y8,
    fromZ 50 rowZ40 y10,
    fromY 50 rowY12 z38,
    fromZ 50 rowZ34 y16,
    fromY 50 rowY20 z30,
    fromZ 50 rowZ29 y21,
    fromZ 50 rowZ24 y26,
    fromY 50 rowY28 z22,
    fromZ 50 rowZ21 y29,
    fromY 50 rowY32 z18,
    fromY 50 rowY36 z14,
    fromZ 50 rowZ13 y37,
    fromZ 50 rowZ8 y42,
    fromY 50 rowY44 z6,
    fromZ 50 rowZ2 y48,
    fromZ 50 rowZ0 y50,
    fromY 50 rowY52 z126,
    fromZ 50 rowZ125 y53,
    fromZ 50 rowZ120 y58,
    fromY 50 rowY60 z118,
    fromZ 50 rowZ114 y64,
    fromY 50 rowY68 z110,
    fromZ 50 rowZ109 y69,
    fromZ 50 rowZ106 y72,
    fromZ 50 rowZ104 y74,
    fromY 50 rowY76 z102,
    fromZ 50 rowZ98 y80,
    fromY 50 rowY84 z94,
    fromZ 50 rowZ93 y85,
    fromZ 50 rowZ88 y90,
    fromY 50 rowY92 z86,
    fromZ 50 rowZ85 y93,
    fromY 50 rowY96 z82,
    fromY 50 rowY100 z78,
    fromZ 50 rowZ77 y101,
    fromZ 50 rowZ72 y106,
    fromY 50 rowY108 z70,
    fromZ 50 rowZ66 y112,
    fromZ 50 rowZ64 y114,
    fromY 50 rowY116 z62,
    fromZ 50 rowZ61 y117,
    fromZ 50 rowZ56 y122,
    fromY 50 rowY124 z54] : List (Strip pairRep 50))
private def pairs54_1 := ([
    fromY 54 rowY0 z54,
    fromY 54 rowY4 z50,
    fromZ 54 rowZ45 y9,
    fromZ 54 rowZ42 y12,
    fromZ 54 rowZ40 y14,
    fromY 54 rowY20 z34,
    fromZ 54 rowZ29 y25,
    fromY 54 rowY28 z26,
    fromZ 54 rowZ24 y30,
    fromY 54 rowY32 z22,
    fromZ 54 rowZ21 y33,
    fromY 54 rowY36 z18,
    fromZ 54 rowZ13 y41,
    fromY 54 rowY44 z10,
    fromZ 54 rowZ8 y46,
    fromY 54 rowY52 z2,
    fromZ 54 rowZ0 y54,
    fromZ 54 rowZ125 y57,
    fromY 54 rowY60 z122,
    fromZ 54 rowZ120 y62,
    fromY 54 rowY68 z114,
    fromZ 54 rowZ109 y73,
    fromZ 54 rowZ106 y76,
    fromZ 54 rowZ104 y78,
    fromY 54 rowY84 z98,
    fromZ 54 rowZ93 y89,
    fromY 54 rowY92 z90,
    fromZ 54 rowZ88 y94,
    fromY 54 rowY96 z86,
    fromZ 54 rowZ85 y97,
    fromY 54 rowY100 z82,
    fromZ 54 rowZ77 y105,
    fromY 54 rowY108 z74,
    fromZ 54 rowZ72 y110,
    fromY 54 rowY116 z66,
    fromZ 54 rowZ64 y118,
    fromZ 54 rowZ61 y121,
    fromY 54 rowY124 z58,
    fromZ 54 rowZ56 y126] : List (Strip pairRep 54))
private def pairs58_1 := ([
    fromY 58 rowY0 z58,
    fromZ 58 rowZ56 y2,
    fromY 58 rowY4 z54,
    fromZ 58 rowZ50 y8,
    fromY 58 rowY12 z46,
    fromZ 58 rowZ45 y13,
    fromZ 58 rowZ42 y16,
    fromZ 58 rowZ40 y18,
    fromY 58 rowY20 z38,
    fromZ 58 rowZ34 y24,
    fromY 58 rowY28 z30,
    fromZ 58 rowZ29 y29,
    fromY 58 rowY32 z26,
    fromZ 58 rowZ24 y34,
    fromY 58 rowY36 z22,
    fromZ 58 rowZ21 y37,
    fromZ 58 rowZ18 y40,
    fromY 58 rowY44 z14,
    fromZ 58 rowZ13 y45,
    fromZ 58 rowZ8 y50,
    fromY 58 rowY52 z6,
    fromZ 58 rowZ2 y56,
    fromZ 58 rowZ0 y58,
    fromY 58 rowY60 z126,
    fromZ 58 rowZ125 y61,
    fromZ 58 rowZ120 y66,
    fromY 58 rowY68 z118,
    fromZ 58 rowZ114 y72,
    fromY 58 rowY76 z110,
    fromZ 58 rowZ109 y77,
    fromZ 58 rowZ106 y80,
    fromZ 58 rowZ104 y82,
    fromY 58 rowY84 z102,
    fromZ 58 rowZ98 y88,
    fromY 58 rowY92 z94,
    fromZ 58 rowZ93 y93,
    fromY 58 rowY96 z90,
    fromZ 58 rowZ88 y98,
    fromY 58 rowY100 z86,
    fromZ 58 rowZ85 y101,
    fromZ 58 rowZ82 y104,
    fromY 58 rowY108 z78,
    fromZ 58 rowZ77 y109,
    fromZ 58 rowZ72 y114,
    fromY 58 rowY116 z70,
    fromZ 58 rowZ66 y120,
    fromZ 58 rowZ64 y122,
    fromY 58 rowY124 z62,
    fromZ 58 rowZ61 y125] : List (Strip pairRep 58))
private def pairs62_1 := ([
    fromY 62 rowY0 z62,
    fromZ 62 rowZ61 y1,
    fromY 62 rowY4 z58,
    fromZ 62 rowZ56 y6,
    fromY 62 rowY12 z50,
    fromZ 62 rowZ45 y17,
    fromZ 62 rowZ42 y20,
    fromZ 62 rowZ40 y22,
    fromY 62 rowY28 z34,
    fromY 62 rowY32 z30,
    fromZ 62 rowZ29 y33,
    fromY 62 rowY36 z26,
    fromZ 62 rowZ24 y38,
    fromZ 62 rowZ21 y41,
    fromY 62 rowY44 z18,
    fromZ 62 rowZ13 y49,
    fromY 62 rowY52 z10,
    fromZ 62 rowZ8 y54,
    fromY 62 rowY60 z2,
    fromZ 62 rowZ0 y62,
    fromZ 62 rowZ125 y65,
    fromY 62 rowY68 z122,
    fromZ 62 rowZ120 y70,
    fromY 62 rowY76 z114,
    fromZ 62 rowZ109 y81,
    fromZ 62 rowZ106 y84,
    fromZ 62 rowZ104 y86,
    fromY 62 rowY92 z98,
    fromY 62 rowY96 z94,
    fromZ 62 rowZ93 y97,
    fromY 62 rowY100 z90,
    fromZ 62 rowZ88 y102,
    fromZ 62 rowZ85 y105,
    fromY 62 rowY108 z82,
    fromZ 62 rowZ77 y113,
    fromY 62 rowY116 z74,
    fromZ 62 rowZ72 y118,
    fromY 62 rowY124 z66,
    fromZ 62 rowZ64 y126] : List (Strip pairRep 62))
private def pairs66_1 := ([
    fromY 66 rowY0 z66,
    fromZ 66 rowZ64 y2,
    fromY 66 rowY4 z62,
    fromZ 66 rowZ61 y5,
    fromZ 66 rowZ56 y10,
    fromY 66 rowY12 z54,
    fromZ 66 rowZ50 y16,
    fromY 66 rowY20 z46,
    fromZ 66 rowZ45 y21,
    fromZ 66 rowZ42 y24,
    fromZ 66 rowZ40 y26,
    fromY 66 rowY28 z38,
    fromY 66 rowY32 z34,
    fromY 66 rowY36 z30,
    fromZ 66 rowZ29 y37,
    fromZ 66 rowZ24 y42,
    fromY 66 rowY44 z22,
    fromZ 66 rowZ21 y45,
    fromZ 66 rowZ18 y48,
    fromY 66 rowY52 z14,
    fromZ 66 rowZ13 y53,
    fromZ 66 rowZ8 y58,
    fromY 66 rowY60 z6,
    fromZ 66 rowZ2 y64,
    fromZ 66 rowZ0 y66,
    fromY 66 rowY68 z126,
    fromZ 66 rowZ125 y69,
    fromZ 66 rowZ120 y74,
    fromY 66 rowY76 z118,
    fromZ 66 rowZ114 y80,
    fromY 66 rowY84 z110,
    fromZ 66 rowZ109 y85,
    fromZ 66 rowZ106 y88,
    fromZ 66 rowZ104 y90,
    fromY 66 rowY92 z102,
    fromY 66 rowY96 z98,
    fromY 66 rowY100 z94,
    fromZ 66 rowZ93 y101,
    fromZ 66 rowZ88 y106,
    fromY 66 rowY108 z86,
    fromZ 66 rowZ85 y109,
    fromZ 66 rowZ82 y112,
    fromY 66 rowY116 z78,
    fromZ 66 rowZ77 y117,
    fromZ 66 rowZ72 y122,
    fromY 66 rowY124 z70] : List (Strip pairRep 66))
private def pairs70_1 := ([
    fromY 70 rowY0 z70,
    fromY 70 rowY4 z66,
    fromZ 70 rowZ64 y6,
    fromZ 70 rowZ61 y9,
    fromY 70 rowY12 z58,
    fromZ 70 rowZ56 y14,
    fromY 70 rowY20 z50,
    fromZ 70 rowZ45 y25,
    fromZ 70 rowZ42 y28,
    fromZ 70 rowZ40 y30,
    fromY 70 rowY32 z38,
    fromY 70 rowY36 z34,
    fromZ 70 rowZ29 y41,
    fromY 70 rowY44 z26,
    fromZ 70 rowZ24 y46,
    fromZ 70 rowZ21 y49,
    fromY 70 rowY52 z18,
    fromZ 70 rowZ13 y57,
    fromY 70 rowY60 z10,
    fromZ 70 rowZ8 y62,
    fromY 70 rowY68 z2,
    fromZ 70 rowZ0 y70,
    fromZ 70 rowZ125 y73,
    fromY 70 rowY76 z122,
    fromZ 70 rowZ120 y78,
    fromY 70 rowY84 z114,
    fromZ 70 rowZ109 y89,
    fromZ 70 rowZ106 y92,
    fromZ 70 rowZ104 y94,
    fromY 70 rowY96 z102,
    fromY 70 rowY100 z98,
    fromZ 70 rowZ93 y105,
    fromY 70 rowY108 z90,
    fromZ 70 rowZ88 y110,
    fromZ 70 rowZ85 y113,
    fromY 70 rowY116 z82,
    fromZ 70 rowZ77 y121,
    fromY 70 rowY124 z74,
    fromZ 70 rowZ72 y126] : List (Strip pairRep 70))
private def pairs74_1 := ([
    fromY 74 rowY0 z74,
    fromZ 74 rowZ72 y2,
    fromY 74 rowY4 z70,
    fromZ 74 rowZ66 y8,
    fromZ 74 rowZ64 y10,
    fromY 74 rowY12 z62,
    fromZ 74 rowZ61 y13,
    fromZ 74 rowZ56 y18,
    fromY 74 rowY20 z54,
    fromZ 74 rowZ50 y24,
    fromY 74 rowY28 z46,
    fromZ 74 rowZ45 y29,
    fromY 74 rowY32 z42,
    fromZ 74 rowZ40 y34,
    fromY 74 rowY36 z38,
    fromZ 74 rowZ34 y40,
    fromY 74 rowY44 z30,
    fromZ 74 rowZ29 y45,
    fromZ 74 rowZ24 y50,
    fromY 74 rowY52 z22,
    fromZ 74 rowZ21 y53,
    fromZ 74 rowZ18 y56,
    fromY 74 rowY60 z14,
    fromZ 74 rowZ13 y61,
    fromZ 74 rowZ8 y66,
    fromY 74 rowY68 z6,
    fromZ 74 rowZ2 y72,
    fromZ 74 rowZ0 y74,
    fromY 74 rowY76 z126,
    fromZ 74 rowZ125 y77,
    fromZ 74 rowZ120 y82,
    fromY 74 rowY84 z118,
    fromZ 74 rowZ114 y88,
    fromY 74 rowY92 z110,
    fromZ 74 rowZ109 y93,
    fromY 74 rowY96 z106,
    fromZ 74 rowZ104 y98,
    fromY 74 rowY100 z102,
    fromZ 74 rowZ98 y104,
    fromY 74 rowY108 z94,
    fromZ 74 rowZ93 y109,
    fromZ 74 rowZ88 y114,
    fromY 74 rowY116 z86,
    fromZ 74 rowZ85 y117,
    fromZ 74 rowZ82 y120,
    fromY 74 rowY124 z78,
    fromZ 74 rowZ77 y125] : List (Strip pairRep 74))
private def pairs78_1 := ([
    fromY 78 rowY0 z78,
    fromZ 78 rowZ77 y1,
    fromY 78 rowY4 z74,
    fromZ 78 rowZ72 y6,
    fromY 78 rowY12 z66,
    fromZ 78 rowZ64 y14,
    fromZ 78 rowZ61 y17,
    fromY 78 rowY20 z58,
    fromZ 78 rowZ56 y22,
    fromY 78 rowY28 z50,
    fromY 78 rowY32 z46,
    fromZ 78 rowZ45 y33,
    fromZ 78 rowZ42 y36,
    fromZ 78 rowZ40 y38,
    fromY 78 rowY44 z34,
    fromZ 78 rowZ29 y49,
    fromY 78 rowY52 z26,
    fromZ 78 rowZ24 y54,
    fromZ 78 rowZ21 y57,
    fromY 78 rowY60 z18,
    fromZ 78 rowZ13 y65,
    fromY 78 rowY68 z10,
    fromZ 78 rowZ8 y70,
    fromY 78 rowY76 z2,
    fromZ 78 rowZ0 y78,
    fromZ 78 rowZ125 y81,
    fromY 78 rowY84 z122,
    fromZ 78 rowZ120 y86,
    fromY 78 rowY92 z114,
    fromY 78 rowY96 z110,
    fromZ 78 rowZ109 y97,
    fromZ 78 rowZ106 y100,
    fromZ 78 rowZ104 y102,
    fromY 78 rowY108 z98,
    fromZ 78 rowZ93 y113,
    fromY 78 rowY116 z90,
    fromZ 78 rowZ88 y118,
    fromZ 78 rowZ85 y121,
    fromY 78 rowY124 z82] : List (Strip pairRep 78))
private def pairs82_1 := ([
    fromY 82 rowY0 z82,
    fromY 82 rowY4 z78,
    fromZ 82 rowZ77 y5,
    fromZ 82 rowZ72 y10,
    fromY 82 rowY12 z70,
    fromZ 82 rowZ66 y16,
    fromZ 82 rowZ64 y18,
    fromY 82 rowY20 z62,
    fromZ 82 rowZ61 y21,
    fromZ 82 rowZ56 y26,
    fromY 82 rowY28 z54,
    fromY 82 rowY32 z50,
    fromY 82 rowY36 z46,
    fromZ 82 rowZ45 y37,
    fromZ 82 rowZ42 y40,
    fromZ 82 rowZ40 y42,
    fromY 82 rowY44 z38,
    fromZ 82 rowZ34 y48,
    fromY 82 rowY52 z30,
    fromZ 82 rowZ29 y53,
    fromZ 82 rowZ24 y58,
    fromY 82 rowY60 z22,
    fromZ 82 rowZ21 y61,
    fromZ 82 rowZ18 y64,
    fromY 82 rowY68 z14,
    fromZ 82 rowZ13 y69,
    fromZ 82 rowZ8 y74,
    fromY 82 rowY76 z6,
    fromZ 82 rowZ2 y80,
    fromZ 82 rowZ0 y82,
    fromY 82 rowY84 z126,
    fromZ 82 rowZ125 y85,
    fromZ 82 rowZ120 y90,
    fromY 82 rowY92 z118,
    fromY 82 rowY96 z114,
    fromY 82 rowY100 z110,
    fromZ 82 rowZ109 y101,
    fromZ 82 rowZ106 y104,
    fromZ 82 rowZ104 y106,
    fromY 82 rowY108 z102,
    fromZ 82 rowZ98 y112,
    fromY 82 rowY116 z94,
    fromZ 82 rowZ93 y117,
    fromZ 82 rowZ88 y122,
    fromY 82 rowY124 z86,
    fromZ 82 rowZ85 y125] : List (Strip pairRep 82))
private def pairs86_1 := ([
    fromY 86 rowY0 z86,
    fromZ 86 rowZ85 y1,
    fromY 86 rowY4 z82,
    fromZ 86 rowZ77 y9,
    fromY 86 rowY12 z74,
    fromZ 86 rowZ72 y14,
    fromY 86 rowY20 z66,
    fromZ 86 rowZ64 y22,
    fromZ 86 rowZ61 y25,
    fromY 86 rowY28 z58,
    fromZ 86 rowZ56 y30,
    fromY 86 rowY32 z54,
    fromY 86 rowY36 z50,
    fromZ 86 rowZ45 y41,
    fromZ 86 rowZ42 y44,
    fromZ 86 rowZ40 y46,
    fromY 86 rowY52 z34,
    fromZ 86 rowZ29 y57,
    fromY 86 rowY60 z26,
    fromZ 86 rowZ24 y62,
    fromZ 86 rowZ21 y65,
    fromY 86 rowY68 z18,
    fromZ 86 rowZ13 y73,
    fromY 86 rowY76 z10,
    fromZ 86 rowZ8 y78,
    fromY 86 rowY84 z2,
    fromZ 86 rowZ0 y86,
    fromZ 86 rowZ125 y89,
    fromY 86 rowY92 z122,
    fromZ 86 rowZ120 y94,
    fromY 86 rowY96 z118,
    fromY 86 rowY100 z114,
    fromZ 86 rowZ109 y105,
    fromZ 86 rowZ106 y108,
    fromZ 86 rowZ104 y110,
    fromY 86 rowY116 z98,
    fromZ 86 rowZ93 y121,
    fromY 86 rowY124 z90,
    fromZ 86 rowZ88 y126] : List (Strip pairRep 86))
private def pairs90_1 := ([
    fromY 90 rowY0 z90,
    fromZ 90 rowZ88 y2,
    fromY 90 rowY4 z86,
    fromZ 90 rowZ85 y5,
    fromZ 90 rowZ82 y8,
    fromY 90 rowY12 z78,
    fromZ 90 rowZ77 y13,
    fromZ 90 rowZ72 y18,
    fromY 90 rowY20 z70,
    fromZ 90 rowZ66 y24,
    fromZ 90 rowZ64 y26,
    fromY 90 rowY28 z62,
    fromZ 90 rowZ61 y29,
    fromY 90 rowY32 z58,
    fromZ 90 rowZ56 y34,
    fromY 90 rowY36 z54,
    fromZ 90 rowZ50 y40,
    fromY 90 rowY44 z46,
    fromZ 90 rowZ45 y45,
    fromZ 90 rowZ42 y48,
    fromZ 90 rowZ40 y50,
    fromY 90 rowY52 z38,
    fromZ 90 rowZ34 y56,
    fromY 90 rowY60 z30,
    fromZ 90 rowZ29 y61,
    fromZ 90 rowZ24 y66,
    fromY 90 rowY68 z22,
    fromZ 90 rowZ21 y69,
    fromZ 90 rowZ18 y72,
    fromY 90 rowY76 z14,
    fromZ 90 rowZ13 y77,
    fromZ 90 rowZ8 y82,
    fromY 90 rowY84 z6,
    fromZ 90 rowZ2 y88,
    fromZ 90 rowZ0 y90,
    fromY 90 rowY92 z126,
    fromZ 90 rowZ125 y93,
    fromY 90 rowY96 z122,
    fromZ 90 rowZ120 y98,
    fromY 90 rowY100 z118,
    fromZ 90 rowZ114 y104,
    fromY 90 rowY108 z110,
    fromZ 90 rowZ109 y109,
    fromZ 90 rowZ106 y112,
    fromZ 90 rowZ104 y114,
    fromY 90 rowY116 z102,
    fromZ 90 rowZ98 y120,
    fromY 90 rowY124 z94,
    fromZ 90 rowZ93 y125] : List (Strip pairRep 90))
private def pairs94_1 := ([
    fromY 94 rowY0 z94,
    fromZ 94 rowZ93 y1,
    fromY 94 rowY4 z90,
    fromZ 94 rowZ88 y6,
    fromZ 94 rowZ85 y9,
    fromY 94 rowY12 z82,
    fromZ 94 rowZ77 y17,
    fromY 94 rowY20 z74,
    fromZ 94 rowZ72 y22,
    fromY 94 rowY28 z66,
    fromZ 94 rowZ64 y30,
    fromY 94 rowY32 z62,
    fromZ 94 rowZ61 y33,
    fromY 94 rowY36 z58,
    fromZ 94 rowZ56 y38,
    fromY 94 rowY44 z50,
    fromZ 94 rowZ45 y49,
    fromZ 94 rowZ42 y52,
    fromZ 94 rowZ40 y54,
    fromY 94 rowY60 z34,
    fromZ 94 rowZ29 y65,
    fromY 94 rowY68 z26,
    fromZ 94 rowZ24 y70,
    fromZ 94 rowZ21 y73,
    fromY 94 rowY76 z18,
    fromZ 94 rowZ13 y81,
    fromY 94 rowY84 z10,
    fromZ 94 rowZ8 y86,
    fromY 94 rowY92 z2,
    fromZ 94 rowZ0 y94,
    fromY 94 rowY96 z126,
    fromZ 94 rowZ125 y97,
    fromY 94 rowY100 z122,
    fromZ 94 rowZ120 y102,
    fromY 94 rowY108 z114,
    fromZ 94 rowZ109 y113,
    fromZ 94 rowZ106 y116,
    fromZ 94 rowZ104 y118,
    fromY 94 rowY124 z98] : List (Strip pairRep 94))
private def pairs98_1 := ([
    fromY 98 rowY0 z98,
    fromY 98 rowY4 z94,
    fromZ 98 rowZ93 y5,
    fromZ 98 rowZ88 y10,
    fromY 98 rowY12 z86,
    fromZ 98 rowZ85 y13,
    fromZ 98 rowZ82 y16,
    fromY 98 rowY20 z78,
    fromZ 98 rowZ77 y21,
    fromZ 98 rowZ72 y26,
    fromY 98 rowY28 z70,
    fromY 98 rowY32 z66,
    fromZ 98 rowZ64 y34,
    fromY 98 rowY36 z62,
    fromZ 98 rowZ61 y37,
    fromZ 98 rowZ56 y42,
    fromY 98 rowY44 z54,
    fromZ 98 rowZ50 y48,
    fromY 98 rowY52 z46,
    fromZ 98 rowZ45 y53,
    fromZ 98 rowZ42 y56,
    fromZ 98 rowZ40 y58,
    fromY 98 rowY60 z38,
    fromZ 98 rowZ34 y64,
    fromY 98 rowY68 z30,
    fromZ 98 rowZ29 y69,
    fromZ 98 rowZ24 y74,
    fromY 98 rowY76 z22,
    fromZ 98 rowZ21 y77,
    fromZ 98 rowZ18 y80,
    fromY 98 rowY84 z14,
    fromZ 98 rowZ13 y85,
    fromZ 98 rowZ8 y90,
    fromY 98 rowY92 z6,
    fromY 98 rowY96 z2,
    fromZ 98 rowZ0 y98,
    fromY 98 rowY100 z126,
    fromZ 98 rowZ125 y101,
    fromZ 98 rowZ120 y106,
    fromY 98 rowY108 z118,
    fromZ 98 rowZ114 y112,
    fromY 98 rowY116 z110,
    fromZ 98 rowZ109 y117,
    fromZ 98 rowZ106 y120,
    fromZ 98 rowZ104 y122,
    fromY 98 rowY124 z102] : List (Strip pairRep 98))
private def pairs102_1 := ([
    fromY 102 rowY0 z102,
    fromY 102 rowY4 z98,
    fromZ 102 rowZ93 y9,
    fromY 102 rowY12 z90,
    fromZ 102 rowZ88 y14,
    fromZ 102 rowZ85 y17,
    fromY 102 rowY20 z82,
    fromZ 102 rowZ77 y25,
    fromY 102 rowY28 z74,
    fromZ 102 rowZ72 y30,
    fromY 102 rowY32 z70,
    fromY 102 rowY36 z66,
    fromZ 102 rowZ64 y38,
    fromZ 102 rowZ61 y41,
    fromY 102 rowY44 z58,
    fromZ 102 rowZ56 y46,
    fromY 102 rowY52 z50,
    fromZ 102 rowZ45 y57,
    fromZ 102 rowZ42 y60,
    fromZ 102 rowZ40 y62,
    fromY 102 rowY68 z34,
    fromZ 102 rowZ29 y73,
    fromY 102 rowY76 z26,
    fromZ 102 rowZ24 y78,
    fromZ 102 rowZ21 y81,
    fromY 102 rowY84 z18,
    fromZ 102 rowZ13 y89,
    fromY 102 rowY92 z10,
    fromZ 102 rowZ8 y94,
    fromY 102 rowY96 z6,
    fromY 102 rowY100 z2,
    fromZ 102 rowZ0 y102,
    fromZ 102 rowZ125 y105,
    fromY 102 rowY108 z122,
    fromZ 102 rowZ120 y110,
    fromY 102 rowY116 z114,
    fromZ 102 rowZ109 y121,
    fromZ 102 rowZ106 y124,
    fromZ 102 rowZ104 y126] : List (Strip pairRep 102))
private def pairs106_1 := ([
    fromY 106 rowY0 z106,
    fromZ 106 rowZ104 y2,
    fromY 106 rowY4 z102,
    fromZ 106 rowZ98 y8,
    fromY 106 rowY12 z94,
    fromZ 106 rowZ93 y13,
    fromZ 106 rowZ88 y18,
    fromY 106 rowY20 z86,
    fromZ 106 rowZ85 y21,
    fromZ 106 rowZ82 y24,
    fromY 106 rowY28 z78,
    fromZ 106 rowZ77 y29,
    fromY 106 rowY32 z74,
    fromZ 106 rowZ72 y34,
    fromY 106 rowY36 z70,
    fromZ 106 rowZ66 y40,
    fromZ 106 rowZ64 y42,
    fromY 106 rowY44 z62,
    fromZ 106 rowZ61 y45,
    fromZ 106 rowZ56 y50,
    fromY 106 rowY52 z54,
    fromZ 106 rowZ50 y56,
    fromY 106 rowY60 z46,
    fromZ 106 rowZ45 y61,
    fromZ 106 rowZ42 y64,
    fromZ 106 rowZ40 y66,
    fromY 106 rowY68 z38,
    fromZ 106 rowZ34 y72,
    fromY 106 rowY76 z30,
    fromZ 106 rowZ29 y77,
    fromZ 106 rowZ24 y82,
    fromY 106 rowY84 z22,
    fromZ 106 rowZ21 y85,
    fromZ 106 rowZ18 y88,
    fromY 106 rowY92 z14,
    fromZ 106 rowZ13 y93,
    fromY 106 rowY96 z10,
    fromZ 106 rowZ8 y98,
    fromY 106 rowY100 z6,
    fromZ 106 rowZ2 y104,
    fromZ 106 rowZ0 y106,
    fromY 106 rowY108 z126,
    fromZ 106 rowZ125 y109,
    fromZ 106 rowZ120 y114,
    fromY 106 rowY116 z118,
    fromZ 106 rowZ114 y120,
    fromY 106 rowY124 z110,
    fromZ 106 rowZ109 y125] : List (Strip pairRep 106))
private def pairs110_1 := ([
    fromY 110 rowY0 z110,
    fromZ 110 rowZ109 y1,
    fromZ 110 rowZ106 y4,
    fromZ 110 rowZ104 y6,
    fromY 110 rowY12 z98,
    fromZ 110 rowZ93 y17,
    fromY 110 rowY20 z90,
    fromZ 110 rowZ88 y22,
    fromZ 110 rowZ85 y25,
    fromY 110 rowY28 z82,
    fromY 110 rowY32 z78,
    fromZ 110 rowZ77 y33,
    fromY 110 rowY36 z74,
    fromZ 110 rowZ72 y38,
    fromY 110 rowY44 z66,
    fromZ 110 rowZ64 y46,
    fromZ 110 rowZ61 y49,
    fromY 110 rowY52 z58,
    fromZ 110 rowZ56 y54,
    fromY 110 rowY60 z50,
    fromZ 110 rowZ45 y65,
    fromZ 110 rowZ42 y68,
    fromZ 110 rowZ40 y70,
    fromY 110 rowY76 z34,
    fromZ 110 rowZ29 y81,
    fromY 110 rowY84 z26,
    fromZ 110 rowZ24 y86,
    fromZ 110 rowZ21 y89,
    fromY 110 rowY92 z18,
    fromY 110 rowY96 z14,
    fromZ 110 rowZ13 y97,
    fromY 110 rowY100 z10,
    fromZ 110 rowZ8 y102,
    fromY 110 rowY108 z2,
    fromZ 110 rowZ0 y110,
    fromZ 110 rowZ125 y113,
    fromY 110 rowY116 z122,
    fromZ 110 rowZ120 y118,
    fromY 110 rowY124 z114] : List (Strip pairRep 110))
private def pairs114_1 := ([
    fromY 114 rowY0 z114,
    fromY 114 rowY4 z110,
    fromZ 114 rowZ109 y5,
    fromZ 114 rowZ106 y8,
    fromZ 114 rowZ104 y10,
    fromY 114 rowY12 z102,
    fromZ 114 rowZ98 y16,
    fromY 114 rowY20 z94,
    fromZ 114 rowZ93 y21,
    fromZ 114 rowZ88 y26,
    fromY 114 rowY28 z86,
    fromZ 114 rowZ85 y29,
    fromY 114 rowY32 z82,
    fromY 114 rowY36 z78,
    fromZ 114 rowZ77 y37,
    fromZ 114 rowZ72 y42,
    fromY 114 rowY44 z70,
    fromZ 114 rowZ66 y48,
    fromZ 114 rowZ64 y50,
    fromY 114 rowY52 z62,
    fromZ 114 rowZ61 y53,
    fromZ 114 rowZ56 y58,
    fromY 114 rowY60 z54,
    fromZ 114 rowZ50 y64,
    fromY 114 rowY68 z46,
    fromZ 114 rowZ45 y69,
    fromZ 114 rowZ42 y72,
    fromZ 114 rowZ40 y74,
    fromY 114 rowY76 z38,
    fromZ 114 rowZ34 y80,
    fromY 114 rowY84 z30,
    fromZ 114 rowZ29 y85,
    fromZ 114 rowZ24 y90,
    fromY 114 rowY92 z22,
    fromZ 114 rowZ21 y93,
    fromY 114 rowY96 z18,
    fromY 114 rowY100 z14,
    fromZ 114 rowZ13 y101,
    fromZ 114 rowZ8 y106,
    fromY 114 rowY108 z6,
    fromZ 114 rowZ2 y112,
    fromZ 114 rowZ0 y114,
    fromY 114 rowY116 z126,
    fromZ 114 rowZ125 y117,
    fromZ 114 rowZ120 y122,
    fromY 114 rowY124 z118] : List (Strip pairRep 114))
private def pairs118_1 := ([
    fromY 118 rowY0 z118,
    fromY 118 rowY4 z114,
    fromZ 118 rowZ109 y9,
    fromZ 118 rowZ106 y12,
    fromZ 118 rowZ104 y14,
    fromY 118 rowY20 z98,
    fromZ 118 rowZ93 y25,
    fromY 118 rowY28 z90,
    fromZ 118 rowZ88 y30,
    fromY 118 rowY32 z86,
    fromZ 118 rowZ85 y33,
    fromY 118 rowY36 z82,
    fromZ 118 rowZ77 y41,
    fromY 118 rowY44 z74,
    fromZ 118 rowZ72 y46,
    fromY 118 rowY52 z66,
    fromZ 118 rowZ64 y54,
    fromZ 118 rowZ61 y57,
    fromY 118 rowY60 z58,
    fromZ 118 rowZ56 y62,
    fromY 118 rowY68 z50,
    fromZ 118 rowZ45 y73,
    fromZ 118 rowZ42 y76,
    fromZ 118 rowZ40 y78,
    fromY 118 rowY84 z34,
    fromZ 118 rowZ29 y89,
    fromY 118 rowY92 z26,
    fromZ 118 rowZ24 y94,
    fromY 118 rowY96 z22,
    fromZ 118 rowZ21 y97,
    fromY 118 rowY100 z18,
    fromZ 118 rowZ13 y105,
    fromY 118 rowY108 z10,
    fromZ 118 rowZ8 y110,
    fromY 118 rowY116 z2,
    fromZ 118 rowZ0 y118,
    fromZ 118 rowZ125 y121,
    fromY 118 rowY124 z122,
    fromZ 118 rowZ120 y126] : List (Strip pairRep 118))
private def pairs122_1 := ([
    fromY 122 rowY0 z122,
    fromZ 122 rowZ120 y2,
    fromY 122 rowY4 z118,
    fromZ 122 rowZ114 y8,
    fromY 122 rowY12 z110,
    fromZ 122 rowZ109 y13,
    fromZ 122 rowZ106 y16,
    fromZ 122 rowZ104 y18,
    fromY 122 rowY20 z102,
    fromZ 122 rowZ98 y24,
    fromY 122 rowY28 z94,
    fromZ 122 rowZ93 y29,
    fromY 122 rowY32 z90,
    fromZ 122 rowZ88 y34,
    fromY 122 rowY36 z86,
    fromZ 122 rowZ85 y37,
    fromZ 122 rowZ82 y40,
    fromY 122 rowY44 z78,
    fromZ 122 rowZ77 y45,
    fromZ 122 rowZ72 y50,
    fromY 122 rowY52 z70,
    fromZ 122 rowZ66 y56,
    fromZ 122 rowZ64 y58,
    fromY 122 rowY60 z62,
    fromZ 122 rowZ61 y61,
    fromZ 122 rowZ56 y66,
    fromY 122 rowY68 z54,
    fromZ 122 rowZ50 y72,
    fromY 122 rowY76 z46,
    fromZ 122 rowZ45 y77,
    fromZ 122 rowZ42 y80,
    fromZ 122 rowZ40 y82,
    fromY 122 rowY84 z38,
    fromZ 122 rowZ34 y88,
    fromY 122 rowY92 z30,
    fromZ 122 rowZ29 y93,
    fromY 122 rowY96 z26,
    fromZ 122 rowZ24 y98,
    fromY 122 rowY100 z22,
    fromZ 122 rowZ21 y101,
    fromZ 122 rowZ18 y104,
    fromY 122 rowY108 z14,
    fromZ 122 rowZ13 y109,
    fromZ 122 rowZ8 y114,
    fromY 122 rowY116 z6,
    fromZ 122 rowZ2 y120,
    fromZ 122 rowZ0 y122,
    fromY 122 rowY124 z126,
    fromZ 122 rowZ125 y125] : List (Strip pairRep 122))
private def pairs126_1 := ([
    fromY 126 rowY0 z126,
    fromZ 126 rowZ125 y1,
    fromY 126 rowY4 z122,
    fromZ 126 rowZ120 y6,
    fromY 126 rowY12 z114,
    fromZ 126 rowZ109 y17,
    fromZ 126 rowZ106 y20,
    fromZ 126 rowZ104 y22,
    fromY 126 rowY28 z98,
    fromY 126 rowY32 z94,
    fromZ 126 rowZ93 y33,
    fromY 126 rowY36 z90,
    fromZ 126 rowZ88 y38,
    fromZ 126 rowZ85 y41,
    fromY 126 rowY44 z82,
    fromZ 126 rowZ77 y49,
    fromY 126 rowY52 z74,
    fromZ 126 rowZ72 y54,
    fromY 126 rowY60 z66,
    fromZ 126 rowZ64 y62,
    fromZ 126 rowZ61 y65,
    fromY 126 rowY68 z58,
    fromZ 126 rowZ56 y70,
    fromY 126 rowY76 z50,
    fromZ 126 rowZ45 y81,
    fromZ 126 rowZ42 y84,
    fromZ 126 rowZ40 y86,
    fromY 126 rowY92 z34,
    fromY 126 rowY96 z30,
    fromZ 126 rowZ29 y97,
    fromY 126 rowY100 z26,
    fromZ 126 rowZ24 y102,
    fromZ 126 rowZ21 y105,
    fromY 126 rowY108 z18,
    fromZ 126 rowZ13 y113,
    fromY 126 rowY116 z10,
    fromZ 126 rowZ8 y118,
    fromY 126 rowY124 z2,
    fromZ 126 rowZ0 y126] : List (Strip pairRep 126))
private def rows2 := ([
    shiftX 2 pairs2_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 2 pairs122_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 2 pairs106_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 2 pairs90_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 2 pairs74_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 2 pairs66_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 2 pairs58_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 2 pairs42_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 2 pairs26_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 2 pairs10_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 2))
private def rows6 := ([
    shiftX 6 pairs6_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 6 pairs126_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 6 pairs110_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 6 pairs94_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 6 pairs78_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 6 pairs70_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 6 pairs62_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 6 pairs46_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 6 pairs30_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 6 pairs14_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 6))
private def rows10 := ([
    shiftX 10 pairs10_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 10 pairs2_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 10 pairs114_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 10 pairs98_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 10 pairs82_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 10 pairs74_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 10 pairs66_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 10 pairs50_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 10 pairs34_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 10 pairs18_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 10))
private def rows14 := ([
    shiftX 14 pairs14_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 14 pairs6_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 14 pairs118_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 14 pairs102_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 14 pairs86_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 14 pairs78_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 14 pairs70_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 14 pairs54_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 14 pairs38_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 14 pairs22_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 14))
private def rows18 := ([
    shiftX 18 pairs18_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 18 pairs10_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 18 pairs122_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 18 pairs106_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 18 pairs90_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 18 pairs82_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 18 pairs74_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 18 pairs58_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 18 pairs42_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 18 pairs26_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 18))
private def rows22 := ([
    shiftX 22 pairs22_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 22 pairs14_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 22 pairs126_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 22 pairs110_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 22 pairs94_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 22 pairs86_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 22 pairs78_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 22 pairs62_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 22 pairs46_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 22 pairs30_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 22))
private def rows26 := ([
    shiftX 26 pairs26_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 26 pairs18_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 26 pairs2_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 26 pairs114_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 26 pairs98_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 26 pairs90_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 26 pairs82_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 26 pairs66_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 26 pairs50_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 26 pairs34_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 26))
private def rows30 := ([
    shiftX 30 pairs30_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 30 pairs22_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 30 pairs6_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 30 pairs118_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 30 pairs102_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 30 pairs94_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 30 pairs86_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 30 pairs70_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 30 pairs54_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 30 pairs38_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 30))
private def rows34 := ([
    shiftX 34 pairs34_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 34 pairs26_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 34 pairs10_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 34 pairs122_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 34 pairs106_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 34 pairs98_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 34 pairs90_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 34 pairs74_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 34 pairs58_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 34 pairs42_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 34))
private def rows38 := ([
    shiftX 38 pairs38_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 38 pairs30_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 38 pairs14_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 38 pairs126_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 38 pairs110_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 38 pairs102_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 38 pairs94_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 38 pairs78_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 38 pairs62_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 38 pairs46_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 38))
private def rows42 := ([
    shiftX 42 pairs42_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 42 pairs34_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 42 pairs18_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 42 pairs2_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 42 pairs114_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 42 pairs106_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 42 pairs98_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 42 pairs82_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 42 pairs66_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 42 pairs50_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 42))
private def rows46 := ([
    shiftX 46 pairs46_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 46 pairs38_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 46 pairs22_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 46 pairs6_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 46 pairs118_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 46 pairs110_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 46 pairs102_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 46 pairs86_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 46 pairs70_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 46 pairs54_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 46))
private def rows50 := ([
    shiftX 50 pairs50_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 50 pairs42_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 50 pairs26_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 50 pairs10_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 50 pairs122_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 50 pairs114_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 50 pairs106_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 50 pairs90_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 50 pairs74_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 50 pairs58_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 50))
private def rows54 := ([
    shiftX 54 pairs54_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 54 pairs46_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 54 pairs30_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 54 pairs14_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 54 pairs126_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 54 pairs118_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 54 pairs110_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 54 pairs94_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 54 pairs78_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 54 pairs62_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 54))
private def rows58 := ([
    shiftX 58 pairs58_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 58 pairs50_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 58 pairs34_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 58 pairs18_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 58 pairs2_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 58 pairs122_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 58 pairs114_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 58 pairs98_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 58 pairs82_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 58 pairs66_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 58))
private def rows62 := ([
    shiftX 62 pairs62_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 62 pairs54_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 62 pairs38_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 62 pairs22_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 62 pairs6_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 62 pairs126_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 62 pairs118_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 62 pairs102_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 62 pairs86_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 62 pairs70_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 62))
private def rows66 := ([
    shiftX 66 pairs66_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 66 pairs58_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 66 pairs42_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 66 pairs26_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 66 pairs10_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 66 pairs2_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 66 pairs122_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 66 pairs106_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 66 pairs90_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 66 pairs74_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 66))
private def rows70 := ([
    shiftX 70 pairs70_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 70 pairs62_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 70 pairs46_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 70 pairs30_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 70 pairs14_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 70 pairs6_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 70 pairs126_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 70 pairs110_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 70 pairs94_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 70 pairs78_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 70))
private def rows74 := ([
    shiftX 74 pairs74_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 74 pairs66_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 74 pairs50_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 74 pairs34_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 74 pairs18_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 74 pairs10_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 74 pairs2_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 74 pairs114_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 74 pairs98_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 74 pairs82_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 74))
private def rows78 := ([
    shiftX 78 pairs78_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 78 pairs70_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 78 pairs54_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 78 pairs38_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 78 pairs22_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 78 pairs14_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 78 pairs6_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 78 pairs118_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 78 pairs102_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 78 pairs86_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 78))
private def rows82 := ([
    shiftX 82 pairs82_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 82 pairs74_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 82 pairs58_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 82 pairs42_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 82 pairs26_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 82 pairs18_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 82 pairs10_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 82 pairs122_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 82 pairs106_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 82 pairs90_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 82))
private def rows86 := ([
    shiftX 86 pairs86_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 86 pairs78_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 86 pairs62_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 86 pairs46_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 86 pairs30_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 86 pairs22_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 86 pairs14_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 86 pairs126_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 86 pairs110_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 86 pairs94_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 86))
private def rows90 := ([
    shiftX 90 pairs90_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 90 pairs82_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 90 pairs66_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 90 pairs50_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 90 pairs34_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 90 pairs26_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 90 pairs18_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 90 pairs2_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 90 pairs114_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 90 pairs98_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 90))
private def rows94 := ([
    shiftX 94 pairs94_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 94 pairs86_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 94 pairs70_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 94 pairs54_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 94 pairs38_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 94 pairs30_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 94 pairs22_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 94 pairs6_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 94 pairs118_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 94 pairs102_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 94))
private def rows98 := ([
    shiftX 98 pairs98_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 98 pairs90_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 98 pairs74_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 98 pairs58_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 98 pairs42_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 98 pairs34_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 98 pairs26_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 98 pairs10_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 98 pairs122_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 98 pairs106_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 98))
private def rows102 := ([
    shiftX 102 pairs102_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 102 pairs94_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 102 pairs78_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 102 pairs62_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 102 pairs46_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 102 pairs38_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 102 pairs30_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 102 pairs14_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 102 pairs126_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 102 pairs110_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 102))
private def rows106 := ([
    shiftX 106 pairs106_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 106 pairs98_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 106 pairs82_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 106 pairs66_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 106 pairs50_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 106 pairs42_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 106 pairs34_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 106 pairs18_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 106 pairs2_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 106 pairs114_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 106))
private def rows110 := ([
    shiftX 110 pairs110_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 110 pairs102_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 110 pairs86_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 110 pairs70_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 110 pairs54_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 110 pairs46_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 110 pairs38_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 110 pairs22_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 110 pairs6_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 110 pairs118_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 110))
private def rows114 := ([
    shiftX 114 pairs114_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 114 pairs106_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 114 pairs90_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 114 pairs74_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 114 pairs58_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 114 pairs50_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 114 pairs42_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 114 pairs26_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 114 pairs10_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 114 pairs122_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 114))
private def rows118 := ([
    shiftX 118 pairs118_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 118 pairs110_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 118 pairs94_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 118 pairs78_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 118 pairs62_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 118 pairs54_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 118 pairs46_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 118 pairs30_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 118 pairs14_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 118 pairs126_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 118))
private def rows122 := ([
    shiftX 122 pairs122_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 122 pairs114_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 122 pairs98_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 122 pairs82_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 122 pairs66_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 122 pairs58_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 122 pairs50_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 122 pairs34_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 122 pairs18_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 122 pairs2_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 122))
private def rows126 := ([
    shiftX 126 pairs126_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 126 pairs118_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 126 pairs102_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 126 pairs86_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 126 pairs70_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 126 pairs62_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 126 pairs54_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 126 pairs38_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 126 pairs22_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 126 pairs6_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 126))
private def patch2 := 0xc29b6a281b248331415c4ff2663522d933e0028711aa82c6970340155c57c000aa49056e04c068ae3827c3391b009c477f7c210a257db032790a6d81dac3b53835b8f98a008e2de1d70570048ad02a6042774006a3849a1a4c2ee2814ce44331867619597425ce57ab609ee7ea2b02eb9101d89f12afbc80b8a0cc9c06391dc63018797c3682ba0a72a41420bec5208b6136fc03637115580d610eee800a26087619b8c68cd020b9485c0486ca05e430e9e8884160a4838100409628881c8bfe72c051a344320a8e19d8600987098f8294a2c1f00c6a2997601932a43f053415ec204a84a018c13197e1820a9e0445104b637d2586a38c614813f0fdb2e01503eba515333085d822431180c13b5242b418c211eb904f80f2f6064a0a0a000870bcf00041b0ba0401b98c4c301d6a8ab4c1031d31d817be992c102a78928d017141d6580f51be3ce04bc2277a002d403bd8430c8419c00124191a111f19d77050f154ae81fdba81f0033e3c9aa28b8cf0e70ca45c218828304d5841248fb42e0742f50ca050f1f4798060c5b5781035c200417b8e4d1e02ab6f54181aeb6d8a410c91b4ae076ed1603022b7b31a827c9373780cb9fd060158068b3500b58bc0181baae59f40c21f22be041b0d50d09dc8806c0459c5706c112d8714e0347110da012c785328217ac570c1269359ee09b25051c02df243948428c49378272013eba044d0496c02bc19799812899fce013449ca3e073c5d6cf0cb14444001cdb755b00a2d22e0e05be81b0000bc1b9b0800241b674067e1815c09328e4d203705d1278a3b99c7582d49d91720992390f0040333135004bc3504812c8dd8d202270bc40046e3b2d500b6c1a3e4502568afa18d68816200bc8388c80a7c006003028c7c9c1186d768e04834542d019cb4d75420f114e3615e0826d008de5a96d85c1b62368210db24e21388ec5e4013e71d19816712ebc869b9a347e08e66f51c19d547f7881a3b7a25c1208b1a0a061ee6822
private def patch6 := 0xc48a7c900b51a9f2061e0cbce801cd6ef3c046cfbeed03d489c5f00aa4c861c0874387a437e292731011e5c5cc01798a9ec013b993af607328bf5d01659be2480d6cce4c006ca6c87a00832c9e502a59569201e84335ac0311d46760b2e2804b03f182cc7810910ef300d6860f240a7eaec3c098e67db582593755cc15dc4431c0b1e4e4561559416b582988c08f405aa6c8f60aa4471ec14577d66e827a34417410e2011ce09fe3068605910be5a869eab5088076e649ec03833481904c37083202aba671701215da24c05fae8ee904dd616dc823ebcb164151036c1e0622a276802ac41fcc0604bcc7f41580d62e60a4a5c22b02dc81b42016cc8b5540eee258c404fd2814b0d891144c01f53cd8681321364b4260523c680c387ea5b821ab808a40bb1b4e160816f99ac0d850dc458081adce20273e3646e11b13442100b92d9e50014ccf2d0008651b9a09b0b4ddd020f505c682bb95613408e5fad802a949343201fe94cad81cf35aaf815e48582a058285f85014b92cea82b31035241508ceb4e024104abf01c58e10d848ec2ea6c1295bb1760a3aad82703b74219a809acb35043081fa88a03d6f4ae3002395abc08fe384c680a164d84207dd048900ac787f070028cbe3a015c8241460a4ca50311d7208240026eb22248442e5e18438568eae401a65afb88283aa054c2cc87a6f8492ce001e011d960938028c9072c222658a5204ef0be4200fd96c6781a645910c31f594bd405211e9580890950aa82313a92a8086e5090002ecc8351008a908f002093ec164133d9300e2a189956e05680660482999d8580105df30d816ece56800cde5fe5e05064458c003de598c41a329393f000d8faf302a811248803bda5e78032a32fb1042467b1d8275ac74702730a6f4c1ab6238b5130f864da8106b67c44041575ec21644fe22403db74103801a49e51005ecfcf2c102b2b054033c08fb402a48474b40cc2202580532d7ef400248234a069694d60c3195c592c0a289a455053d12cae01b4c036d43161c98c00132cbf3d00ad8c4ff817145e334119c315920a980b0ce0be81638d01f494dc4022fa462c411972842f14893a93f0612bba10800f06575618eadb05d046a69ab6913b45960c329852d0405286eb73032e76d2d061bba519414680e36a0a7a30d0900576559b00eb4833f41228c15080a6a1153600bd427c481b48fbd1413c94394c07aacce6102ab8ae8e069a16f0dc32619299e053f1552809ec341c2817142e61c1304b0c70099e3da310113345c8868124a114013e461e0008f189c903754c780840c4920580429a6e2a0924bf9550a478dc450280a3a2980e12050ea09f8395cd04b00f92d027407c7fc1044485d600252386b051617ebd007148c0240b96201c20304377930b4b83c5986402658942f15f103c05a90e53d032d7671c813945548c4b452fe66213d214e003426974b023a2df70032a4fac2e0a2a3356008e616fcb00d144c70404496968809949a16d022c8d42908874566f00c50526a202e4b9b360cc7554510a8f04c468148c930061610aab0102bc88c24044dc8100c30e1ba8ae09da8b0e801918a4cc826c27f0d442be4002a0990a886704ca2d2fb81d23e4194081a292b40498c230404ad4b6d482071e3ac80c084c69a1736f295200d8898dd009d46155c00ac5a718088655e9c01508da6404a742f7b0049856f0c02c4e32c4049a5bc06019a3f652094503418019f87105c02da7352c02759d244c0fd584c30092eb54280cf73426d801242a7c403dcd06e4162af55c204eb3da3c02360499bc134d1c16001b51613b0c736024185db94dba82f559bbec29a25a5a004526524e821cb135e80570106f00069165250507140198dd53bb15006b22228612d3071e30ca75284402268e09f40d55f38d4069cd125402ae820a4854b3e97680e35dda12013318049094d79335064229358804c133e7e00d101a1609318b22a8484c5a0c029da1708408d8a758d02da43d89005c086dd012bd112a2018cbdb0b03d2537330150ae8b580d21ec9f004fa5534404e433a2581c8bbb0680d85c23b81676756fd04d1020c788c02dec28139c8c20c146628757136b78c7305d0aa59fc0d350bdc8075e7f2b8047b19117018cb937e80ee197bda04ca30f4a14db076a681d29afb2447b54862a04b41634b00c72a7b1003744f0ac03d1a2d9e24ecb4edf04d53166502282e73b0049e2405c052b01919111a4ab9981b8bbb0d006d214a7a09209ccc7129f61956840ec490a432bd051e401a5005ea03a3660f500c143d15c05ba19a241878ae18e022583e74803e111d7c1034ebcc8072ce706003227988881b53b60980eb868594078eb2e22004c3f1a1822aa1b790337c1288a0872af57609a3802d988c9c331f4001206b6e0826bad7c016a7731f892e41119000461b9a8191067db0189171d3e01b1bae0e00905fdab428d0a70bd096b53d838160a86b500b95e32c8010c67f49047438ee0015b3f2220130c849ec081ea99cb022c7faa68001c32308128cfa950022a5db4702497b6d28a10b021288fcd8c248002b07d39022e6794401d2b701ec0c21b93c8045f014ce03377663100c82b3bbc0fd569b4802490610d00b2838838e409b95a40db1784400528ee99301d705d9c01ab39327411c9191e81498eedc104b20907b81a8b962300db4c65700438ee5dc03d06762380503e074c12d458158044affc29001069749820c0df9140bfd61cf808a2719bd0a0171b1101ab213a7420e60d88c07b8c60d70c313f0ea824d91645000f9bb4c8053af4cc900ee54974801340a43831b51687e38c491c3302a95b7428a3191e6e00dc5b78a80642ded5d012929f968129b2b9880f94aacac09086b4cb0c79230b880ea3d16100c75c42200798c687d00ef7deae01e4a5084c0dd407560185c7f1b40c46238ee05d633608c2a59e09d406badbc21045642c8781e68f39a80c39a837209021e54e
private def patch10 := 0x442c9a7f02f9e100f4069602777025f91c00822ab7a57c06563081203fe3d76a022f8525901b32ce99c0ebd9f19e246af74f5
private def patch14 := 0x74ce9080a2da6bac01974b1e601045984e18abb1a05b42c623ab72185ce8e36054e5405e82bc90765c2ec220b28066afe2900b438f4b000254e803c28a25eab20ad4241ce02172ade58214b3fa6c1644212140b2a260c608c39c60302403c8400002a6332c1acc8e0c20cb373a310671979a680ee4996d60a26bcd25048b7648e813e02ff0035011135c19ec89e4c05175f86802bf9534541540d5b820b1a3ec9c0bbc7db140241261aec4c2435f481678f3ea703248750e8524c9c6900d06410920b1c0bc6a038e7dd230469454a2415fcab99a069d16d8a0c5d778bc81fdc2804032e1354e6025ab9b8704845e32d82b5947568077e54320064320cab04f16585101414a53e8002553f36270b1781803ca8781d81e240e6d0073114f520577142170025661b5024fb7d4d8134d9aa801944e444c055247e0f019dc771d02df62c1ae06fe95746057502a94018d185e1c0e25ec4a0093c6beba039f8867a81b8bec90815e4239be0a44ae002011196caa0a8c2a14e812f17d3b609eeaed9402f38fe7a005b9f3ed410ecef5f012b53048415291e10384ad8f5f0c01609878a0746f72200a6c377ce01e2c046581570e409e37c4aceea142206f90023db993b815a88c9942a0ab5cb500f56c3a00251b702f0020639c46019f2cd35050552ab702148cac58015939f2e0ad42dcd604265236302b78840b82f3a0e9640449290a30520520418aaa10955803125e83208b609ef40d4e0c0c302a91984080775c861a0599169ac03b884e49867b86293800ed6fee80aaa680bb00339763a856dc71464077a4a2ca1956d30fd03dc7fc9a0242b8707008a21ac900a4a7c18101f264f9f019f97bd94103df383401632ad0303a94a38b02a89752e005a6204a4052f1ed05055b05e6e86aa89041849d2441380804f90e00d4e0d89a0159c782b81119d02564aa626503009095a5001d530dafc02e552ef019c4b58f30d3f12ab580d7b09d20051a501d6197cc350201ed68f9105492f8cb01544329b002f32807c036985e718a29245a700b1e2da8a133b274191c5160b12821cbac34011a834d9206bf0d4800cea55484868493977c54fcc30bc17caf7912146e6ec320068c9d2a00a4631a5e1a782c927004f6599c016e45b2001085db8a40668957290a6e8e60201ed018c640f9dc13e404272083200b19169980d8c636c802c635b860818f0485191292c0186602f11a8116cf952a17eae05d70ce52850308b64883d02f241763a0a2e4198d04e8458c58047b5bc501460ee1e2064b0d8b909989121180274785f80e7d33dda055c99f410305163b00cd5c8604053b44bbfa0a3c2417304c025f1e826bab315434a0b894e084ee6c7a033c85416814a3fa8a413349dc38016d13deb0d272627481864352f013cd2b14e146b1b09703c74a96a00c4957e2c0dea0314009fa80d1c045d2a94e028f18327405de2fb1a0297159b704773073a82799b0608078e359ea00df200dd03847e8750023992e2402720dc80059f10498019c8f036827f2141d0123123c2022a71817c15053149f022e2f1710078dedcea19e27754d0a817eb0c827a1c452c32f8dabe4095ab28c6050f31e5a067e9fd1a405111d6ca044869b6a045d4c11902801d22900d09fba9c147d00a13012a8e4620091c476f412e94e1d603ad1198c044a69862020539105428ea2a17e07aaa5a9403a950d5b807f46f3341414d289c01ca5b77e029f6f74a01d5b9e6600cfd8f5300470f5e4b01828d03082452ec2b446ec866ee1447130fd0a0e8ae02028495804001ae38078119904225041144743827a11e53812c54e07007fe07ecd04af0810a0081bd99b825cda45ce030b1492f0398519578211b630942bce0c8ba00951a0530c472d33d0073bdb99410998435c00f41bb7c13cc7480d818405ccd4310d9a86609f60fcfd2a13880740255a564bc02823000202c71588f014e8a85882362f11140d55d336602030fd6c0141477a385f31afab853849d26c10b10c5a2031e22d8f821633c0f813bc601ea19e04b827040f6ac35819f2d0a8c0e9cf05880840cccf4045f0472a8181b8787405861ea5023511108e048f3b6e281ccb805ec121c17c3414d6bcad419a4878718153bd671c4356260f409aa66ca20ce02b4210a651305400dad51d2800b22376803a30036f06321fb7d013a4270b0068af38a804cd218a1021d9b39140c8def8e818fe2561300da18bb18589b9c74c30518da62091e2cdf50cc73307881ff2a78341344c58f600450b16b03c22c35b859fbce13c50cc45cd6073adf53e01e2015a901613fc2640e4c1fdba13550d00b0b126cd0d062225b7544b34c162e054e2672e04d12564d826a9160d4066e139fa03990297a08480ebae8222a3d7782494c0e96161e37b09028b806328648a4917c407c7deae090a970ba03907201e009ec3307050c17c8a0186e921e314195d8a684d3c243600d55b3b8409685f50d02378262a81ad30c8d004411e64e10670bce601a584c3581a7bb01080e05c90c4083098df309496eb4085c311eb2c0fe59781e097263c37024481056817c2ef9fc130c341ec03acc8eaf12cb6bd18024795066c0acdf31b214faff01101cd806ae023324a5500d58eb588047f024480151800c9023b1b769c2a91e9ab418d69f84d04a8220a6825f8273b405718658c20cf0ac7703a90035b015d37883413182908006a6506d8024b8040d823aa592581314100a6036ed5a8302ac7b483818e3b829410e15d9d802e4e72410a4178cdf0019c2238802899bd5c0882aec5f00e384a300137932c7413040b8d8001211f4b044e0090b863127426406fe0986a052afa05e030242b6686042fd2c40c2dbab800428ff4e503ef6266a02351a868c27f60293a048afdc9c01f2331910027c2117811c4df3000468aaacf04b22323381fe8d69940fa52c420296642c0c0c2a4f8bf04894113f0126cd014204faf987b02d45f535022ba4f46811e11381e23b901841001682c65024e8824d40a80e05e8005306440006d6cd398130bdb3fc32988082427eabb0e9045346e8e817bba6390129c100c2091c20942042606f1105f7af13240898ba61e07827f2480bc5602a1822825f11001fe0499c231f00410037b6c00480f02b2b140834b062605eed4dd503d73052981173e61b403e4b3e4e19045dcfa04414e621853f169be81260509a003dcfacc903065ad268022820ccc319cb0ae20017008cb
private def patch18 := 0x12a26be50a2d8cf2c81fbbdb8581032119e6087af3db801ce9a04f02b7a012d016188d0101709174e70b9c2e3b385ed41e57c1345ac1a60a9e2c5d500ee938f181f0a8dc0415ac51a2c0a689c87503c07d2f205a517edbc0879ac65a008b269ba02fe319c0869694f7640eddbecf60a08821f004eb5f84f01ad176d842e961497c05caa274f1bab76f1605614506f02e71d8c7e240f27c2800912bdd982941f15700eaa0d97e097c7864d01828e6e486a59622280c9616af4294e22e880130912aa82418dda8c02b9f056c056ca6b38028d393b6009cc8053811799cb2202610e2250232369bc80c71a1e241214b9cf00872e043203037fae381fb39d5280e0532dda05cb0a54b004282f25069581623402de3e9d6054b0dd58035e199988162a80c7814440725a19309adc50c3d674ab020728e99c11ed772360746e719c00078dc4d80ba85bdf81171493e605670615a04f910a9d04de44157c0c8d9e4fc03c696739033865d3b01ebb95270093610ac405c6fb973037b03b81820b3551d4015a22a9a18a283a26044e4b8fd8e6988c5ec13d41290208008766f047d56a608148b719bc0fd956c54096a7f53404e009496818f3e03980012270a001ce14b6600575d3808023c176c011b15797e272cb7a4404b73dc1f8a371ca78811813c2e207d0be1c30bb9585190012c3e1cc2ed9bb874199a4d86c04621c90e06591de004072df13bc0610cfa3e04295c28f8d973308a80cc9cbaca07fcc748703ac66cba0221abc0f800f9f4ba20860b384c041f5c628011bbfd0ac0a2ddeb0e12b265b2f046d2d4d78065114cfc4395d8c3a124a61f31029a770bb01aeb861e007e42765a09660e84203bf4791f020aa8d5e80c19b8b4418d062d8103ef5ee580136bd927c72345da6a247a23316
private def patch22 := 0x5991ba7001c247a16c15d1089ea05f269fa40801978eb82a328953816680b9bc090af5c740a2b85d5681d031bc2c13d5a8146051698b9a04b5712a4028f30e06015f8f78860af07f0bb01fb99e6782b305f7549668170b02304e8f3813dc5618c01044d000c42d6718c6276f10d6404d66ee0c86c886e3fc0f9e1827a02ad3744623255aba8821e2e8af471f1e798c0a6269e1912ea900d0064a860bd8000c2bfbe08ee21f0b0cf767a3a8289b0f05c0e7e2f8f61a08c1d33058201aa1067406ba8016442d8620a526921c0286968088176c9c048128d4250c04e8e6b12052950cc081b7a47d6c0c82460260ae635d6f0bcb3fba28110433a3c02b25d33406071dd7f080b205eb04ac168f3014dd57896092a3eee504a671e728007cd71ac10bda7cd618601bf2e014e3a5e00858ccb4702f2dfabe210a735461057b1049080a2ccf16854457910409f08f62002358314f0114869ef8126dcb8ee0882fac0102858b70a80fd8ffefc09adeed9c02990ea9401c2117e301c945125400f21655c0199324dc0c6079c3c815c490470048a30cb2028f31c8b020782f5182b81024540b1018f4803d32ad49057e01e3982b6817514247831f980750f8224038788e8d827231548c14257414017090bd930adf8fc9b82b41972d43149dea7c2af029c8e026a93291002bcc722c0fe1b64ca178afd5cb000342fd780e12ffd980c8615c025a8640dc0009b2f3e0029329429454687a4400a308f1ab0d3949a6f8207bf831828aa5481c208839bc508c450dc9829727423008b9da5d8040329ce9020e95442068d1388300e821d81605791f52d12a78e0c5805c4bf044458a5c81612fd2c8b302be90c1584291edeb01488863e817f60a32d0520336e98126b48c9813ad7d8581978bcda905690280b0140300cec2dee1f8fc295cd18e5040c7da1886a519a3a42ed98dd6c0a9e61cb304df5c88b02ae8e31d0257243b52200310a5a008e0c5dc0086c727b414b0f0a7e05dd1a45600d59565285df122cd414811d9c60a845211f027f8fe3581a292fd745550560300a845d4d301435c1ae0eaa80704031f584bb41a52830b9038784e2181e1b7791c019a1e4a003226cb9900f72d3d302a414c0b40236085160a82594b6051e4603282602f741c152089108022f23d43014f8791d002bc07a4c14290f29e198ebe4470a277157109febd706c02ba41b0401b71c1c505223f05d04b8c8f3d80ff5d9ab41a6a4790a012c8cee40108b26c740a8e0bc0e0575174b502d28b234826018f8dc15082a87e02d920537043373649029e0c62a814e08d10c05410ddac04da55c628c9ac0b9c02c460c33a1a744103304436c4b685d6bf91d414dc4f9b61802e75670393800678147c611d811d47fd340093191bc04f44cc3900ce1cae08147cd39560a62000d90cd354c540097c870ec0ccdcbcae0a3e2fd3b04c402919829885716428d06d6fc05191602704396de850522c59474111db789625070b9a004fb2debf82950350142e105564c094cb9c65150e2d08b016436ba9427c236058133e3db8604ef40095807c46659812c159a380696d7e6f05250a03780329f1de03311520ec143917cb9050f26487821fb573c80d81b5c9803f1188ab033e8202482000cfb6c0fc18dc380842df020048360e3b827a81365452e46942e11f80ef89039a79498093d0a0d9844fa380ae1a06594f903e96c0da021636133004ca36128088c7aa6e0b1d60b5b8043c5f50c036e378ae1834dd812049c45ae6890b19ed800e4ddfa8e063703c870a2e53992825ca832a421322ea6c48b6ac9d004e043815010b154d90325524b74198a9a43a12b876d1b065829125c13c4e08d00339164c704fe00c9181d5b975dc32c138a16032b1410304950bf1681833e463002223184a023b17c5504e602cb781c72e29e02cd5eaad605b70549800da8bc1e021cb361ec08a592dac041f104b004ef2fe29947d4563640bec8365e12b30f16c01e65578d019307fc9411e16f842226d059e503d84075200933fd85821a15865027c657aba0ce92f61b016c40e18804196a62a09e0340d503717963200aec097b82dd526d84091aa9c7a03fe54f15808f3d2940098a0d26018e8ac92203c76090a0192bed058334cd69da07feb7df304ce0cec1022894694447661f04401ce81f4b00ac85cc2025ba063ec08e0e1e721644f940c0c2f5fe9f025e21014012c808b7a0826cccec020782eb184023f98180d0d47d640934954d9096b8668f05144290f4126932822037ea3f130cde1966602301db7fc0bd9e3b0204b0fdd840184872428135bf65d4067c7dea414e7038a903c86e42a045d43e1780d05d9252078ada4c8133e7882f0530150cc0048d17e5e0804c3154002385a94018c3c14a004be0faa6099621d0704d60be3c8049b67a7c012e1d03c011689f32013f866091247a47240133c031a60242fb1e801ec4f58286202df1e00cd9e089c057cfb4ae008063968844eb5ca8c0a44196540896b304011cd83870800d4351a4133841944044104c9f093e699538073c320c80c55c9354096611d5701fa7b2e5853db5d95400cdd7c8e04e2fd8f30cb82627a063790e7a804e0e966a0718dd10904214230702628c30940e79a1aee08a0aa43008dd84a598128c0001006a1efb8a0388cda9a005e848588237a354780d7c245b009820880f00a37d0e70e5e8d9024123d03856097a0588f0af13fd6c86479c84280e9dae15408bc9ec6f04ad1008a81e03480600d5cfbd560754cd950028b7ce0b824e07854c09e45de32114e4b73d0bc66389d821d92f83c2635e63aa0882901810878571748044a61c2024b1485e6190a1898e03db3af2786481c70383230d39da1708cdd7b02de780318184b3083c1260102680630de57801db7d8980115bef13c05ddff9e616f4d9865045944092823496163851ad1103600987631f024d42d75814cbcf090019944ddc093e018c3049b21e2f8148bcb0c4506149a3813d8d5e45
private def patch26 := 0x5a105a1105294cc17c0b66588d22415082c7055b5141906691a2ad415985d3c404d6c7b67054d55c178081ce703855ecca2ae0a8caf851051e3e31b80bacbe6c46c259168202a2a73ac02d371d8a02b48907602ef1d4d280a583fe5102ff9483901be3c0a9431e9d634218a6ffc7a0021962f8829a2e213416687682c009d2ddde0d991e63580cacdd1dc28766715c09c6bf5e10a8a1fde081fcc314240ac23ac0207c2f962301079c6340597b2bcb4566c0c8ca0532cab550d2122f2d82c41aa0c4111e0099636352683314b96b4d68618b7099412ad8f43e0586703a80251914fc82cc0c517c0742295100a66a1d8802ea9407694e20b8f5814356336024749bf9f04d8533228164c0aa8425166729c07e6a631301819b61301f3a15cf40a4dfa59400a33612102339749e802ac3fad8152d25ad00a968bd880c3780e6a80da3b7c8c04dd457560944812c1044f7f04e069caa346c0a7a3f3c409d29d63b03259221d001d34adb04342553d209fe64e6e09e9423db02453c401c149d740482b0c2752a03db5318d82c785c35052f9c50b206c68876b0576222b50042cde0144d5e3d17608befa041048e4d1568ac69061e80eccea6b4005aeb733057c30e7a02803242fc029a662a20a523fa3d045733b8502c6849310162c8a81a22373156302777f3610055beac083569270f609fcca462058c1b6408675b461d01608722280b1005cf005872683500b1c33ab80cde223e00798b5f040c16832230148c21a24163416918035af4b0605852823e8596c7b488267a19550029a537cf14b667ade82862bc65c51a1ea19a0637228b200d724bea04054cf4901634250da16448a37801b545fd8016bc9e23c0c8df2d280ac2495a303db64369824ab7d62c2d15b35e60a86661db058b082478087baeca454bd608920acc085a5056d1dabd82af233138245e5cb1c06b012b8a0cec672588a1b3f93480b5628c2815052b0cf04d56bc3281a0c4c7180ea584df419a6d7c85054f350d48268b61224103dc848c071c85b56005a91f0d028a2f324c15e00b29406c11c40c0aac7936c81ca45b0fc072a6392203f0907a4032190a338037cc158c042a5834e0b0e028671187970ae8008ba0cc00616658a0034f10a8605732828b82ad1e34d4135147c580822fe555050c5f4380208c093b40a6248ac20ac47e89c04a86c2ba82b79ac2782a8a4f1be11bf291cb0ab191ea381749e1e2867b5b7e6e018d036d201080f7e806b020213c1315b3080094ec61f304cb3034b81ca01bdbc215a68094067c2b78903e8822a682243dd37c0d323808e086827b220cbb6dc4805acc6b0dc01ed757040930d958c02d4906a38282300070147544ad407690c92f01696bda480decaf558474a4a38801090a6b004b54b53581f3c212fc05de50b5e07eaeee10010b8036b828a2db1bc2a5c3275806e31749c052056273853ac905b4122d1ed4804a12b46501133f5da8050b77d00012a43c22059323ce00c7f74e6a86b996012831519f476068a97b54038d8a22e82193c662c00025cab80664b0f3b00ac257e485723d7aa0128d804100ac45893805692928a06be0a108414192cbb2093862ebd1d3c0eaf7083acc92709578f38be0ace614e5013b9826f82bc8352dc11c9aa3de1ab401592052a2810086ae1d83281271c583a088af747200b89903982b913b1cc15bc0ca380ae64d8300ae98651001e04340a815dc2d95c0ac8694a80287515b98075351d381584c41f607730a91504836c2d582b991503409b2510d814c11f5b010a3511cb829e20c55415dc170b20a86385c301e3631ab86a32124000fd07be6e0594cdb1f01538db14826333c40c30c54059612a12d90c02fc519aa84be0dbf003121b340e13c2a5383089998639010d2e4d8c004e473ca0ae40cc9f0b5789a9b01babdd8fc1299b696627c62533f05670028d82a99ee0442ed9b6d1c122f299790d5110cc60076c79844152c90b180369279700b0c882e680d342da0c1249c3864011f3040c033b8c65400cdcb61c009e22a40607291005f046923f730073c9d684066c1af7a01ce99b98028691888821cb309381295b701e055659794041b7a0b306458d3b3403665f06a3061271a7052a386d880c4cb51ec1181da8ca079c6a73302024e9c182b302d3fc07fa5415404e923d070401762f2025b34e2fc0ed20ca802a9a784b305651087c04f4cab1c84c1998e0e3039229dd042e7ba1280b6cb32c00c82321be122528d6c044f7820601f93fb40c274cb1f5a244cdc31604267be4b0eb486c24c0fe1ea32e02272a53c02ce6199386b40bf008349d299fa03ad2a85a05384700a8163c8102c4fb8c46440922de8570d0e5069c01b2bcb9402ac617c3e073c5474b046b7420d806ecb714000da5c0f40a449e41605651304d01ca41360c0df6200600aae550da010c66fa482b30781040aea1bc0a16a712cdd0566070248157825e54137d83890034d2358f056604212812838dbd40c34b5eec003423fbd0149095dc8206b4d93007a564eca07686933603db2919682aa8494c4446a559e601e12cc1804c527b3b8284a3a65c15881d0f8067878758030b7b73404a28e4ed4527137c9804a9230eb00f2557bd8200118c6c1570479aa153308e33004c8af1c8109956e8014950ea66005a8379f0061453cd0aa59664081540c10ec0312307b115521ee84852e48e1ec0f5c4566627ccefdc8016393c958295a3e0f0d56c4117a07e8a1ed702e33b7b70070c9a58849b585666009e743a600f08812c01ac188d5c0e98056900647168610ba181ea5816335abc806ca518d603e12743503fe7ba9084084a645401546ff6c0728e8e4b04b95eabf82a91561442d1d885de037d28453031280d0b80d949e34014a099b6006e70796704c927f33025e31d3c0052d5dedc034b1f1ac01818e8e80234b901781420eb390001642bb30ccc5b2b501d299ecd025b6501c617d4fd83e045273e6181cb8aed2402365419e04e11e91903007c12c029c0c66000dbe10a9e16d30c4f601539426980fcb3fc9806ca2dbfe0aaa2e499014f2b7d401a4c3e3d4053e528a808ace784901d19325280a3006ec021820bd1a14f4eeeb401cb7c35982658e5994228a5506002711bde004e95a24481804583b012ad93a1c006af76cc03d039b8a812e0dfe5414d8e09e20793008be01da92e4d0262b1211811ed9735200ba037b3121205bd001988c4da00c7853edc0964c6d070cd4592a781e7a95b740c59e34cc03f033fa009346d58d8285a1e5bc131554b6215c315d2b0d462e80d85ea3aa7ac24c56bebe03cabe74404b149b11048b48364807a62abde15ef1741603558760b0249829a88151460220134701e8505323a85b817421ad5c27ca3f2a4045b22444031a7813282091aebb80c3cb76c80a4a864190d412287f84bf47a65422a91c7140340f92ab054f03c0601be250c5c0b2e328f404431f51c01fd7c94d0268094944138ccf418019808bab01a983132047e49e0900f0dcc41608a8e0cef0d11228e182a015702014e88ca1c08d8dacd904056b10a841749f0e002ae4c1d6068af9a00091f93606826482095806c64717e09986822d032d41b9f8901c1494c0b962c832077efdcc800692c3d0842c943e8c14a8df1b00a8c3400e0371848150124848e3c151078062011e477a4034286c4084c4c299180e183368016d308cb2025373d618205320914048e4c04609aa6b214036f7c2eb810f2d8cfc3005c7b66045d1f85f025280d25869613b4d804c5c25f412b524c5401186d38682711ee7600c2a2219601ef2213a03ea742d70247aa17fc0996371ae1724fb17c04396d6c301f1a9aae4664e3daa209649020701ea8ace10226b4d65c33792eb0809ea089fe052204ec1025e2d94a00fd9e712e0690e366c03937fa9080ca84ee70002e3d30a0936c60ff04467124880563d2ae851c5ae8a808aec55da004d3dbc602848db7000b7e1b2e011d91ed70039241f87800ec8452800e11370422f274b880b234f78e801a3bfb2c0bc6229b608628cea0044371417819a337aec00c644a34026723c0e09f8377bf82592e346c135d5a91a054b15cf005312b028842a248de42d1615804055ace2ea135820ba200d32add4c26c0cbf12153051f7204ce3830100e5948e340445ef5480a3e7208d194b6019c821e887b402e62010c211672407f107d005d0012e894e0800724812e0a6647c88052e2307100efc7c2d80d960525a3730e621205261f8958136bb9a445139224f01468acb3e03c05535e0da8bfc6281121b4a421740e4212046264ac70114b1ec4414e010842196aaf950000891c3708a82a2d600041f4d2e3184a2364047626b478e970863d007519de18096e945d2152b1f4718a1eb7640814a067a200a223f17c044a6aea50073c8a1c810c02cda61742e9de305123ae6389b688dce40be12ae561331200070b2f7870e82889185a83005c7ad608f2c713e151b1aca5012cc65148110dbb910011b2246903b31358c817143f30814a09e8d807bed321c0513244ab00f646252c6d5960dc00a107f49f01fe7575701ac40846c0e61ed2b807ccbba6c05252943d0223881aec13953517208dec953a039d7aeab0a958f805000400373018bc6d68604466d06981b3acfb3828b9c2586060aeae500507094c9024d21a85814b05004a059499b2d02931e3b60a950a92400bd808eb217a25def701069042e02831f81e40f7ddaa3409d8189db00bc8ec9701af1dcc740fc9d996e03231e84f02c2155b200fe0e2e080cb5f6b7605a88cf37051234e5f89ef175bbc23344572817281632208ca8fa7004ce4772180bea1a84c02711ecc00d2a1281800aa47b26c0532233ac01ce9fb5c1b0a6a95000148bae4c028e3ca0422a90ca0103f3730a1846e480018341c98abc09a2a14c312018d40181f43b137405562d3160a3a4f88905072da9c811bc610dc02f88371c29ba9c050049753ad20200b91490305818dac04bb1213c032484210028898031812e55a97e0a423dc400c965f407826da6e08406ce0ec221872d51331cf642c2a86819db1740f54f8daa0910bd113033e8242f0973431248136d328f414f011f6c00f972b6582839c104c0e7057e282a042f17013f774a1d805ec782840b3dffb901352a8f3f02a061f74026521b624061a2daac07788dace017d6138c856841b5a40d01e0bce13951a42a00bb8ee47093ec4a24833dcff82a09c2361ca0d1c1244b006d4761f00ab54f62a051aaff1004e345471023fae752013bd0c0160a221d51204de458818162c2f3d834607212c04b40036d02674919e80e44217d00151d157a102261f7f04742673602649d56c89019c696c0058ff25710f58e81480422cdce010208559a00723d787045d5c8d4025a93d8303140add1210391cca6020867b7384a544c64411a54ebc4079eed4ad03547fe16028c0940cc1460150e80888d050003906552d89f13a622413c0fc8460910bd06304dc0d4e400b94643640d352dde008e2c20eb03a33397a04a4b83b1c33a50392408a8c2d6305081b0828040c6644010d51c4c204c8d22c803d205177007c46e0b81051b0278082ec61d304e9162cc81a43ff0c00af0a86960493124a503874c36782542815140456329c40032cf2fc038979494895d42c3080c402f67815890a0c90b447310602492b8498066dd4532046cf464900a58d06384e53aea2c0a7d4562614f88d73303e173c42013fc3d0441119a081a092a03a3c04b352a26804f45852c0559ef4c20648f719a087869777828096516c0ded0c5ce149d0e51e00568ca6f81d63c0264113464d12072eeb16c01ff51797014a4351e02d4df981a138d1609401aa8989c015118ad1802c5d2d4e19a88e04304e23e0688130214cf425d10ceae05bb070bc04304f11b8450218d780cd1f7a460658ff0d701ac6c566020a30876001a62430e09ce4796b04a35582f044dc3f69414188480229b486c3f0181888b40223b2145c0b55f5372060b00d10044f574e680cc45b08063f44fef6176e8beba14534e104017d0b7ce80c19f1b2c02910460503113f589817532ea8013b8442b201951888004dd2e2ae826ba1806c0b4c4c68609d27205b015c88eaa02828b305811815ab4a01ef079eb04f216c9a80a8457360133021b82099222dc601b08a82506231169f40792053cc1720ebd4104f724e6401ca3c02cc0ed5d786c02faea68903182d79004c0a86cc80e51a9c060942a603901b831daf021e3273b409f612a040367005ff0c801271e820f964a48092d3ce3829ce664b502e30119d054142c16c0371d0532154cc92b500d001bba81d03ae3900d8de2a6a000064f6801b1103b50201b1071830b186ae603f0a2b2104c2336c101b93916d811fd452d605e4e6a1c0aa57e0d4857f201c3020f22a9b614450f05104a44b68e004cb52b5805522987e19c605953011b65d7480ccbfb8182ab206a5608c064a3e02fe08d97006c307c0013a4ac97a02a7138b423a45ad3080eb208d0c03f21931a0818d68460a980b3a30237a057e811a17500207b2b7a29001c6217d826413961001322b0b8067aa32c404a3408c102222b86c00c65f988c01d1134db20687f10d02292ff26c322124310082c7a66d02f87f0668e780022ec0d75d6ade01d10f944022786256026b91d5042899b2534072e902ae0a5c83c8481003fe7382be1f99e40140ba3091b9a5673b00df41867c1280fa31209e21f06e001089c6205a4bd430c0bc5445be0992764da04e12e82801db0d5b5c12713d00c06cce857a13aa1d76e0510a97c2c1065653b205fcfb0ff04ec17642059a28faf801e6270c618f6a90e7113941ba2826b1094b42f15c30f8073a4c6da03c703d658154955cbc11294338208ecad49f0047860b800eabec7d0114c02caa13d8037570c1d46d1c82292ee2200dc4e85b007a61bac104771c30f827388e25432b4e82b404f30646d0aa46b1390180bef11800d2250ac0434fc9c80cc13a070821731d1140c41d4b7e025111069104b4eb96020226c8cc50ad8a1b6092a9c41502eb7ea2e888e431508712d798c218f2a0d2303a16cac608c4b4bae008597f5aa198a74446018987256882942d59811117c12003a3015ab14cb2869001f9b551b42158d9ea419486b58104df11e640070aa1c6400861131c080acf4bf0a6e0d59f809342e50c30b18c02a161af196200e88629e814fb589b0052e1e91401e6e8673002d75137815540423c30e0adca605166972503700b37780624420e81354771ce1536e8a1013c81c75d0015c334b8077217044030cafb0102ad8004b007943b30c50c1848c814eb0405d01f97bcf481d737e33c11f54096a073ee385404dd0640b020c3114040b7dd2baa0408ed628047652a25822cac817c222511e6e12a2d0ab8049c254d70096beb7d8129d0c096126cc82d00bd75eeea817a3e415832e4a327e48e6a30bb00b8393a281f3a2d964009019eb80822c1533017156380803d4323e812292f0dc030a36f500ad42298c02302aa30808a1dbc20074a96679033e6830b81e3b077381151482a207a64a6a201cf6994e00ab0f4d402531ad53e12f10acb201fc087a2826018123c12152d14e07f633e880b546530d81501fdc1005aa1023a19a609c0509e93239b0077c155d00fd087d0e2924209c2045e1630d801f4351744f9597248059eec5ac04a01c8c981f62aa7e012e4b49ca044af85ad025331d928509c161cc0f15a8210079e88667045e54c2c05d2b366840ecced5220256f02280b996f659060dac260010e843c8a17a4d28d002c67d01780b333eaa80e3c6fd90078ed64820cb036e04809d42b0f410698303a037d0056f027d75cf181101d8c7c32d08da3c07d2ce837021567748026586a1080bbd175b2198a42c0203c56b42381c11a2ae009e5fa9be092887029049b37a9086559c2000211dd9c7a01fb0a0b200e881ab981a1bae0640e8da62b805ecf44190003183a786471c45300d85c99cc07b8d006d00e6854350233a7a2d40f7d59bdc04b24bf26015081aaa0551a29bb80fb4bc4e201a0ee22f085e8581f018f3955e80e217f40802f707c8e04a11f2b281e997ca10096dff0b817b03fe8f090d84465025e0043b80261d249207124f6bc044d51a8b888342428006fe0c0260752d392f026977ade00f02cab5c11c8ff2cc029aa36ff03c95ead982451e64680ff03fce80594f054e00b1812b6801c9e1cc42b09ee8700556d8e2804565027502042da54c0b21bc3f2092a7c81603856dc7f8570bc73ac12f80090e011b00585146a124f38181b4585411114a21c478883e6000f94938a840c367a0c007a12040066e646d2049303cc38159b9e6ec20c9f6b7408f24e9ab04bc0300c0231a6f03827e20199611c10156004a72507c8456c200dc11cd05256086a49a20033364309823018d7040ba0d55d2085870e04043c04d12000db55a342061e3c0600f3074a203b969434824398f538084947dbe07b482e45048d31a9900d3be167c11245d4160036eb629046c364c501503dd1106bf004dec08a4559e4013a82e02815bbb35a004f5555d201b7035190c584ce66023a95b65811590e2d809343c93a02d97900381c236439807fde5b5c25f6a8a8e019c8164e85b6ab48fc10f94f91c019d0154112bc796660174248af008f9f719408d8319c404b20d623819e269a2012ac6297413405e328046b47a4080ea3c37304034c5664050464f02046a48610858d35b71808fdb8c580104f69cc048a284a800af3918dc22120c0d60582b168f18c20559f84092f6b1811093a21e14406e30e03a20a75101f989898c0fa58610c07544ce910cae0862c022117479c2c6dca228091c0256304a71426380214094581254c890a009c0ef3e0159792ea809ab31a5405d60582c07969422004001c3278232a3e19010b15613410030500f04235507c80debfe2c40deda6a7204d4e75c60b2b66cf106519130342b3942d4802b2b7ac4006982244862d2511e031608bb9812c6e920f03277303780f93c06c811253517a2786ca86d037d6b27209b43702083101428800550f287401577b8ca002c40838c1254b4036034440b280a1970109024e91a13c208d885560856869a90471172ca80afc051140c95b72ce075443e89241b0b71580683fd4740c30dfd88065ae348f08237cec2818db75574034e021a020f241731013b74305891f3e02582c24b65a000310285900ca5c560000bc0a13c0e0cb2d2802e6473260335654e88133bd608010c04ec0a082aa3d36049c16626818d09bb543040acc30056eecce809016ef2186401873540da9aa20207225be86
private def patch30 := 0x10e806e7e08f65130c045b7f839026081cb68105a10216072a7af6c054d21b07001f4e32a435414a86405052d50a042143b8f0504cbd564132c97d82385efd56c0adf8bd0682c39483c0082634ca018c8ba69803fa79910815f25fe2806f13575217570f97915901dc0e84784888dc15ecce9c004fa1d7be01469ae4181fa098d4c023e63ac806a71ec0404467de7182b88a85f81399a58e401291468f00659b2000da1c0894c0e462f88416491a97e054d4ce290429cd13740d8116ec0194abca2c058700a480032c1db200ab8e073a059cf3ac601be235e30624b887f413b99788a09b4b79d5033e8ee2080e282ff1c0652630740afe2c08304486612e81e7c2f34422fa51b881a40991880a6a9349e00bb38eca01218a8dac03f12717a0a1b9508384eecb432001288af8e067d1ac59010773b900259a579842d36328c2009e6dbbb05722223182b70ce3981239c31e804607739f0d70142648014c22aa43015ddbbc09be3427c0d702100980d64b60e811f43d5bc06625a77610c98654686809f8808552d0508019fab3515049a0bb61820716fc681335961c409e0bacfd01a6906e9817dc7722815b44d8ee1ad20d4d5002f7937c02662e16a400164c3600acc440a1049f66cc7813f4438640c9a319960a8088c4414e653ed8827ea7267c03ae5b16e02d92c4a903127e329096f44872005219fe860ace0ac29002a8f2fd025635411c0f8d285f80a5a6cd8c01534e7c4825224b960133831cf4029c04bb8054f0dea880a63f6ae8139d36390183ea36bb0d503123d02103c54c054a481b8a00cd2acf2024a399c6844d45a8bc08a64b84404ce9836d01d99249985ea9cdc680c81096a80a209c8f5017d9446d026925c7d4071d316fe04712483203426996600894aa1c007b9c85ee27fcba2980cef57e6b02403721e40cdd03e94003328d0205462e05d01ad143d5852bd3343c0213002a204ec5941c819b449258149448372099681e210d26278cd008745686c0c2df0c9007390685b05442926581f5bb669c04820ccf0260312d0d05253ec6a01cb3a689c41765012811db1cdbe03178982506a113d2182b862e8420a8052c8400d293c0f80d4c921bc3365688fe013f25cf10cfd4fc36001cc904b4150c798d2049e9cf5903c27f003815d028dec148cb02b4203726c3c0515330b80209ba351007143173407c81131211ba31fc7026a2ca24c10f17c4520355036620028477bf8283a431e40b9d3166e19bca88db01648a4f4050bc7c14c53686c446135f1b577049535f3180b8bdea800ac0976e004591657d052512ea7829702b468141d17862140842f8900d38f2af0046a93d8c0d8e0b94204eb12d6c037a6b3388a38815a8012f55b26a053e5c768013b90e2081a6bc0830325cb8cba134ca675200e7107cc828b1d3088018d97e42092ac5c1304fc2b2cc82789f757027b9bf5aa1a4e2c4dd02018e008805ba5bda41111b79302912c48e9048463a66828e00c4d80f81de1ce0736fa0e004a70ff28816dbc39102b5a1f14415e64e75104741af440270a701281365410ea044f09de403c06c5098198c08538280a350060a0433187046b2af408229b3f4841338963f016170a06b01a87a741840514ae241075b5a86085ada50615220503f82591c57f410e0d5d3809a2579e00234415ab8674a2b33828be2b1dc09a4529e005130ae9084a34750280702358b21952b443309eb8b2908552c1a66813d902072039050b7900288d6978112bc79bc2a5a0f3260501001f102ab7174204e6c3a6a80a05f4430089ecd10603877ae888a03b6e5280aba03b6a01811c809049558e89810f20bd442cd20410c29f81b15e02626ed5300c4c603ac4884f36ac01b91b49f04293214e84ad060e000b3605afe04290c59301558c86b0203b6c4e813052924e0860d78180a3589851807bbf79280944866c4076e00ef9040803b6401d59b0b9c4fc5c989a078ae5d4c03bd5e72b8142bf777c1434480c21920b389700ab874db024c0698c013d8c314424911049a00258ce1902601b069c2efdd693e09b25e170041d616dd863daec0540e1de5992185cc398f04d70bcd4005545a40826302bee60728162ff032d6f717902eb25bf0131443b9e00cb1884d14305aaec01ea867b6c0dc9af43607da3eec7042c34740065d8d177410888f538065e4772009cc3c7a9027f0e61f4254e262480513094ee0256215aa02482b617013c4b68701680fb054044a23d388192bf70c8132cbdaf2026b15c5b000b8b82104cdc1474011511b42009e4338d504dd37649808545514c0dc5e587807eaa963804615d859026e9a323c02151ce8c008b01dff048f54002820db0762811fd50a1006f0f084d12ea7f474845a91ada0074e1f84849802b5a404545f40d02232577ec04b22513204cafed9204091a94e051fc194c41200b6c0007cad6d120101856be01cb1a5b3846cdec4400185015e9133b7ac33007f44714410f58581819309051b00aa7b118823f8f381011b03b45019c603044021384e2084841d9d1c02f9ad56815f2f612301f38523f020d9519b80b25bc46001cec5adc0b2f6c302813ebff448101cdfcc804f665f2403f30974c811438596010684fcec3336dea7f02bb7ee2085fa33f1e80029e944801e409b580c1c0d33801942cba1c062a16012066ac9638030e77e96811437298c0da1614c8235d01d72094e8526405623838240ab9e7aea078466697019b407948079c2f204457a0ca600550dda26040a630408030c2642cd2c8d6830099629c01010284878026111c09027da0915e29882aca202ce7ac7902352424f809fd1fde2010ee2e6903c46aa0480913e972c0ba5a2c5c044a9deef0c5d5180582600a0054071e09908109307105003e7ecd6002a41f3a009a90cdf4034226b3e0371658e90200a84758283dd440608d69805d00f479afc82588b03a84949fb01008be9bc910baa6b223023315471c22ea0f10c18fc7a12001fd6cb2c0506a75ba805a5f036407088ce7800281a5a1024a9bf04c319861b98144cfc4b002ee62d1d8232a470dc004cd9e541170fe56203cb5d6c200dfbdb62412840d1fc04feb4e9903dc62c0404963da6b80cedb12e6120f0344b03416f67e004440047c51b0f89f809027148e0c493a2cd807dc0b01028b1f488c00f0e522e02f447556808fadbb103111398d20208bcab808218181e0d89b9921471585d39408b88cc70024661f3902139937a80d2429d840008cd68902c676e2580d93429980f696ea7e0059010ad
private def patch34 := 0x9643c2e70a1b9a631824130b9b40bee4ca34049e987a1003d8dd3c82ae1f361c35b50321a0b22354e908a88bf4681fe4321cc0545e763208d8f807305880469400bac59a0844aa13592077714c4604b168ae501474b02781471708a003aaa3b95058125206024b8cfb8011158f4ee124525de60a18601b20154c6d73405ea6309e029f310ba041e7d88481ec34fa60253e35c66074d0e8c80c4678c8e8a9f2491c81578bc9f40a6e95487052a460ac8034cbd0941065f60dc0834df60e02cd8ea8281ffbf90b404a5ace6e1ac8098b0050f0090d02981be5d811943edc20852f34bd00cb7737a00313e7b3413793d38001c72753c00b5519be00491fbe640d4534e4e2a823c936049367c92822339839c433dfd54205750edaf04cf44ef301c63f25f002622d3e80251189d00010932048214b1985c2bb4906c203d27a37500ce0bbcd817419ad440199bfddc05671387b03d16532600e84741fc0e3518de6039ab872c0424620fd80b83b4abc0cd20b9a2062b0a0190004555a702412fb4b44c01ef3dc049f0a5b5036d0f39101d8264af403b6388460720f64c405001dc9705d5ac6a2c3021bf09002fc8735702528822700ca4167b8011e143b803af120ff0c7e2951c814b4292ac2a32168d41830d192904a11110880863b0a2413d4a407a29549ec6d089f5ed8681aa3e10a033e8198fc039afc60c0bfa69aa40548c134a803ca298420822a362504e22c05c8507228cb0110d25c000666f54eb0862856c30c79107d800dd5734b0081ea0e06006c8802e02282da16c10b18112a09b02a40f04c02ea6f89f9abc79828da09914097a37937009a45d970585bd30ec0da0615c001bce4e6603197885002501ce3782a052ddd2092e74d0004c50bc1608b1be57040a45f40fa051c3ef1601cb79ce6005ea25c7411154f91c10c107830040e5dc1386569111f84689debdc066ce450203fc5f65601ed1279cc05b86066c4818b40f800b61b59d0111bc564807590edfa09344fc27027c764b781be35629012700994609086582c
private def patch38 := 0xa5ebd44e08b48676781a646d654162cd115404932dd6501699b287021226dc2c0ee410ef00b2e180e305383bf028122018f3406d26c13221d928212059917204063b92dc28232e4ec320acc8fcb904104f986804b230f0815b469b62066edaf02058f290070978aafdb0126545d3411c5374cc003d81f7501c3020e140f7a162c007b2a1b250d485400000d9169f3415d8c3a7416d31dc86036e347bd81e4c4a27830f5fe9ae0a9c93d370018599cd0205986cf01638830a606611ad8c045414b8f86a2a9908410bdfb2880b1e2249613366af8381cea78cf8113dde35406644979304e169a6b02c7864050124d5e4f0069f0c606057a358398d88c84484b2b5c69a803bd10a88155a20ee005553cfb60346d77008054cb136c019099e298ec48dd18c2d361ebc60af65c4c004c56d66c813ca13e740d44b17040994da0a502018c722823f912bccb4ed4c10a02229efa500c07cf7e00decc04280e5a2b15e10a42abd505443bad388f1cb74d004564344208aaf7c64005896ec682c283004c61fdd6e4a03765c7c004ed1ed3f8192057e403594462f215a125441044164138869386a8881284d5d6a03452f0db057724213001e95df181025f2b0c10233286a0d081bd268074cc72500a864a1e825550ba470056281e28206c012a022ce22cfa0aec2985905741aa2186b78113cc5385899fe0521132130518504a605a236cb480b42419d8074ab6ef902236f98c05d515cd400bb23c20e01bb1fe0404901cf65850d4a143055c83500e07a0adeef005f4dbcc023eb8b44404ea58a3611df2f439055e29077027c96c8e0073e1a4d80a229059e08b6952ad00374bb09c155c63a780872ec55e0c5b722af821a3d404c466a3d3be13d929c690d6613c468140a02e0c0ae2203e80553101fd05612340b0040c4399415010110a056a7837d008b7af7105a145606806865397a16e8e06901341818f7827819388c02b659012168b134b205153c4d582a896528001d6578221a94530fe044658f38823eb56570045014f68041b25c2902e28bc928570c317640c2a252a00988bd1470d2624ad800794a537c240ca975809e45fa15012394c5604c9a2ce2c35503c1800a9a410cc010894a48008b49b4545280b3d0c002d0fa4e055104e5a0218a32af43528449d80a983c47c13747fad300c3936e840be82f6e600c90fa44054e0b4070030378c4004824e0b412d481f8a04f55362480b90dce8c696e34a98028aedad7153a2e423053426bd5808fde5d380a725a428003391c94016b4562ec076237ada07549d6e9003f82539021939b2980dadf9b38049907e180166908878581b8ba3813c9142c409f69884a03927f28e8a35b572d010997b46e078a26718052c02a90815d4550d403719f63816c10154500e87e14581e62d7a60253e18c3e064308131022a7cd34014b1d7d74272a3d89409ec1e9d409e68590285fc2a5a3014a09105e08d2d189d03c0784a6855f42c5ac08804d6fc22df18d650023625938008c8204c10c5813ee19b093134026173d4c000e358bfc43c62db2e288427ab304f74303000b747613427edacdc40549108ce05112e65d018dc1e2800a15dfcc206fa3b72002397b12c02592a542c2d4cac64e03dcfae4f0c430d154806f3f19986c720c93009f87841305111ac7b817dc250b812191b40609e01ad9f04376c04601cf1aebe00d441be5a016312da5051408c50065d28f2a01418b7882089237e9401ec8b2060053afbc7001507bf0019d42518a01738c448863a0eb97c2c2ddac0a168cca28001508b875003115dddc1178184f20860b01ff0cfe1388a8258a8d05828a9835e20002af33002d0804b8817c38e900079a1bad40205178cd0972894a08263a3f2f00794386d8016d18c6d01611afba025028e3e85281073661298c0708012a8b8488e07b4d4d4110d71b3810c28735700918c03502310e598801cd1b6a211a7170ad03867960c8092c5926033f856106097e389ca028f6cd45824e93d8002851fe3d003571349e080a407ac01dcba5100055e22a5c12ef12cce13701b981010843243c01e613b7408585ea7902de6dd2c04373bc9d02a5a0d98c0750e88c304b54883f060cb490f40d295ed4a0710ee87609d02b7ac04de4106fc0e18e5db2031a0b76602ac4398b01c73148dc115032cbe19d2438ab001a403a780b74087782062288121830b6dc603105af5585434094e08188e16ae0692f190d04e90765e8052334b6c12e50b86a065a62f0102983819286418a184805358ddc2078c336c609886ff48026e85a41810999301a028aa971604465f62481bf3ad27800421f9e6072cdc57e19628764f81d9b127dc2475f0c3407b8246b3024b804b282061899dc4fe1a702229c421c2803b270c4300f5c1259c13608795a05d0f495d0920802e7865910660c1344ad88a050b02c3908037bd0d8a6e00c0000ba15157e09b40943a0cd41be478206b290600ad9fb1040614f30ff09fb3bd9582698c20b4039967df2096450549032d441668529bf25700e8d95b8409426bd3d04874ac02825b050548131881160056497ae100c66316701e932759825fa14030121d08914101186416024025b07013286a88200f8f560d00f40c3a8845642b328133004856090a86518019d8440186630e21ac02add8482031ed1a9c010e7d6e9013baa0b4813200203c174a2bab701763359b02488a56800d95ca12c5224f8dda02875256782508e75742ed1ad856082abbcca02cf5e340052c2e1ac452f85e86019782dc950a507f059025f0302440505c5caa02ab060c801f08163385b42f58700b35e98e2296c4000f04a30e0a2020d2c14c826e20614c0566f588500eb8305300c6c093780371eeb9213b0bd6b2049a34219883dc1b05010556d9540578f28d2201378afd80bb41005c0d709b5841336f39c503c965e0280f829bb5c05b20685a00b8d3a8600ad5677200908e8cd80ae9e297a016301d0d11008068a02070e58f80951f308406fad5d04010d547720087bd66d405e96f57e08da6fd44005a81a550087277bc81085531c201e30304800a081c2400292ecb0411e0a52bc07f8ae93d030170ca681a7b762646f059084a174c74e6408445576e064604b4a40e1da7110050e3c700
private def patch42 := 0xb1252a7012ab36ceb049d5075009a04881f0060a6821210bebdb8c0bb58a81b891fc62860072e15524193ee108704a16f07481d63a799411e1d684e07fd0384400879728d8010a49e8411d9c6a660439288f303298ce4806a0a240b412d55d3d60a5844dad032688a9f80508e1ed012cd8921c2aa20501d0afe1d5b5850e2f1cd412283a522260f059a8017e075cc0196c115840cb1b5510395839a4f05232a82c01f9899bac13350533211db1d83505190cc10018441632833a8812ee05f10580801a68b050867d9213b803199ade409be4d5640443534f68e1eb2c0fc28c141e2819c25d03704df1468c0a2a1fd84012093d8160860bc4af0ccf0e40c09c2ac68e004eddb440084cb14b210818362401e4b360e00d457cc32012904852
private def patch46 := 0x1d076783f02a018c86815c8b4b2e028b374fe00e47759a8252bb610412d09cdb607f90519211b28157286643882f42fe21d1320a0ec3d450d9615c5e800b1c6f483169c044005151a62903a48c81d864dbb816834bd6f01407ae2cb65005692f11829b20b77c1654160000b0c528d4053858005800d459a342e1e15bcc190c92ac000849ba3202c68fc1a81355b19841068f8f0a132047dbb82772708ac137c2955227fa3034d04f82e13a00b9cc848001e960f3206645278f0579106a785b93d49e43349843880a4cad11b147a78a2484f5c7e85004ea689020859004940d56396b6042e41db2040a269152040cd833f0bcf82ec3049a4788e06d3026f1004772b11805762787402bb973068265a611b2197aa1a4e1c7556b448184c7354c0d786f6fc0af64ac3403277974e801cc6397c15dcaa84c14012e0b4035f785438157c9049c403603daa06cf1650e0a7c8a11486b09e1188003261a200a863bdd505424ba1c81dc2c3c0c15c89c0ee0626b5f3a01c81e9df01c3bbf99400ca1c526052249fa302369562f80924b154c11597e4d00aa0838500019473d301043feac025008bf800a3e84dad000e7af7880dbcb3268028c5a78804024dfaf023994248014c48f27c1069f21f00822f7d3b0d6b198328235ad397415a81396c0a9e7802103f47d0b2807acb824008a24c2000a8681c7500903c5d5888a4a455415a41480006f90e4fd045b0897701a9c51260159473066194eb1e0604e26024d867784894806258de9e07450b42a03f37f656820fbbb5d01051f38b002283efb8120c93a5b020abe601c4486559e20762fbdb303bf60b6006832a93081031f505404552643904c55c4c5013099fe3c122d124fc02492b451038b8507b019b255cf80fdc91e340a22a181f005195e01840c019edc2a2238a86058f1cc2d044d6410d816abe59a00ba1f3cb8015325961096d7c35f81be42e2700d062297003e725813052147e260264aff34806ee33ba8079300c6b011800fd7829813c5bc2866470a2015a40bad0a73872fd01dc40b19c0fc14bd8806aebfee5194a93e2b89efbef23c0ab237820089cd09d001089248d8127c1a8d8485a438720872292e40c846868d00c68b3e88306149d3c03a664b911ac58aa948200220b6400aa4f01a07a8ed9b2089593a14815a4660e834eca616a07a2fc0140b2a72540029b89049c03f1f056018b87de97051e40016815a44a57014c4c506c0a6a5981b05312fe198636b611bc04462fba6009cdf30013c67d63a8d934255100caa1a1400860e38f00d1b210b3805918ce4c12ed5baa816210dcd611b7900598454101e6c934cca40225a86ab5904d7520878104c771b02c461c8ce05c10ad7502b7485a18215b745580c9e178ca0551148cc093a6ef79028c0cc58c066437f24005e3c79804fd46a340234142a54050e418e8185a0f2d100703d7c0829803c19c10a5b9a86064650b4704646a40c025babd45813686740603130ce0302d686c8e85d92fca180145c3dc603971cc3d14a35dc3d0265a525a8053e36a6018e47166405093a23802100b2b34052e3c11c09a8a10520c0704b6f826429233c31647453408e231e83129f37da90a0937e46441f234a980a440d45a05152985101633e083c2fecd958c08b2d0c0f015a7395d85a2b8f8b832d55881e00c88236d096d8c28781f839f1100c1e0b1c60172e36c800298e05a022f32b2d4343c9b05005daf0a1505100c46f820837c2ec229e2caca0a2a24c5c04f63a82d8a728426b032285bca008544f2a7043f32d43828886324807a579e1609ac4fdab0a0e0c9b7007ec267bc0aac0fea80912b887a143c634b282728c86200f855bcbe020719446023988843004546520813252681c09809010d0bca6e0cc02682321902ffd69c4c05307c33509a9824f7040d46507806cd706220570763300493191130d534260a014041f8be06d6ecd7404fd1b010027f86d0d82be60404216dea72ac04635f2070a7517c09009c9f43ba007a28372047f422ec026520d07c0c7958584095a908fa04f11605a020ab195d82c3cf3e0c055e2ef3d0cb547c4e006b294cac11a106bf008dea994903af2cd688240ab31480e21c82da0774922920920063b4827213129c0820b3698003911507087b131b50c79372ab40d51e60bc03c6d82a10cdd2c6170173bb97200b51fe95a19023f20d04b34007a827484310c2885bccf6070cea896001988c5582679a60240f71b493a0964828c20c974cc2800a23ed8100b4dc842618a0b84b5030d66d2c8178aefa6c28b5735b008daac0440177840ac86562190400d6d984441442f49ee04a7046d69069c3d1342692112440944878b204d51725b01e6b5149813289c9a2001efcded010e86c1f819f0f7bd41328549f201d08433502ac6154a8a600b34b0105d3fbca0852bccd309714fd878c9940e6002e053ecf408e49392a01e780ca288c3a7fc1c10fd678f404af0104e012f85417019e36b7004a0df79e6003f0417200da12ba781aba10acc0739a7d1407c6176900472418b581b32cc94020056e5d2080ebcd3403996e64381f2b234081200a235c01b02034c042e0072085613d72a012150912e08a6a4043024d7da7f0162bd51380ba00c6001736d942302117fa67040ec015bc0805ff97e18dc8f0c304145828e111cbf204020f001e7e028303c7f145e2ced604af40814812847f89e183eac4c102577be4a01b4b534ec0e9d7eb20261a182e1024b185898819c0d0a0105d6001a05ecc5a2401d97ea1c00fbbf00700699f8202025ce820d13641755981ffad72142bc0ecd8808788556f
private def patch50 := 0x2bc8d869c27f66b9020a0acec1e0871976e680574bd7080baa53836093aee42c050763082815c407aa004a66c1a60b1c3e49a04e617d5186b81a64f0150d5084a0b1648485017769baf81fa40a5f804e9e861a0b140ac33052e0c3150259ac98e40a8e510bc0892f8c4815663b01a011fcac3980a0e5209002ec11bc800701cbe58041114f240b663ea7206c7160ed05711867701f2bee6940dca2b0e6019055bc2036c7f31002a60016c0545077c580832932ee03c76fd3881942a9cec061a5b87c0775085060c67740898245b1c7b80be63c0f801792f0a90056950b481c843a29c44e65b0901802e6dfd03b26f53a026519098414f0c929808d6466d1152f44c3c0024be3b3806f5f4d6401d67c39e0b226c3640072361ca00ae2388180998bfc33051444e8e862ca55a18091e2f33a01472847a0bea6752c0229123b3424d823f50452d16560028d8d86701a8b9d98415242c08e1882e5897149250f09802042895c22e459f4a11fce72e805203d01b8253b0d2fc24aa4800802fb1d559027c8c4488184c056f414ac8698611fc89b77034a8360b828307865c1478bf0080a504345405291f607068182066c2b985d6b206c0f9d70050a2da8700c9470208082def4ba0872d78e30c4164ebd0a17b6b1a003c4e0ee4275af104903953d5718139c2d47c13a4c8a2e02370420e0c3b632ab00dd234d1c11e17684206130201d03f764ae1016a40b41412c456bd405ded826600723adaf85220efd5801d5e74c806a8e7db404e4086a0854cbeb6d469d9f1bb20920a54a703ff6a25e82222f03b0135ca893a03b70b89f04782e2f782599f9104067d65dec038f0693308a886e68813ebd16880464ea67400dd0c4110a927e416808b021d2c07f9975261690baa3e033a7480a802639f8ec2d6567c7a027b00d3803c463e9880b8c08394083dc7c200678e4887011781a57825206c06800d0c864e04605130d
private def patch54 := 0x281c7e7a80ac87d18202f4135d982bf97356c11fcfa5dc148672fbe01ca9a28f82ca9262e415b47fb7a06ba88f75044a7bcc5867a35215c0e3619bca0120b6f9c054e52c5a06a12ab3482999726f045a68d3920c804e55f04cacbf61811d9ed8a20a087f24e0177980c182cb02b0640926618e218c8d863005320d91e81159fbecc04226d968105137c660ac814bd900b04c755c359d1783c0b18260eb00758217182c38c043095e461ad00ad2195b005910262c85993d7a88142587988033730d3f009087358009c1d7f1034118d89e00032d9af0d673f86a02b3100634114c51e2e1af81bd2902459720402b4858620025510f701294f5305026893cac064c93cb5c15f42b2161316527c7005d9a0638057bc6c4c14a0f93aa00f6f8ef70c90696e70568a8cda40e7a250ac099640e9f007494cd9010b3cbba8080c9af70191677abc013c9729581889ade0005b9d362e07d505cce255901ac48264055a8035e03a0640a589155d02287058b8073cb354c0abe498c60036f6ef3048164d0280e8cb6030094a0e4f803952d810051106b1b0474cbd38c0de20eb800ae61ac5300db667ab8148c932e433cd7f02427e4fa184050f327060277aeb43c06065b13e1ada3b442005b8235b02612cd788150cf9a2e09ae26e7f056822e4681b7ba3a0c35a46914c00b118e390c7e297660191b9fab01510e525407810801c04554875a003341fa6826d146efc11e71822e024953db40253b1368c0b823b8ae04d722cf20286225cc05bc9bcd2c03362b47e05690e9fc3548226ad04a2393c3c08e23f2f0349cc4f380264451be066c95e9500c7dee4b00a863cd670d2747c6609724267f42d4e248ae0822d1a440264910660a8d26e1cc0a2e4180e02a3219a101228ab158121c7a5781299a01aa13bcfb6a800db8c7078436cac224261e462de031639fac0a9874b6104b8c7b6d85548908d60a702ed810c1c7a21406811bd770128d783680892c8a1704497249a8275a576b0035a2b44402fb2805105482c43e058c4512f43195c48b418849ea9305144c40f02611139980c0a2d0840950cdc3d050f4c45a829122820815440f8c80a9a274b603038a64f80b449b05032483253a076c20f3104a144f20859c43c2f82e2cc6666166510466041d6471a80bf4845340bf62816609b4b389104a1660218196c2b55410750059a0a80208f904f11e50481fcbce34013d94215e0840262f00a3c2efc2001249730009d0c4ef2172b028aa00b549fbd018492ad7814fc5105a06cd0254e0c9465e1e0043c8b43c084dd5d76088e8ae8f0b842279981d3186c68102da041603707b37d12188f00102941593a013e8d2b424990a6954047269464001b3b0b4812b57d92a1a227f09f044c3f54a028e0ba5a412d552b000948c281900ff7a755824017c9e811f450522076eeadbf04e35064b84e744e6e8065613c4a08c4d6c4601d7896df8e960623cc031c8c72c0a3a0b556020d876ea802bc8b09c138c09bfe0a3259d190b6b753098182c380a043de43882210280b7d0362822048195bb38c82a216b63008eec6d3701ee71d64009eafdcc005c42bf220844722b700e656fa68023ba1b403494419cc02951f42a052022e5981ed8bbbec0a2a2903c092ebfc6c0d103622780c346b4680eddadc3e2a102c96b00512b7c48234906a24048e399ce27d4ec47102eb836a9824a2f42cc016e0ec5c01cf12dbf04fc3ec00015e41963c084e2d9c60a420483d00798ec678202b9715433012babc05bd001af022c8aa6a8056071e2c30a9b88d809d254d9100668acc5809a43478c1381208e0091eb2d3f01801e5bf81c5bd83d802121042017960e2f304c00170181ac3f71c4217c9c6fe01411bc4314b95241786741c748000fe3597e0902b7d0a03da71a9e925687b8600f4dc6a9c0912add490cdd3be9301e7bab05c1418938aa05e22034102cf84a0c01234460f41308f630808d6c0cc703268064289274314e04f55c5a58000712d730a69305a701e33a62a4310ca4cfe09ee0f5280497416e6020b3435240f9d69c76176eec006002472b56021a3244d4057a2b94e070ef2c5704386449382710955bc1081a8920019e06f77049750893011cb0db800cfdf58ce081ad74b0027e67757826c1bf3c40976003680702f1c41028e82c9685bbbc82e4120962896065afbc1d04e22d27a813e3af8e0268e1430a04b70b80801c388c1981043d28a805506ced2028303de10cc74104880d8c4133833d006044007d101430cec19e5e827780b2dc0b1e0585e109a74b5601b36bd5800e1a85c7831a4464820782c420200c9826e881e60afb20134ccf9580754086db0b2978ca801f8b464a452ec3e33639d208c4004cf2f07301d038f3cc122c513fa13b8fc9d9045f0751f00a9439344448a0d32a012b108930a971d39901f6354294092e0e0d409b24489501c97ece381abb7073413746381a31a4d1ebf237067501826697209412492d86c06a8ee48403e751713805d43b0f808b08467a1136f6a1a01068684c8180907c2852d8052cc0816c4cff02458220c0225aaf4480805fbb022848bdcb8011a85e1f003f836d5412880e326188491dc002e51d58700864263e00b9c00e2006dcdd96414aa110b7806f4253f80595ebbea094e72c9f031551f52807a34da8c020ddfc58092a2ed9d042f5c60d80fca31c3806f147df0030086720045150c908145beb36c12bc58a6001d0cdead0c780dceb85b5065b5032fc5f0f604baec1dc04c01262b824e1da068066ce9e4e097e1ec670447456d3821e1f877c0a79db33410d21274a01688325400cbb4da2032ec068ea081ca5da209ec7a0dd8034c1e2a0063563db41586af69d03e1001408a16aca0d806f9c5c76091e7ac2f04b51a22c024191a6380cb8635c4122106841037c6dc6a0990a02af40e2db28bc052a31b0d04b00961e0a570861d424d17dd7804b8fa40702d30e17e80e3bed52011dc79b3618b09941c1bcd6504381503c14c0a2ba04a2207665b282081d82a29824a9931345224e094002eef4db3029d7a61a801f173cbc1228d6156017ea72ea00c32c79781ccb4f1642c99cc01406e6d9c921432410d682352210dc11f4db9da02a30187100026c334844e3ff444a0e2031a2025ec8e9303626c27085e01ed914323c9197c15ece5cf6
private def patch58 := 0x4e24afc604576dd24804e420b90103e0cac4071f18d48019c9c01c81884885e40fbc146c818cc16b23054d1c30d017f921eb009fdeadea07b4ffe0503c38a28980c34dc37010e1ea3a401b539c45054301b1886a5aae14003166a2c409f88425f0d5b008fe024faa1a481059bacfe2aa2a50b104ff5ded70228a13c1815c9150cc0906f211514db2f15682ca93f0583660279a40900f251c0ba107dc0005049d8841658431c002b4a93a704ca20f6482b3a114dc0d446af2e076f17479152023b2e00feccc3d84d023533a0b241290405255f240807f4d848c14dd688fe04111866501009c40b0225b23a383644241fc0764f0a7803948d4430157bddb643049e5c1809ae8c67b03f58549482ca03232c11a9bbc2206fb14594003199cb58298ab54cc103615042062523d1209123a7e601f93b792c152458c2207091bc7c0d902522c02c615b164161cc581006f118150001998ec302b9a0503490e20509004f8eb30a0d504ec69828d27a75013fd9716201d1364e904b25752f019a4725c85295d09ae074d1783a08119b66d890546096c0f6a2189a14424abc6057e13aac80c90b6f541600d40c200ea3b7db04338162702b22391400fe60c2b21ac870567010c36de602a8a5d3f0202da86ce00592f1a7022c98648816293ceb00d0a2b37a0b1836cb9055c3d6b280da43ba7c10d1ce4320822b56df08d1857618cd645d9b82ea22820a0a10c6095016e9aa3506aba5f0b414b55f9e00994dc0bb042f80c5402bb8ee56416148c9a20b02574bc0541478be05c7c376b416208e8d80a327961f053f1950784cbcd003c16147c1a217fef85de02e08c2f585f7c2f1b40d02054a41a404de3a13ff5597b0037c9d7e43124b7e2608dcafa97053520f0b02bf83146c360c691b023673286904627b04302c38ca19c10087fe84080af35f303d6799168011cab7201575150a218185133809a406be681cac581d03538233c205c677b8f04f23d72902922c235011047ce3a088c7670103b881ce609fb085d2415a4f500a0a10965f10569288ad0128aa3e000eca0a38605d524c790a248713e01a2b69ba4109d7ed542a66a48f004d045d330065c1db102e66269dc0468d134600a29987801db4451fc00966893407b0caac501852d3e20261904ac02531cd65600864afce04db10b4d00c1cba4e814b4c2bf806e0ea69b00799986a06b38665e4061e1dd1c00451d24301a89729481ac44865c0932588d00912896b305612aab185c9899db80a418a69215db23868091d12be701df43c2640e4628954039b1d61c03b47eafc05f6a49c58157867b1c01b733451057f0624d821cb0fa1811b5b4bc8088270701054d33cc69210bf048c14500048e29bac7146004b95ad0850cb67cc80ae8e872618aaf38e80afd9086202889f38184b42412903a5e9ad3904047c4d20282af812814055ab0e039855bbc14797681e82900758b442aa513821846fa1360aab8a10781869bee0415f4370c6065afa671055a1fcc4025ab5f4400f619d55e053012baa02737cb5e822e39b65046fa5d1860926d01ce020196c0404704bf45024be6197407ccaf6eb05711308505333bfb880bacb8f1e0342407c1026b66b9d0d65378bf4356ce01f4052f1b9c4143e7b07c8043cb15cc0e3615314227b2e914010d615b686a80446b014fd2d0920a888c8e201e62afdb01f341d19c34892e2da0ad22a92d04e902d3c02b78993f009a885f54084c5131803a68785382a8880680155cdda1032c90c68e029e8d8dd85e6c2a09010f14f57007acacaf412b98b2ef828f9857f412cd8937c08802fb0e00bb559c606a18c671414496018e1ac86389401278c920041e416ae01085c2c2412932fc130532028f98015136f0c13e117c00189a8d6ce0343882c902a71e83940c7a37162092edfca80ced5e885805ba51e7c155ccd20201433042401db952810281aca3ec47d60fd10141648bb00540468450166c6861c467a5b05001e328d8600e98f5058469c9e67808c9d75dc0533155ec047838b61824a9e6a800649636ee0adc0f09d039a369a4829881579c065e5a1140a987acc400dd8b52582a18c56b421821bd0a024129172027b195d184a4cb72ac0e461f0ea01412a1690c9c6bc94809bc678a020d25f0160636cf6f9021e131d782ae17f2b41225c48ba26cae5295017638bd58238b953fc281cc474c470b0ece5033b892ae050649a49c1564b69c409d4bd8d200e09648409cb43821c158849200003f0829e040c661398106c9d40c132d988ae0602d72ec0841976278a7ca7968c45adf559a05ac5cf86056a0801502363a308414d5171b615831bd52024c467c200cec5a8ac03e652aae0aca064ca05572768405212ccd7055849a074092cab2390d2f1c8e78142c8d26c09864a8d632552d412051e12afe80ac988ebc1259b618200ef27584015a6c59800384b817c09322fbc8060f1a4c202868d8ca804fb51cfc2efe0f89a06944cb6a0d602184d029b1f94945578441ee0334fdeb504dc4fced067c2d619072c9a50ae0816d62430555250818a972490a46935b5e1604a1254110058191dd8108c3c8f003dc2477404410a25922e77f926829f9fb020656e5611a09e2b3ce0055d0866806af80a2b06cae2d8522874f08910d194c08106219b7b741540842320aba2a4a40536270c68196c41574357c410801a12a7c8304e35da5082770f28f812993ec5e0728dc285024492419023ca19a50031652a380a8e4fd2e252f22ed3828911b7cc035554ef20aae49c28017793a8c81cb8edd280ac5cad980322ceb37043d772420052ca64001538ae94a05f22b77c050454434825c2f65e8027433f6c04df21c280bb880c9182a08515a8055203d3608d8e18c40234908930620bb41701558770c4013b2b01403a27acf2804e272e1402f6531c005951c07202a173165002bc7d72410b9045a20331195ec021666f93016443974409664406400c52417d0511302e500fd48a47814d4173160a923e5050d4233a450091bceb5012fd7aa8a09b0b055104db2dd1c866a2f810c066e4d19405c0e36b904c53f11881f6b3d97c10206561a114b2988f009f55bb88248b571802836461a007c4fd0230b40822df000d4a03e41508c9024171f06ce5033984ac3814cc108e02cbe17ada1a6060d440057910c68289a5132c14dc142e2041710e0e04b25aecf812ec7941013016c2de0a00a48380c22593410238ad587c1350464a40a9e0449f0378854268172c4d52c0e65c0cb218e87a69303a981c5782a29550f001c6482b0043cba34101ce8cedf01af0ecd4c7339790f40998bd86c03cb7f80b0e7786288c2ad23601c27f4ef16809b384d28849249e1bc0df13f6101044283ac085991ea782a193125c35301c8420408fa69004c84a8f1015211adf8347cb5af403b8a735f04f70950584c2bfaa382b7a2e000036922ce70be86eb07017b4087ec0ee1b4c9a08ce6a2a40ac28c24000d147460c23624d86606ecdb279049f65c2882a09111a8320d92acc019d2647300b473f760188239cec322d43c3a06ec5b339006e493bf82679158e83514100060312e96db0bb97de83826e8818b413512e3540a4678c8e0b9459d688648b3b06c05ae33370022b25090005586920012d44e68034c8c10c205670b9c1012a8fcaf011e3dca0c07463c25a18d83baab03908180f00eb3caaa806d1fdcee007b08e5603e21b586024ab223782c5e17a5a04e50fdb304dc4dcb1025d2f4024108dd40a210b319dbf0371814908285a2e18414acc88b616cef91bf04516f6230a852262b04fcddd2460360cdf18050844c6000b5b4dc4402de4421a0a22279a104be22321822f35a42833ad212a40211228d501467f1408238948a5c09ca2ba7604eb06a0302d677d32854645e2f41448bdab6072500c67025278d45812d46a238067237aba09540526401af79b52002746e65408556c668176a63b0e05380d2068cdbc437a413d53107c088e67aac020d4bbad86779e963850a9cb10a04b474b6a00bc9182e86990103102e3df9a2a03a501a520c3714f668228b584a8135930ac20a444351e101290090826aa874581398ecb5403352002503cf7b0398122c6a0441115bc8140a2227981053118c000096b9bb58063a36a9a07bee7194022703bc202861fc10c0c72178fa06c6bbac4008a8f29f054db94a740fbd0659c278ce35d90b028701101f4bc318033e8e72be0a2873c1708fe7ad4f815726dcd450a9c68fc08a2d949209b18e48000c7c5867c14a098030016b21c160280265b702470b99cc344cd41ac04d91783a04ca42cde01199dfda02f3dab43609b289d80032372130028c9a102414ac528fa0525129040488524f0028204d660118d9f9dc09d894c2402687f114868910e5040ecdce38c09989cd3903ff40b5e808cc774000fa0a0dda12731d8fa03db78a268092126e30012d546a209a048a000cf51ecd881ca3ef21c92850641421a4caf1901218fc2e80424820d40a760f36802a89bf5b00948e0a2858641851408363410e27ceeec0000128ec8e81393afa0cb04db62ee04e515c1b01428f44e06938821c80d59eb3700932b315400949002d81cfbe80e44f61e20360548a831f0c31535270142c511b414349127c023eb6b3902e46b95281f0bb535c146ca50ee08ecca47d02128a6a38272a2a46412dcc741a01131a9550a64431a78573c33254143c2c29808f0c94070501362848e8f8333100d81d83e007e8ac2751370754f480fdbd19cc0a1620a2a049b1603a00fc121c6028a00747c1335381f0224ae92bb252016218009aa86d40332d3025405b50913300898f43181e1a85ab43369310f804e912cc30b157631305291bcd7403e5f94cc050b1285a051b0ba62022e86ea4c130cfa37002783ff85015e89acc824d05b9340f357f4b2085a8de76029d884370a8c8812f00259f24f0058aeba53033382211812a4520f00a0a0e3500640fd181031f82667028e04b1500425df53a2a2a4507501766717e813f4481540485276b60a10305350a7c58b87827c91b5981418cd0e409fa6ccd003ea7484e01fab8a4941018fe54e0806ad25804da4a029028d00a1302699bad9c03c51808b0b832a187898641c1b407c184e0e09e64f56a04e32a2cd8033c740e014402b9f004d51247e0d092be5582759ca4ac0cd8f263009ec7708b03b95f531864d2d812811d9044561a24284c200f48e01e82890a32fc09422689a11a31acdb046b63a34824627c6c808f60eb7e027907e0503314eb7902641b16d000bc6ef0809b684d0e04995aa29008ebfd90c0195cd576066a38f30106f8d07e01b03f412811e1840b608be0c68304e918acb80fcaffc1813545739e565102c8402433e5a7060f906ad053b4e69e217545faf11b6d04d8e008446b0c01085b48f404031540b05011928a85e8275a580a450966c05010757904bb506040dc63d70c800855ae6e18b6c7cbd034c7ee1882628927980a78616a8444ceb67601807614800d8c0d8080c96001ac06c6ec5af04e33da6080edba3a380a6c70ea40728ebd5f024f6cb56828094818c00b5e4d0203670d59504795e84100db4533982f29d09d00844d788001cc001b886489eb7cc058605422228b1843703ae6dce681ff31d76409aa1b994260ef55bb0cd6086d90202ab68e00ba909634009f0321c050907e20025a27b23c0d4df603c09f65602b0ac980ead826b13963406f2261f4048f1000e09cc7234d08b8c5a174128d4d12219fc0c8e804ec3620406602531e82f40f0574039b0ed500c2f0af4d00852c6c9013dcae04c0136d6ad9048007b22016cc180e4250cd1eca1742e6d5f048659a39127916926402620243a1936a98610459111378485b56b5c0ea9d991221b70a9c505010043f063222f8200d01f708803fb0c158039f76a628a0eadc79852644443209e02f51d046c5de4c82179859f404721d300021b1682f0c544590e016ebdd6c813e08390005ccff92a03e45f10809a1bd152410bd82afa02290c99b08b98b4470269a0302006391ce86003826f75005a85adb01b417abf009453563a13c0eee5d024186a59014793cd100af5ec3a80806d313c00ab5239981f23535f0129d341d207b4a0e6d03f1672cd02341ea8640ca14ed9602d71444b029a2ff9d0223af154c12a92e9cc19a63418304e723687002444a4b40ae5ef38209209357d002f1e1b8025f0b16fc11ecaf44609c069c88001c8ae3e811ec1d55c0b96048720804d8c6204af4a85d002e39ca5c2eed3251e10d8bbb0c014f820f00554a9fbc81330c3aa211bc2936f04bd1cedb025f2310dc26e185dd804e509c6302348682701e3a4ba380b9de537e14ed098220179297b000ef41c634023e2a07408e2b20db0ab18264b81b3af19c80378f8ea419748c80d010d89e38027982e0040edd744722110f0268046024b228833c5215833b482092041708552009689c5d81aa9adbc82271dace6093a9dc30034b7a26181b8238b0c10611ac8e07dada45102377e2e581adbc82e80882169720126e76890ce20068705af1f8b7013b8348460738e9460013089209813dc192f02465d7cde09cc4782d042753af501683898b01324ef02205ecc7a8404190f547812dc114cc2b69e933207d8af21b04e123e53062c0c0930091cb268002d50c13f0129333aa810f42d0e41058b74f8060ef791b0cc933c7b09e134269c0c6d78d1e05e2fd44303537941d82378578b830492c460294a9205d10087d70d024f24836863aa18aa2179cd198104b4246c981ceafc8b0108d58b9e04c2a46f90c793eee381feb1560810693c41c083243e8002f970b060216acd648253e1f11009427d54f034833977026c0364200a320024218e2ab48e10af76b2f8206b391100e3d38d180640d7a1e021e8425f85d08d3b4c09860a9360758e0cd103cc6e41c89ea06fad808dc6c68606deec41302f41798d027005406810356e35c35e205f1c006f87a6485344140f011197682600d90cd240135195ad0029032d8012fce408a047058739001487862815d3e056432e837ae800f6e4a7e04763b2e2825d8af5a009f16cd9003789f710017785481025908761c2fdd7b34407eed008e04a20e8d9899ebb14ac0e41c61bc08e28659d022c83610826a0a52e00f45b1800075231ec6028c7ceb08468c2b48c0716148120728dfd0f03853696006301eb76802ba07b3c09009cc48016485c550a6b02b0e00ec5bc09a03ab084ba0c313471b84bf17dd10042e1a86a261025b0b02125277b811541708410f10040a1656e897002dd5fd4482329ad79c11c53c1da15fedfded041f1b933009240e62051a89dbf800367f73903f06548784dcbb8898076e108a404aaf61ad04b32a295802242a4400d31a73e01462fc57608b47d2f7826485339821157ddc4042d05c2604c921c3f80e0abcbb84cd1de124042504ca70c5d54c09024b1ec44401b1d14ae1888b209504970ced405f134203406ba052a018283666700c783e9701f5ad07180622120ca099409c8904c00ca7e86549d00044cfcc6db803dafb993015e043a58175891c2c114d173480355070b004bd298220174b608582e29b328c0504ed1cc0caf340388a319357cc1290e41501490e820c00eb852410d29c0024448d5debc209188809414c31b22e8003ba39380cd1d9896126b0983703fd3312d01593e51f80d39cc9e41728db8e504b924a538c013fc69804020aa6a066ab426801bb4298d00f941105803e5e2c26059cf390a04a41f0a80085c250f40aa4e2dfe096c41cc601b282e0780a13c48240f2522c8e179ec2d7a04b00fe8c002bc251b40cd5d50b224caf893604ac2d84680de4130d0070dee36804660632c0cb22504d02062c7584522c93304063abaa5900db83c56013cbe53bc0d84a9d8c19380bd66022d701180403c1447412d4601600810bd0d204bb02604062e27525c1264562c804fed7639021c6eb20024f9ab03806d90ae241694e642a011e7d8d38122bec418496934dc019481853701c17e0b401453578e407192660204fcb46a70c0c2cb2101d52f372407aa0309400ecf31f50b1974c7102111f07e4110cfc37808d427dd10cb30ac4780db3fe454274df130419421a12e047545c29800b41c10c2881a44cc02f0de25504a827a2b823919a5f011ad2285a34d4fa42d04a627a43810ead7ad80e459f2aa16221eeeb0bf95f263020c2d91b46215afcf628385322c019f2dd948171bb73b80931f39c8023c7b31f016e8165f023c92a63430bcb241815629c2bd02595bd50824295c53810501948614c0f9c14009081a7a001fc161800755a04ec08989f04b045300af681ab37146411b5079e043d8c9287005a6674d018381dba812a03e95e0178fb1890913547728190124b5c09a9ec9bc0386fcd0e03f85c878843840d31825aa0408402d6a96dd0ac66771100183fc5184c8d424fa085aa50f004330390a0130bb66204985155c60608182e71bca3e7230898b02ac029c9cab94171ad548e0b9e60cca815c0cdbf00765fd0360942254bb019780236093fbd70801240b319005a2d7de6048438c0e01113ec18005a1c545a066ca4e6604a405a3c05a537e2642309cf43e090c27d56002b81c2681f481398005942366015b6942af033471637818b1ccaf411cce520607b6bc51f048c0889f019831a7d452246fa70227622b31043e4fa35010d3e63281104093ec07269a23903322ef5f860c9a77fc0da4d2d360714d18f1043051265889c2a6b680915ec9c8012efcd4e02b61b97b8224a50360048e0281a0108b8ac102c95f12a0075228c18126c089660880591cf01e37e21b81c834036006a9e7b1403f2e1e0600407ea9a824e0970f401d4fce2220624e32b0458048e086339d045c0851f382e090049d28
private def patch62 := 0x4167b4ff05b84811280aba5d00c00253a40201bb944fb888e4d650c16743b8a6072096358036b69f82099b46b6b40cce4980218250a49c00459c653802f4ce5d81191f5158154b2d46901f09a049821e021cd415b11705c18d0f9489004e93b0b0261b7f3a8222e354f0085af71b805434c6b082a6859818158d111f60afe6dc290c990d977858c4911fc13c02852e281505524058a222488498c28b0415214608e0412a8b910220924ed00d6cd00c4631a6d0940681119e4150f4790482b716455c268e37498158322582022b517c88265b673640f19b455c062710e0a002a9b015027234908c1249a3bdc0298d535702c89365f88574d324c15d42da980902e913404078169200e9bebb9015c0102c8028f06ec101b15f1bb02c18d803803e65d2dc061675f840b3a8b4c381e2425564160c230a20a104ae53057132c0e82c00532440f8a0d25022a531ca0157410090016fc378a41285a932407be0134c03665ad9082b916101c15f02490809546fea603f77b0e706bd8b11940f5405e9e272b1302114d46881e8219826c741089fc84e070b1151e03fe81e44821d30e9f00a815eec0185efb8470a778991482b211c4d822820dd6c0aec3704801e494ca40122c945781554f199622a72fc3c03078ec6984214c41cc1269c092a008730c8a04655f72982952594b431e5d09260692b771e02df5e19b803031cd880822558b607b09271002b16a98705014aa0dc0a89216ec018f2f0800bc02cda000733efb4c0192542ca0ad015cbb00fc5b1ba02732577c81015e5b260a8c4cd7201689641180564b80f40cbe113be05df1d05411e989b18008a9c6eac13890ec2a03f3231701d631ec0d02613075780355e05e6119f1ba0b118622fd8855dc7d0c800de51a940706beee400297058e8109302d180c6df847603304f3aa033d6b363012039bb90322c68d6a080a08f170d23494040263b180a01075dba960a985c404022192431825689fa3c1340d64820426e8ee109077cd6004cdc993a802424fa2809e088dc503cc8060004a944c8a054412522007a0f0dbd04711c15f8e9982460409a207c960956cc40e02089146b0293a1219404bc77f520a9c2cc7d051d46c2e8605af19e80e2011e8e060313ce200327317d84a2c9c124081a4584605c67db5b03887dcd401ef3ed11806fe13c920a960a020006e926928137c1b8901181b7a0201ab179f002d2822ff804ec706e814252903e080ad4e0f138d8261204a8a96d982a6e1e35e076ac5a9103a246381065231e12013c0c53bc1798fac7b091d8810f003b4961e80df1b6cce19c86e5de03ea79c5d86662cf048136d3b29e04c51318704d4157140caeb9db641308a4c6409f89348b09af7855702891f50d40d39b6cec05bd11c61049314b3b0089bf89e0123cf847e0a461c50e01059061782352d275812118e94a00c90763d050d36e6b816e35cab813986abbc097caccc1047d58ed981b14080a409621a33c0972929a6016135fbe043a43283429f9f44640a4a00c67032782e7481583a39d4045624b8c25c90d08c0a16285ba064330c1dc13b51602007eae70ea003f6df74826aa710d8142059a9e1660f85b103c27920b818ab6b9dc1135a78ee1798f005f092f8dc6d8982348a70331945898061aca2ae02bc3b3a0827d9d328411ecd349a08e82967401f5856e380cc011e0001e63423c05f90881804605bed0814128fc7801de39062011b15d6f032b51f75012243e4b0035619bb613828db500bef7320480b0467004042932e9e09e619d6a0078833080026afcc6814346381e094cabc1703e7696e0893f43b1700dd4a1e1609e27142802955a37b00de928db8b3e8c40a0090ab90360471560c882771c70f432e4e1b5c0902b942e01f7840da04c7c5b058051855eee09d27400d008b4a3a701523b88bc0485b359e0754026f504af422c4016fc133441364a92e6031d10d4d04a622eff802fc6025003360c3ec095095d3f02fb8180c0108c3b40811198d9de08a67aa3e050007839823da5070863462921014b0d46ab0bb06c6e0003134db7412bc113de28ea60e2903327da0480f84430140cadf1a1408281a2a404755b213001aa50d100a9a0427c04ed0986704f01a6528523b6ca3428fe171580079069d301e36f74881670a4ccc08161b10a09d6048d501f47c90180d68b7d7c134cd118e00a2f1a5c00e776d3601d43933b012c4e6abc0574adad808cc2a7af81acbc81a0308156bbe1364f9606047d1cf09896eb1fa240fcda99820096eca6a0b1b766cb0020420674337c94802039509533110686c9382170869d008a9fab5e04eafc97f001f3eda385aca41afc019222862056b00c130c0a6780402201bc8cc6d9dda92e18624a26103e83df3d82193052e80e85c9076079ed3d490b0a7c048020ab1644410d4484c201970896b01df7c2f4000cc34430263219866061ad163e0cd80f832026a8b91980075d94a607dc14a980cd2120500026135d4c05e5ce4b418205aa650c8f48e1b01e834f3d404e579dc404c701c8409427f6dc025f1722282a49e8b18198e4747f1a557271402411956a4645600b4e080ac2d130a7b73106853337d8e80fd19886e075cdbc1a040a6302c847d1dacdc04ce1317a062af00c3038670657815c3b76700f1daa8ac0636f00810c635143401baa23a6c08b6009e0072edd883045d2aef902301c671022e9cb4b4030ef31f803b36c2140062105d240ad5f18d608fe888f708426e93e82541a709c2c5ddc932073edac41047836cc2020f29464421e18c57e091e7fc09042b5589d004299cce010b165182078e7b268006e8405881eab2344c25b0b0e6c025ce3e4d04085fa3405a3b715d41091641d208d09609002657c28b01403439442f30c1cee038afcd4f01193a59382319f65ac12a09396e025a5df3213e051af501ed30d47c12bc790020738d685f03a52874b80fdbff1640e95a980e077c4128b02cd78e47804e886cfc11947db8606b8dd0f3088780a9104acab5b684b6dde092020a82f1304a41d80706031c586010c939a5c08d86216f04932a267015b3b448c1224782820426facb100ba2fd9486460f34ac123cbf8d205bcebcc101687ee86024f0912b80a65d1af8049a0ef1203df5ec6f89f612b928076df891c03a2fb8b8
private def patch66 := 0x1a6e36646058238c6a80ce33fdbc09864cb9609b6d215202c99544582a29657d035b50310a000936c6d0d8e02c1d02768afa38072e4f3880aec690900c550078a81f9a38c7434f90fb000b004208f02989442302ada0822c08ae055540984d58ef055136ab208c6825f1c05525ba620ada5a081052f31ced82572ec7f407e642b9402c72f80d02df7f13a80a2108f0033758c99c11691f6030d6f0ce0d8140c6a6cc103c36e4406f81036300d4914e40270aff2f801f65c07827b5001240a6e3b5c586502d57e027ec0875417a4f39c2022092274818fb30bb812c12d466014d2713d00d55e3ad80561dae780909f05322a144dde50133922a50013ca526c0781f3d400a627648f03d337d8681ac3a59640c9e228ae09520aa7f02aa7e92380f4c8917c0b2e2f06213151cd7c050b11ce380bc4892ac208d9be4e08c2d3d3802d318bb5827a8c8794009e471181a505ac9d002d90a7a82988a81f41248bb4be07da086fb0b4283c2500bf47a300045a3ca1e16f012b2e01067b946806c3ef9e005f58c626198e95d4b051c038450507c2f6cc2d3a0105006e0f496608501a5c1811844e1380dddec9a802c70d1b00caf06f058163425034138c0731800c918882041f5eee000dfa8aca81380de8f80256f4258041d3313f8013355b34073a1e15805e25e31b0c7750ca780aa44210813887d83a01630f505012d82acd05f1b0a6d80f5c255620950069aa046548ac684c1a55c7812bcae27c01e30c0a601898522d81ae0fcb740e0dbd20e0686d15f2002144d94026305c23410ac32c9801f80cf4c0c7f12ee582520195a012f86485a1702dad0a02d2796108555112bfc0abc92df60546596f7046307cde824997003832140f2b00630e640c
private def patch70 := 0x2b91916240eaa16bba1b2e5107002d26939e815e4ad4441638be95c03ab3643e0a54087e60220a00c5405027100811b139407037f8490a0066ce133832cdcc1e410906f7d30561220e7801a4e11e434e83146008050792d007f98ec1003f4db38801c26f8fe070317d35080c7419e887c32edd402d22a5240a32ab9900505289360218b27a5015dcb9a44073f1411d25063152d804402ff640642602962a968796a002465fb8052b36dcc012ad5ccac0ae273c7a04fa57cde029da53588046a661f809aa0beaa034a6119082a6a065840dcd43e8416751d4f401b626be300164d40a4064255b2e04f2caf45043c2e389817d40e99435ec8c01e11bca6b9801c797e0e0243b118980374f4f700aca0dd6a1b25293c282a90eb69834b534a72001af1b0910749920f05cfc2460066be5d14806c8da2cb0bd14159506a422a2c41590c81500968986590d6d1e870054c3c7b1811bdd0a0c11453084805573a40985acc4257813fd532ce21ec9039f038279d2101fa94cca80afe439043324f82d70cc567c288232b2786435a84214e007b2d8eb09bd9585680244bb09005b60cd300a32a5c2d03d82659a851849a2b4035e413ba366ce06b50221507ba00354b619814711d29a1a867b83101921cbd902a41bc2fc12298b3ac056ea435405284a234000f4995d815705094e1930d48f604b411d4602940437101494f8296091c36eaf01b19366d06aa10900013e0894320788c36a7025290a590a1d38a5e40cce1034e0a4a4b9a0134f8668e81be1f6cc04d69cace604bee5ad501ee4dfb782a804222815209910805571b4b804bc594c78869ca30340f11945161832f200f0adb6fb608096c5782808e21943407def88690aa284cfd853932dc380d6a180ac0575184d3046d4b134010dc8512014fc7e9b0096841667025f8ee41016d01cdd41149c293e298cb98c302968210f81c2bcd7980341f554c005ae8ee904fc4ea1a85d9ae8ac460f648a02099879a0803306656384b0c910846c0610b3a0858e8c78049266057010b339c381070d25ae03991e52b03bf3798502868ab6e408ecc6efc19c426616018c23bca0663ad5174433a39b08099ca215e0a3d8171b00df4820680dc203a1e19bca643004eb41abc0046816e7008ca370c419b834a09000277561046ac278d813595009209c08ed5c03751a79881354601380ed9a847e121b0b62303e67767481f93b23980152409c8000a71f84024b860e200bd47c11008123596014f30bda601b404bc5813318bda40919cbd5402231dd0500408a0e680adc506d00af61ca3003c51615d036b74106013cc4b41412480dccc0190b7b3a00bc8c8b981e984dbf80a7620212041119c190510184a08dc82fea382ec5c739e09e28903e0ce04b415062e05ea601394faaa0119ed3afd02dc86256028c8e230812b563882124910dc201c18230c022925190404c17864a05f5078db02577573e00d1903df00d60bde3a08bec810b02cf8604201efba92d80cd8f36320750e71a21458600bf012e43d4c41079ba0fe04e1041c400018e041051a3cf94c13052627413711842404410274e8139c205dc48ee01bda002b19cc908c93b1b5006f4662bc008c91ef805290d44c15080846684c04415ec053e242d0395e611e3030e1e799820db1c6a02e41e5144296c9cc8f04f530c02053dc2150c01687a6f006da173100cb0272f3806cbf18f80ba1c5c880812c6dba098b183b7805043669005fe262040a001385a027206ba9818921dc082751f9c1e09ca6889f00248b45385943f508813ec2715007b2c45fe02fe7accd049696cd9403422998e0780d09d5013d7214e066c9714a413aca017809c42254904ad4c439003b8c9dc0003608bdc050b0887201df8822001ffafe7400ae98ad5a04e2423460c1956afb825e87b6a81308f71a607d00fab8006e7fd0001ad2d0a180d31daaa2078ee0c2204a20f8ed815438c8e40fd0845460672ef94812e278cd400363fb7e033905b00201670fcdc0490226f1803ac4228827a1d5492003e26f6204cb340018123c153b802751b66e0238fd1f102a47bac585992a4a9006f9df460119cd36ba042259ac9808543d0b4091dd046409a82e8db04b23ea2b80fac1f3a40851fab3e16a8a6e9303e03754401e129d90c02d961e0a079280e8501316c94f010bc1c1a00975f62f407aeae61004862ecdf84b7bec77c068e08ac005ecf7c4d0c7d066fb00064391300bb9d3b6408327fe3401b22aba18033be181810a555b2a16b8e94c014521eb120184bd008c0de096da015c8cb658038e6f4760420ab8bf41275008900938804771813225a7023e9b066c10b17601c164c2baf70405536e88068313b1c27c602a260728ad63701487c6e8807cc260903210eb29a07b84ba840b8c4e73201b2980b102865ebb4c0310533390485444218e528d94f4060a00a9a08185364d08cc8403e81ecb3020807c2038be0552f6c95033d702a70106bfb364115d3f80405d8ae28b0c070512c825a04511c2138de65a08c23fdd403bd4d71480888abcf462760c8aa06b070ead00c50099f02550392c82898596420638806b7048d316750a3c86e66812b00a042065ee40d404873a00d025092f05407d10d5f8181ab6441004426999824890f45011589a3880398b76b5049c12a7680f3bf6204125c5d9f8055239efd0c7d042bd042740c21c050dc4c600672df8e813566aea602052aa4c810056e820023ad6a66018d66d3d845b3a08582ee0a64e80690622b004a003812846d3d669c094dee090090c65c6a13490576181d0b3136072607a07e093a08408
private def patch74 := 0x38b8ae8f00964529842d9d9f57c181623f0a09c590669012fa4dce8076624ac802f900a1c046d51ed005fcb360c40cad45cfc016eff92c
private def patch78 := 0x3cf8a07b82533925c808d65c2ec14aa5e3c20d8618eae01d40afdf011e1e3a8617a31151104f86865600664c7640165c538ba12db2c5cb045e2bf8a8df53af97c0dee2833608fee8d9408f92a9ec058ac687282bf64e954094e48ae201db98c9a826637a30814dc5dc6a1054b5b9a051960e2d8600c2936c05aa48c3a09f0c2178024997e6784f6cbc5643650430080b1a4b0720bd0842cd0108cc62cc2cfa3f1fa02702d7d803588b6c78633bd53fc0eac286e61680ee2ba05643aea401dc8b2dac14c561114263eacf5701d4635b68194c881e0161c139e802213588e0d4b422bc809d4d510c15d0c6a0a0a0ac5c420cb03835a8247ba34140c908572609ec492790463752c701e4c373dc0e12252ae1a348d1e2008b91b0b04c6bb6c5805d95ff1608284133202f16379781ccb2ab9822761655e0788a57150191944d684494cf028055e2fcb401f32dd6b057b2062a093ac9259015bcc58a822f52d94003087b94a8e7aa9a7340c4619c180a32801eb04b16ea3f011647d77c05b66193807e44e73b114b1d7e3829b27f0fc29fe5091404012717b03437a33f023c88bbb031fda0be20354fbed602f771f6e8108b48cf80ee103e6e0460d9b26052752056026608da5c0bda4006e1a08b2d15034a8c44f004eacbe0831f5af36603352955f007095eb08572bc3ab815c8540ba04d51f99105122930d80804bf1740c59bb5b400652e4ff002559bbf08efc8c68c259e572380ac44d8d60c2a780b80654344540117dd797a19f0ba005053b318c406b503422c008541f1e17c6a3aec0d553305902b2805338116dc13161a9e734020116936bd81cd4026b055942d8fa0ac242c0b0c2a766b8029b13a67820d25b01605b91d48c02919066d86a893843c0386598ce0a04899be0066273db02b102c0ac24964eaa201572815103ea7fc10825532e4dc0e4a1686a0920cfd6901241c3d9851ec8e2f413a543b1e12cd288d900e71a1d98aa31a30f414049dc06027929473003a94c6b00dc49c1441245ad8980aa632c7a000288b228034c8f5dc1514c28900aa62187d0d2a42c0286342a894402463b39a014b2416501e87b95681663b4a5c34d40f2e401282a3ad0d28062cd846a24fe10118d06d2c0a9c13c39022e90c208220a3ba8c11b9b31fa028b26496053c2c85881d5bab8140bea0e398067301dc301e98eeab84c7045e8814511c89e00d233fa701bb61f9a0e87241228298e3a81e07eaf489303ba6c325020c05bbcc2e7e038cc09f29e0060ac268971014bc3371407ee2db4a0810f007c02a587acc007e45b780045a481620634d4ab605361447d046ec921f80f8475e1608a8de44b09519184f824cafb54813b8ff33003610624804ef436ba8162c550b8018a4880e07a2e1dec052007eb2820a826bac12099e86207a8a52b900b73e7c2869801a3dc03e2263e60a6e29c1d0150171cc04e0c6958c666a342f011332306c0482315390025c8a27828b63708809a2a3918144f6dc2d00d94457640aad3a66c195c989cf0512212b5828c9374cc0eb429e380a6026840043f2575d02729857202e14096580522d2ed709738ea8381c63da5b033688a3ee0922c20d804fc4420482448279dc04e134ec0097cafc8d00ec8f47e028c98f14c214c9af1e052b14426048f5e6928089b93b500eedeb9340774ef95504416d64980fdc6b19403e63f88606630746e01118f6578066c783d8121cbfcb41a107389d03f44935580b54780c42af221824070afc4a6044b6ac598115a1ad582a7d68e120a2e55807027e6d75a826a9d3688232970e68072c972d8004b8f61280b641d85c08822d93a0940af91a03b07986082413080940bda13816199c9c82401398b6a905842d0b8012d41bc3801031cc6704fd3840e80754710680ed803dfe09aa6759e04b13dae70100b9ba6c13a4cfa9e06c6a5ecd127140fa0805d2becd40c2e0913203f7069d60ce337c9a80244525bc138d01164093aad0de016b8c63a80e54582d41269628f6008119ccd01788be5986759e11c412fd2b9fa075025efc029f8641682522a42c80c251fe0e157b07509022661d7700c0a74cf0074e290a202e316c5f00c5671780242ad41b8471a1335203d4ab31d036971eeb81de34e77810e5981b4019efbe3d048958e2780481a1da02ee09ddbc06eef3c7408e967b7281eb80bb5092593729606eadc1f104bc18ae601bf3c629405ca261be19be70471015313fb682780004040a6001e8e01e451769013e413a700bfc385202dbcd8dd41938411f4018e6f75082718274b4008605be61792602be04052414f803da0fd3432144943c0158ffa0404a54ac56823b2b730c0dc1d9a1209a46f02d04b84442a0207aa082853282d2f2335e6d34b1498334e005403719a80c812e5ae05782233300648905e827484f0dc10dd801e829905712b01927991601b1873bd432a50c99e01950f8ca00e43afa4043b2bfc30119c8444009ac04ceb04b0226c204e9bb58dc1328ac1aa09a21410903997008b84fc4055e4013e05b740818be17104da0c235019ebb644407321413607b4d688204ca2d00f82352a1254014611ab609b01084a042460a5a807ec3330812d0d91bc10e30558908e885e7701f99c79b403fa1994a06e02bee109e58422d826889e140118542a3017b4c7d72048a3d8ae86559c631802c619896089a04a320bc06c2488488bae91412a4ef898088ea3d5d00445298680f807fd040d91d08ae018ce925400dd7eae4022821172011fd2992808fe7558003da64aa182650510d4119c01406007c3434f00c58467e02480036c450697e90a06083c6ff048b19eda0124bff33c42e9e443208fc519ba11b482e6801acba00f005392762c04aafc1210caf3124280ef02acf012f86f070095e5c03c02377ec7e0950bbb624094099e421530ef987048241a7480214105181284c19de00190907a02f20d580007dc211600bcd6950205f4ef8c503bb69e0d024f18c3a007c5f929e097231c6b043a02b15808141e0ac12e82601a1666e01660487218c402481834c4263d53dcc0778c596a02427acb00483c180c4229a06a30017105ca70cb01520485ac3476785190d1b24034a89b07035b2ad5d8e3f1fc13007cdfe0a0493c5742d030c7504600c4c0721c24ed2060c17e4b7130048c334618221a821ec4dcd55c5e08f065d3b0469042db003e3b28180151ed36a080ea098f0ace64519804a40d1b40e0591b0e076ca7def03ee588ab825088a15811e047af60234a2ee60b8d69c1a824e0b505c100d621b81868189ff
private def patch82 := 0x26eb6841408c4f47721b28308be0ca067905028eafc2d027aa68008092691eb605930c81d023b91dc0c0a55027400291289e604be6fa5980fdbd8bd42fa1b9d1409de6f66712667b56d8019cbd5ec1525309962aa4900b318ab9a0020a78a648240549c9e4a02ab2e8e903958805c02b18da4bc15ac9014c148b14e09055d0a28e0176197dec03e25a1120a70820f5026d6ab8884d1397c1013258f0be28e4e18bb054d2fc2b80394548d0020648af619d86ea0a00b195000827f9677d812e5908ce03c71261105500725a814c4750d40bc606c0215551b0820307878a60035c9c0382ff523594342c33f910bf47a8000112c5a66810d9474f40a447842e017141bc085a5ae7b880dce0c85402da66b8d024d8da2d01104694640f64e75da1a4e4e80e0cc500916004a04fe54022234abe0806e787d189873365028f0a105433251a2d2083ada12504892032b842245a5ac0d59f89e605b30a03905130ba03825ca4158c4701d5d10028acbaf50ae15b76a82770b94f40d21ed25a04c90c801009b8b41981e7b416f42b15f3334099876cef110e8a437067218005811cd55a200804ced2a19c7838bc810dbe17d05314cca48093a7918210f2828df007baefbd829e1fc29001128533a0c595626f01219e1c7428bc3d678099e0248a02d57ca320a2084090012989ca7e024e8972204ae2fc4d0026bb88b029fcfedfc09203159704b30e28a89933b3140003a0c1d22388f8592044d4fa6a82588ce01424520b0f003c66871d0c86174c206530e41702d39c204a18441fa29037e48b3100af971c9424296ad94054acaa3b04823246d05613737100ec586a8208948c516
private def patch86 := 0x449a738361231390c804b23f5610c574e90cc3279de17a010eb4ba2053a02321017d86cec026425db5c0ad67516c044d8005a8253b9f49c08b21d5340ac29809503de88c5d88e34d70480731aeeb20b2e35c2700dd9012a003b9eff301151fc8a21b300443a00ed9b6768657192b3c0bae184ba07a4b830605940345781d645d1440ce64585209b2d413c03e45bb7e002c4df224164c4985816eeae73b02cd79f6a824b802bc40b2daa65818c4ea9b404427fc0d05054748c411f585cba0a7c16a1c048e6411982b61625c00dec03f060556df31a00399ae6880ebab7e3c07a1f65d20a6eabc8f0b760b9c10102c25a9800fe68222026d03ad60c8065b168461a4eec410fd3adbc076f001ef00b89a62482c10fe0744345966d62902dc1b905262e908859ac7823407fa5d92408de642ea057231a33800d4cd21445c255b0c114a97fa605790dc70011a45a8bc0ae1ace3003849679a146e77622829798678c33bd6bafc070487b4a04500c58480fc4b22c4327442d9609628d27402519446d8671b183880835f05a213c811bbb01e12e1d90009cc32480476552dc2aca5c0ad025603dd70058cc30c4882e5419e030d2e04e045f5ff27822f900bbc111dd3aee042727d13056b132630193113df4117815de60876f1d13024f93e1380c0382c840cf423ef404fed5f170c2b46d700210211bc0153cef8be0ab84d4f1033f89e93827c2e210c0f95efb3413acd1f3609930f5dc0297a531480f9990532083ef843002fa8e003060099ac48012e5b89608f6e18c701f19442985c031db5012cd43c3600a2fc2c703158a0a3824c3146d81411579002a7a7f01a09e892e800122c911e032f197100019f23d9713858566f8887c5f8640aed1fec60982c886b04625f71301d841a0601514d80b804291e581054331e7184c4c697a80f7ccb632011b0fe5503da792d7828c23c45c139d5ea1c0168e0f10045273a1d80c6be6ac4306d5f52409fc961560d28430148833c767300f3030e581aa21086e02038faa402951cd44413f1449a60208d132d04a466a260138bf699c11d5b29cc0a3c22daf01e32efc986a583915c0945e0d50393e1628b01df6379602710298b4063e0fcae20ab24d0f217d59baa01db3f34240b3467eea09de9496202a38ce4181fa3bd52c077e419d80a72189170b7165d560231b7115814191b9da117f254a1042e7346f01e53ec00c0e41cfc380a4002d7f03de5bf49028984768c033a4814a0038f8aa60339860038429c686d4131519baa248cceafe0b8629d95823eb43034143cfa9b029f44a9c100221b9cd80b4987e28308cfcd6401b71bd7b053311e060a4d9bf910123d8f8de08a6d9c6b052a2441b029686c2a813dce6ad003951b509033e83e11823ba868300d30d2e5a2814512da04b352eb586929002983458b11d811c2fba7b00ac902138a898a75101424992a204b715cc301298e68480b626dd640da5d83de15a4fd9e905260280281d632198c1135ad89a096a5162004622d14106662862f403663d85409ce7356e151e1be1201c439b7940611bcdaa078c842d202de75d240200a6fa10077a320b20a362cc2c00158ee1e89f5318884007ddc54c01c51b0e9046c6422f85d9afa9a8066e311b406c8fd41b1a897732a8245ad04901389071980792ecc89050e1ac4d0121a7fcac14444684c19b01b9c304be2ceed8020382b2806122b2300998299d802ab76521818e259bec229a1db6803471702a0cff2984f81d78c1bd800b97a63608de81a1f042760cdb89fea07a5c274552650197c7519802ec8301181a127cb7034107f8ce128f15cfe03c67229f02838171bc05e62d8880916a2d6c03dc72c380243acc30006c9036a01868d009c00f06457c825b0f97781035b288004d4e666204c6428768e20b2a11411c563a520638e660304496168202233201c4332cf720a0728eb50f0241261a9022f1db8ac13150d94a09e44843a11ea87c628144be673406da033c20712ef42004ea258658095c2968033b09591a094a944fe01a783ecb803ec530d02722208e20846cdc9304e62a02901d2b765f0212e280ac1858afdc504b41b2dc8080bfd800088205b1e052f05c170cb74541000d1bc292410dd8c9001157021ea04356362a88edc362b011fd540d008d4af4e9022e6cd4581b8bbb0900df9d695c09c63dc4300f95478c82362a145c0a911c60a03943175504a647e1a818e992c041330d68220200c3ee703fc654a1866f815304111c7fc9e00d2e5e8108c08843b0c1a44313010d9830140510ea210012258b81824d03873c10f57a8c00708e7c800b47772758043c2755c0e0429dc201810f44804256241c81a4bb637c3318b018809b022c210aac2219182312ab298082516634099e1ccd204494aad80261958258027a11a6611df0b4cd0c295f22502432194b8051957dfa02790752d08ca84a8a026015f0cc12f4ba04809962fc4303855ef0d0138a61bb813204c13017a0d4412000d8601101993b90840429d0c9e08ee6bda702347b4d182402333b0460e1109e027d0157e02cb7c001022da981c004e61302a087e1fe32045f50e4781a139e3c4116cf2b7007a64768e022b8006d825a9322b4113151160058ab5a9700778289f0630a7d21c0ab8b1614053ef3d4c0b1971cc106042f83b40ba9744f207a2ceca403002457a8630a514540ec47dd4217f4c20c4005709fa381201d7c3044fd99d42094e11d2704b902e0881ecafd59808e9aa4b00818bc48f00f28303282409c342803b60816e08fa77ce509bc77ee880aa3a883c0c01d68501792c60fa0866824320495c0d03430855e0360002fc17204000612680923d16e428c475e2c0726c5d7b049317884023a9c33e80848c0e1a008cf51b5148d2ce4d81933804140371cac42090444529
private def patch90 := 0xb3a148c60d535246c01694af33c14882b4da0964b8e5704eb6ce2401d0272d3874c9770821b32100f30c1f84e4280a2865f880d2a478421ac88f91c00833c9e90c08450ab00a76542ce0b3c2b01f05723fc9000e9cda1840d5e409fe0a40576591c4281a3d0297a9e62c0e4a3812a1a20ac1d30bd885ec1827d2af81424a44b7c21ae2309b809549c2410187268df4071e6d0220b2e4940504307f0bb8208b18b2415f4d8a3404651fa2603fd7d6fb01024d217c2442692aa043b33c16006115bf10067a3df040f5610b5a231f17e8003e188a55829980a91c306dab52409643cedf01b68436500bc48e8b00a9c847741b302188b1952595cd8953368cc453c817d42091e516f50088471e0890a025f4000166da200a7e3f62402a984348828cb09294296253b160ae484c5b09d277190085bcd056000f4fcf941a12b8d8b02149945b027db3d1c4128c79dd012b8a17ab0c9d7547b02c584148c0de1f54da0a56af93c1cfd594e80492134f601001f13ec066b228bd103d9c23581f843a04414a02fca00a58acd490d4229b0500cac6899c505438e8e1261299ed016999c93826b0d2ad8539ce2d060876e860f037989ccb8a6c36a06c3648590861a6c12e32042481c7405f5b24b3c1301af2d81ade499840054986c600e8cc547c142941bd409ae13ab400869ba1f82a3a9402005d6679ec04f5251a500d68b9418639b9070c16289589207860376904154a18700119dff200a6052f6e00d736c28045f74cdc0121c9a6a80636563680aaa924e10151433dd00322d0e540d95badb80956db9710d3e4a6b40280a897b4215d9c6dc09c6d348904cb6da4c84531e9f102509f3df8301d18e740c4e5c95102b69ed21c0eb56662c02c32c5a408009a676816599ee7c05966904c0abc73955045b7a09002c400a274123174cb02abe6e5550d6e3ae1c02338a7c20118d545542b083f86504835c33382a808976c313df388a01d534c4a00b892b01862c82fc48121dcf26618c2f5c4f0027942f18513337d4004e6671460b0e0b444036b81513850f363ce812fda42da09f8c0d1509dc7f36a025a37f1bc28e0fc74c09864aeae0bca8608602373c80282b7a3239805ab1fd700194978968126c8b6d800266422e29da3068303e683c8a0459ca07640b9638b2a0906ea0e904570bf8702c00c221810b5ef2ba03bc4b3bf05800c22985e8876d5035e4231e608caef503056d242928a48365670042e4f3980aea5684704a3714098296a6c5182326660c0399aaf205003199a3102bf8651140f79fe34809f0c4444045f6c30180d9333d5c2d16378c40902eb064052d4d2a20074cca1641529220d60a82990180271902d506bb8f42c41598d6966070707dc8045233f7b819d45a59010ed2adba03e12e41f016e988100abb12908c149d5195003572799f00839905a02ad9984dc10d5c4c020ae847ca302219547e810a4b30fc1321aa084078ac32d60114918f902a6a2d0c814ed360181832fecab04d14cb1980ec4b91142d62163a00a729c404054f334b5027db010ac0e1c76ed20a148b1e8056717aa082b90733cc4dea18b200a140de4a02fd9021280d84ba2447358b7cf80860ca26d015103fe30127c5d84403925aa900946a9e48054b42e6401e0aebb981159c6368082cfe4b512fa8ceb7822a3bb47c2e9a1a9f837a1090be02d59141e804fcc50d413ecf4442092406ed205364aa75816639eb6814495f9760aa08243b0561110a785e84232a8121dc0a640642197870ad477d5d8198ac5cc80eca0137000132a58505622d472060cac0afc0f66042a408c8e59660c9f5492384c185cf002250b5f7c0936df85c043013b8a8526251e1414dd2e8220ad45000a094f900fa820ba41bbc078a1051606c679b58133586ce105f7820ce435c05d88202f72ccee14a334d5100e54a0554157ccf0261ade17ca5054e23abe8664342068273254a1409f8a6d8505091751b85d0c3727c15c03504600072b5590c2d7c41c066bb212f813e969a1a162ef8e6d03208cc75065a133a780f245ae8e11472f86e04cc606b8827d8c192c1450494442a2e39617049f6e61709bb1eed34155ce005009c6c04fb018996a238083cbb1a000f65f0920810fe48403bd8500d80bd4777e80c7091efa0a925556b052c436ac829ba4813442f65e0ac0984cdce21b86844be80bb4b508c0d3e1cb0411d32ec1f056a02e55022519bba8105d80d1e08f0c560f04fa5c62682af14d328005e5e0ac0998bfd69031819fc00261a399081564a61e8094e1caae05424202e8233b7762008be0f4de09968064b05274d83f0034c698940c848c6f20ad0260150bdc8201f017f46c33c2a062bbbe03e29878404f53a30a826ba35874457a5890808ee062d7050a16d118125a91db004865a0e0081ed3a4d05592e03700c1ca54541538d498e0a28a6c03016f930b901d4c24360024a5b82600d12d0bf03998527a80103e4b5c140562826174241b4c03ff7da748259a1896c472e53880074627f4e0d37192d70602285b5015582e256111ec2f5d05381d2d28ea98704ec5524bfa30031cffaac0c40784018019bc8bb414f4d427e0960d00d800a99680800d34a902435807083019aec18c500a393cb3854147c4c415745419809e8829f0029e439ba851349a04c02580777601329d78b050c17909829c218104047608d3a11052cc5c0cca1d73b0251b5712014e10a83609dab6cb6018e571b7818bc534a0123db09f618f2a0a6a00fa9489384614ae30415400d2741958d280d054633c76829ba121780e14b769618c21bedf0b9b7870e861c3b346c21183577205e8fc650089295c568298a2510c14ecfd85c29e4ac12700fd95c0f8aa906f46414d8c0ac200da97b8d13038c825023439410834792c95c11a06dba70c330a97e8678aae4a0254a482ec07de75f08037084aa480ffb7cc10151805aac03f8f2ec505561d44400d34a11940ca55564a0aa618cee02d67eb29025e052a0401e8b1f5a024c813982301127bc8072c9d4c8154c321c003d72641c00858dcf9814ac7c0b015409a8322a6a5c54f098966d9a84f3c726a002a20d50e0a9e3f4c1053733091824225e9800921436c4004d2a4890b9d62d5d00f11a0e5c06e64c18223bb2292f02818f26a02a41661c80ef5b34c007dafb44f0d540a815010682de7c114d943f207e0fa46c00e63d3cc8280a4558c134c90c9807ea5770c043d75833029b1554ec06b62940c10d1288c102289142a8441ca03641189b6280006b191fa02ed77142003141a9f813c02ec4a0a82594b2007f47bc502941a95103328974a624e71f02e04422496e81b82f8b6c0c1e2a8340a10974ef023b78958044748f5600c0e02c0a25e51649e045d3fd508253b213ec06064c8f4086687abb013a8851900cac9813414acf098e0097261170aa364d84811747e3ec15108818a2a4882c86050d49a6d801610cea409b9ed5100083284441a0a225cb0179b8baa014fca89581a0c9c44605491aa358248348264044e452a60342f86a90d0e4965c022a34b69c5174a0d7e12d8d23220d3832c3081f318dc1c083636aee018f2783b02088fa8d826a9798a814fc4fa101a541d18004d75aa4681a040a6c8115d1ed140003270ac042d6bce68a4fb321180c4e01bdc0a706186000ac0a7d482a190a0c823a64d87e1682e3e7704f84fa5e02732ae23c1411291b6020326414027c898cd028088a7a813185d4a029e4a1cc101ca061cd828e9cf458146905158175a83b0805430305180144815d4296dee500000d0d642019491861825cb020f80e285b67614991a13b04a8562de80dbc3f838075a440d60717038c502be890ad028e1425dc10d5ce906179024b1f049c65616869e1250b04f4dd139c003523d0d0197892fe0297193278058d6be9c17030580900210b3d280b88c9e7406c1b55fe06b0c96bb153d20614028515d69814510d8d60a201edb804f25024b06138dab90260da86240075258720d3e1b400810a863e404035e0d9619d0989490add7693b862937e14c34e46b188074676312051a2c8ad8148c650ec1488d31d602aa3239c0325259aa0563810dc814e44a998097e5863b04b95ea1581ab42518c01424a0c20946c3cc8003f49bbc81f0bd820402223caf236b848f4202478e61700d0c497b407963c2081a682e4eb02708d43188ed46a5980cd10be5e0552be30d152238616825e04d94033804dc2a1376fde75005492052025a17f8fc085a1f3ba1966b513413fd7746d027da324380e560182002b52282c043e0cf6701eb35c88c534cca4061a0870567005d5b1a6818c42f40006023d24a037919d7402d260f7b80e048106c0dae0521e05d911c310b110bfad8601bba0d023ce064d0028d2246100bb91c0a85649e3d4c0d9dd743203632042a02f563d6e861c2e38ac14b0a9892498ab24a803053b3a2011c4555ac12ccc446a29c6411fa0d301fa400071c6d610297c0f6fc0a247bc33017785114807ec2e8ac139cffb1c253420f730c6e634ba00ab40e95c29455be66079884ee40303830c18650b0605c13b9328d20a544e8160c915fe95805543786400163aab80011228340cc144ee781abc1805c0fedb2ba811f0a9356012790a1d024a30c33c3494879c4388e94a6d013363d918600b477dc33811baba137717d750b6c5a36680c2b14c88113da8a5826450515400ae8eaa50a0e98ab1c0645e8530059a08765050b3e80c01d73e71f80ed1e1ad808948da73151236e62021cb7e0340cf1e7be815cd0619403b27b47e01748f9d680dbddb3e00a180b185034b6cb3a829385b3a0033e4286a090247a79039c798bd096540677014b05800e082ce60a904d54e68b005297de2c146c3d26a07dcee81802bf830d900854774442aca250e0111e7af7d0d1c1ac8c063633d24833c40fb9603131e41d0ca91272580204754b406723b82a09b29e4b4015e235c5054a42966c663a3c0101820db58001418f06a80dcbe69c01450712740580c52e508437256c0277a4113c13f4f59e0018d2003609ba2e5be827da0e25007ea3583a09a2595eb04127285180f8c6a2540756339ec055ea0b2602068d01580ae44274c0bb6179a0019b1f84102d05f176002ec714b4253201ca00a205d0da0047880f4081fc7a31c05204ef1609b0994d30c7e0413c02562ce28805423b8302394f826c045d17f4b026ea5137403d23b97609ba3b5db007243bb7008c4781540e2d425a004deb870c017d8e2468072c791a82cfdda40802b31c4b90451642b5066a24948c0e7892e1a09de804f700f08f02601dbae1a0c25163a0b605d8803310c5a61eba0679a120602775d354611c31ccd203e815575003fc7820813254602817484af08008a6cd768187c210ec09a61532a01628176f050e2f80a81eb8dabc410b5b80bc01931b8fc04cd258f3066a26911c13c425b4004271742101be383b5827e88b5c00e49cfb8609342ee45049317f27064da167bc13094880c18e83e66f04d13cac5820cb3a69c146832026099e06dee025a8965a8236b210500fe5ca95e09807d5ad085e7c13c027c9804980f7dd685419301be47008f0bfc4092b44e04407762c1fa119f1755608b68e04d025a0908640f4d674da09d28543303037c2e382073157a800be08c5800031c08e02ae255a9096cc2a09c2fe9b82b8025903e2400928aeb5809bc6b1a01059843d608f6a79af0129313ba826ca1d3f008de251a40a1c278c2202e8231304b4c62320088222a3a05d8b8ed904cb4c22f826f90a68c13b0a3ac805f6ea22a023189c16097529dbe011fc054b6167900411115677347847a4672f80baca467a09889b07b03ea3cd5a80c345e3140735a55ba09e67242203f471e3981bf3df038064c176f2015517d190b943997604ba179dbc0bedce46807b0e902a0cde4321e02349c09182d4df796a042cc3af30b716bf1581be800c40041633000022cb172b04c24cc378255a9e0bc143029068243ae628b047d433008626a768440a22189a812aaec29104be32ade82821220440da1f20fa076c056f30149275b982661fb5040a2df0bfe201649379050a02021012b9dcd1807161eac60058a7b3a09d8852d306828a42b426662a1be15603ef4a049856a560259a0164c042e3090e09809841702574299d010cc4817c13f0a588a09e465c52047d59a878153c203f8114582a6405dec7aa702dd82e4b007916bdbc23d90f6ac03a71151404e605ab901fa34f60c533d1291e098c329c800a67055e089f40883c2fe5bd8e401e8c8afa004f15dbc81af32c97c05c2291d025344bb4808848c205867c02b42c34084787816f4e9d860ce41bcaf811f23ccc412614e1bc09f04e82701e37832d80a0c5911403360243003cb1283500968ba410423890ddc305d93af405c6e7a2700cd0e7bb023030503407d52d66407d4dfcaa00e710bba8a7f8111c40d15f410e00069374904fc04e56806ca4ed1c335c802f4001a08f76007a6c766814ec0d53c13241ab64078ce3cf60ce312ca98070c59014133105942077aa068504b24c60780de019da0701172bec177cb7e4804d3014c7826d9d40a00a860f90c045909d4100c57b12a01c2bbf2d8002e2d02209269ed2e04a619af986539f86380f75bd9e008caaa581025b7432b85b03d6030096ddec6209743d1c10c14592fb866803264413bc9f078146ee3676046c5c04e80c5bfa81412f8faa5a07f8c0dd400ae86ebf0064c4848c1374dc01200a3021ff08708aa2b0a32ae917012594904808a204e6604ae4648601feb630d810c98e1f009808841f04595ea49800abf886413b0311ce09e42584104ba15cdb057fbc36b40ba6008140616fbcc8026781caa05b63a856c53a88f8c40916829af040d68a6e027282b4404ef8ca58020bcd3acf00f24f797853b124d04337cbf84a06baee53109d8239ac046c067dac026a1d2a806baba679043e61c628183b738b85001a520226064ab1d04dd05a998a720b73d00775df48801d90f92a04e329a2485ad39c64c60362784601531383b140263ebe8525ab7bd408b984da402e311417017d7db0581671e2c5013ac598d0044a12751028880a9e002343c4dc0f91b683011ecc92e1008088c6d0085c0579401c9dcccc09ac0213f04b344a3a85b8b8f60c0ac1fca66037aa3f1604ea0081b81d039d16412f88aafa01b911c85025081aa280fabf27580a342ae7827fccfd000c4b5a896808743f37809cdb44e219b84e07402e27da7f0611aa67642a2dcb46605a0ff43401538746d01f7b5a084105d842aa221d035c3095b7273e866c82b42c122540902097e704e702888220a01c83477600ad8cb63c095e2cda804d62a240866c0f43700cd057e0e06f6e84f702d207f938259a0126c2bf9f40c809bc2f0890c753e8e1814a4072b02e19bcaec02b50d0e102cd772e081ef3236382c19f103001471002e00416f54b81ef929a8851f54509e09ae128d2021e7baec804a1ebd0c250db154409a64d43403273437982648754c80935ef37a19b80701e0b737485d80ea189d0011e0e4b8a13eb06d02042c48102024ca4011802e0fae7e09925b48201542e7a58223828924101c2bd10005709d4e02c50dd918227a8a5dc0dc5d291809ae1848b034a44162826c0381b40916069d80756086c704ba3486581c0b913c4061dbc5040814c9c91012e6855b023a00481811993e25e03109d3130ab17ee1180e8086d280e0d8542e054cd5e5611b784a5780f7c183bc12744eb5843a5078d504ce1ea35019f9cdb641050e6c9034caf41b902ca7d8240525a77bd4208079ea80124e1e7b030e5535180ab167d18132c8685218b2a5911045c51e8a0134997c80029ddd47a0431011350a4d1959a04484302fc2e0c0bdaa11b8a7b0904ac3188c88d2c251b4043de045c081443e7103487624a00acc194f402ad22e4a00eae5a680bd500f51023aa54440070140e060584e91cd316e7eed7816a3e306c11e84b3ce0808c68b80ccc12e1b026681a11c201a1223a099825c0904cd076180049c2d2e412fc871a8042cab2e4026c7f85b812a3fc3d431a9371e600db0b88f03f24d70b8a6581b08010ed631d004e8e1e230a677fe3d0237a0c5f0331872878047ac26a900ad6c34a012fc010c82841ffa6205645b70e0c7c426a00d950c8bcc00fcdae7a082cb9527025864b46046b14cd183298e602004c6f9d4803274fb50910cb9b8902bc956544096c5c42a00f381ab481bc1f0aa05044a1cb0061004b00031a1a17b81753d31c430c56b9560270e2a6104b40849500a42fdb3c24511ee3a07c4cd0a704b62b64304fe3de6a42459f8374092e7e815111b84a018156059c60004da4d4408c28a96d03b85aaf98131b758d00b65e0a62069816ee104300b31f821aabd39c9284dc930096e278eb04b400e83863c81373c12fc228ea0364f01f7005884a0581fa22f88c25e605a460724d7d1302f178a53863691274828ddfe92c07f2c540704bd0fc288a5e8011bc00a6120940582e85a909dd816510031b21adc046e0f0a605b8f347004ad0308a81d40d0aa010b0afc480608e815301da7c8c6025c8b8094012e108de26b6e20db038a46d3b801f155cf40521f435618f28cc4704354d0bf817917abb0034df5b5c046efd4bd04b50b44f82302314dc12cc0c17603b10243d024e77ad68090988cc84d558441a07e07be3804a422e7e01c436830c12c08408803e8f7982028a5475c80d91dbc6c32100ab3408b09d83a13557105e86530b6424837e01a9e0666df95c09aa81830806f38b9380c8dc6a88092e22957028827b860a408a56640aa9eb10401610114b01784e37c819e2c19601148d7b7e12b6fa98e0b592c75f803ec1a16c30b93b2ce05c09c6af03176151989efaa573c12c825836193067c5f0273714f901463de02012c40709e07b0c8c60044b4ee6708d90c8cc0314d0b2ce0038f01fd02f85eb2981ab3466800849fb128069ada9510a2f0e990821baa40c810a55c8ba02650400a01df5156f82082c442c0771ff0f407a647a7300e17a2e881871fdaf40c41b2b6200a904c8c01f734b8a0148a2ab6807bdf91dc08f280464004582443008dc053e8237dd9410054ac266402cb2837901093c764c00cd1ae1a020eff13604434d27e098eb9e0f8319d0b9ca095013463045c084e98145bc84340765ecae802d901c3100d01db9a824a9512d44e2043d500440e45f700c481c04013f3a168c322ccf0f018e26914404462d2e880ab11ccb00bc5d29c6294a0b41109f3764e40115bad6e42c8d5fcaa0204aa2de012e80a5481a5998abc0af1e00ca0682de8e714833703a01d8b0e5302851f60b804bceb99103015d922024003b5a05144fc2b60838899b603406bab081eeab764023e60403c14aef6c7d007b583698169b188cc077df2a2808d482c0102a312b7e82069b88100e706ed2005aab067400c56953a81f59ab8b80f69810e40026f7194
private def patch94 := 0x201a30cc80c694eede070f0be01059d1844502bea051782ee03aef40ada72d73055b160fd81d54594940aed5f6f00930e41940cfa3513f14854729b4347944b94056f2c881055b05ef881fd9bbd102c5da8e3a0542f22ee084d271ed825937d5641634ab858072c35b7d00044dbda89fcbe77d00dfa349fc105f3841511cb9a44180204b076c3191c23fc0a769cd6a042f81e2082898cb9a403e26d1701010e9f3803672f9c000ac4d629815485dbdc02cc27bd601546dba881484ac3a412b5b1b1e048611bc400927fb7886b81854fc02466a9dc09d0ca94003dc7512f82c38d52c054316a2c81b1803c320cbe6fc0085c04632c015a8922f00498f62e401ed98a0f01c544e4fc3571069fc0574d372b029f5a5b282c01002840695d064404132d5081375383b400eecbb3dc35847631809783c2b8100b2f9e486a12701c84649e0e120a6e0ce09004a9907b82a499a6781119e92441afa1a8a0021496a4a821e3e820c0ea20bb5825cc0939c0a308faee01b1bb0a4c10d5f399e1ab60f592134c8d40d82772078d430bdf782c01ab31c4705761e015042f289e6003b56070e00ff31c0a01149880106203d73400d0a2ba7c0968d84b3018b6eb980288ab83d8008e05d880ae42b8a405670f68c85ffb9d8480bdc99f1202492e4d700687199381c944106c04aa3b41c0046d8b3f0c1a7c882826f30446c12e5a810a170c44f5e046176250002ec9b69c0311e4dee05b06f381007a1b3e080cbb71ca01598299c60667180ad03bd6b74782772b35f415a80f0d20687160ae056520c0d819ac5f13010cddb2b606211ac350b108c285015e47d33c3514d2a5214eeff28303c082e72018cc6616c0fc89ae4a095a02ea30c3e6f8e58172c70354067a558141ab04d4cd087595c7e8aa79a522012ac5e5400ab8384d504a76ae10809acaf17c55800092405931e07001574bfc5013f296d70117c1bdc207ec31f2200dd95e36022bb367ec0aee2bb2208bee6c9904fa55a7585df828cec14b05c36a1525131ce10bb9545b00d440ba2c2c25ca5501a1e045fd042e77e528253930a2c137d4db080194e8afc053d3764f8264b0c14009544ff2e041b22cf304f4448db865925687c34493485c09f6a0d1905500366281c5363a1814f461a9614ef1f08f04fb54022828290f7c829cc9f712014d29031034c6dd4e0485c895a800a24d9f601d92296412461d7c8804dc647b814d0dd0ba269244f5513558663085fcb59888203a4f1021a66660c50407081820199ac6c10082e4099c2a18199d50c305a12f02909675700535b1e1e0a0a8fcf213a64e37700d6c8b24c4a49fbc8c0948bcd5805430462c824823f8f40d8c4de9209c29fd42052530e8580c84029c813a8ee37e00552508004437162200fdc3083c51282ad920a3a51d5204a83c71b827882d7e01460f614609f4549c613ee4e15d0077ae1d200a99bad7c0a306093401bb8e49c828e9c618c040e46070031d0be1d015f8b6dc827b9e45b813310f3880054c333405340be040041c3986013dd268001500b9f1602138ce88862b2fc764082dc3d940216883750bf91ef771083485008132016c50086ee006414b1516c6810346f12c2aa9d3d0019c46d9b3006b902640192b8699c0fa9de80404e10adb403f07645a8007c7748405962bb3608becb94003fb27b70015942e5841374753cc0744f907001248f05b80d545e544053dfa4cc00c11fc0404282f95a82182a691027b095ef61098a1b5700066c37b0269a722e44b49e9c4000f6f6e8900cc8f40181c69ebbec0f29db21c16b08530801f25dd8c8a8718507830a5ba8f401850e5e700868beb58a3ab034840ad1d24ce1a104852202fd4e1868214810af43244dac5a08cacc05d02238a6750645af91843418bf19e0972809ba04f92c6a1021aac783c027e1142402442a3850ceb130d28a6c25216453c0e3a182660fe93800dc8da658179bd87a012656c00c00644b78102dc48b8e06323221ac049e2333217c8e2d310a9b6f9458167c272900f9d83c42036f170900467630040156a46c8c021db5db2195a4220a048e3ecfe004246438800c62ea3c00203db7c02df8364c82548a9840058a2e9340a044481c08028c645009bc583a00fb5bda0609c8764870be453533024b0828a02bf9d94020842d588d02eb7bed8843c40d84412e93304c04d70d84f02ad2eb9f028200c0f80ee1cb26808f6a4182137e64127805d0b3dd80b517ad8a2604b96bc047759c7804bc8c5db40340436e8028f02df904fd0fa1405d3b716b411817d922025b1581902fc8082c81f737a15011816da62005d0f96e03355975601b189ec20120c5dc52038af1e4b035c6492a80613f5884216a222820078f963c025c09ba7812abcf83c33a8988c80449011af003b8a60201e11b9adc2956109c4032b0dd170087860bd81ed068afc130063b220666f68a612d471f100133bc38244d39e594e19c826cca011788e10807341370c0ca1ed97603eaebe4701fb40f98806fc364cc07f1feb66009f11879036e736a6827186724411ed5081c239ce0e7b0241808b205bcbac22c12c4d2a9c0248fe5e7042448d0c021f2dd4980c11f28820904a2059016c7eaf18e18ade53831c154868090e9e05e017b86c2b80c6c234c805718d5a60800c99141b9c6c4ba0261977328070129e3214f4f25c40c065a6d61d5b3f12e80e4472d9c0276cc2bf0427029320108311ae03108bd45206f4e648100754ad92024c1f148048a965db007165f2c0015258b7a80d4103d1c042e180ee052aecdd20c423370c00f7bf760407b50463c1526fb4f704b432a46865a0855181004694ee08d69fc5104b4302478105bf35a80e0da9b0809880389603427560f01dc33a53804154060e00b4dc27e007084e1a865c12404806620c8200544f940103d067c0401679f4b9811d4a236809108386a20a18441400bbc1708403c9d8c4619304614f045d4ec1680589d0cb40fbd2dc08095a48c8f0ca627c6180d6c0b1ec120d018b219442fd183af07529702590a5074073e030c21586b368b149524897020e1348bc69a9f01b6041afec3303ce0774282401ff09011213f1800006f0df9049b2cc5a01423c453c06c9f8a7e19523608303cb3c52981d134f078119407b96138a6a31a017d45783811bbe043408e1f0216155ef04fa02b752f520161bc50400a019fc82057ced91b02697be3e021fa793780b108e5ec07c888e18044e41cb3008e334a3c4b4d78cc008040ba4d08bc5896b01c6a838bc11a870b32368827ec601fa7da5182331d44bc512c503be09382349301a85676381cf093a440dd50bcde010efd92c
private def patch98 := 0x10f28f138026db7d08896801105809a471aaa040e6036d01c61bcdc41275da11444ad2ec42025e5f7b302b99784340b964c0ce0276757bf03388291c8662896acc115137d921aa889cb00c674e759846ba7be7c04eddae260ab01699d00758036b868a2b73d8053e5d1fe0290e072f04dd6503885a1bbea1864ea58a5810bd300a002e18f47086b00324cc0f3108e40024123dc0051450e8c820db897e82418fd74a03de857930a728cedb02af91e20411a441dbc09f056a25048e672c4882b4b11d000c803f7205929475c032a7334b046bbebafc1548888dc131f2808203365938901e1000cd4042c7cf5a04191b197040f79c43865e0f899c10edcaa3e05c4843521488640b1052ec238544ff5daa8e01c31f56d050d39caa068e08a608052975e8409ee95ca005311d219825cadd0d41129aca6c2830e681f04f53fa908193b48a6c14a03d03a3a4c2d85304764b30f8070c7d034147c7a8fe02791dc7f03564fd76041dc5b62c057a32a3e048e99338032b8200f026ea1143c12f92ca7a091c2864d04fd3600800f245a0580eddd0aa2108f1ac0f010d8ce3404d7c5b0fc0b7c14e8a01c4f925b05080825581c0282ae00b760a974226f158e201c35c385023c0f990c05461734a09f02e48c00b82cbb48832431640201a1a2f2092e329f902df782e0863999381c0dbddc16a073ae1130004b85cae048a39d9cc0dfd45d0c09248d90f04273c11b02561aa44012d01bac23604467040430530ca816a9f5bd011d93c006174ed0177047607af282222b90a00c01dd19e19664b40e011f81e9002291a27480a59d73280486fa4d503a3608d4020f8c58b010796101804eaf6c6803c11dd3e818b0eeb680175f6ae2291a15527
private def patch102 := 0x3b8880c685d8bd89a865fe6232e0b281e917007e899580534905f1c057e701661a4ebf489028582f5884c2ca18141531550660a5abc81102bd96a080014407be4033953f560b220011d04ee6b60582c493b46815cd1105416e91c8ff0369821238ab6a22324160c91a840510dd73003c18ac35828c90099433053f4e800ad38c25047856f5286c80ac3380c180ef4c00e737c2203d06df55845ccd14c40792668ce06f1121a01c847880305b7319c4811dd1d59c06f71199c12f193048012a4648c416287c8263abc3e1b7158b1a41880b8b00df416281c95606e70d5ce015d161e904ba3d3c1c08925f0ec047b249ba13a6862c3062f1ebbb8137571ba2084b0109e094199c4b8aaf1975941614180fe132d32448049a7305b84a4a98e6431cca6de2100134457003c9a216022fbd029412ec3fd7809ba53e89054f2c0d382383be2c80d3e0b43a05a48d77f05075d47b00decb153835a4e287e2a24abd5801747c178027e16195c22a87379a0a10bb8a0007a4b1d385b8c5a28802aa6491600212fd27057622c2d81392e5d6c07225c17009eec1c7c0ccd1fb4b806bc6294435cc9704209e6c04e60889631b4824eaf58401069fc884028e56bbe043b7c013813349b384150816b8e07450f00c0cbc09f52841ec3ca0c0646522bc0750adf0405464422700b54b827c4d5e2428001547a7af152b4ca700a3825ca700f7936600061d0c1ed0263619a105abc570b80090aaf780908df904054618ec501e039293c13258826455baf3695145975a54011d917e8814e110112085acae4a0a4c90e9882a21dd18c046650a700aa8450ef00b43e9d1068aa7a30848f6490e6112b2b4bb000381553016b95ddf835086dac40275229920ac78e05b024436c1d450e9bc36800032457e04526e2c48e0d2ea9f802fe54130144c3439c052c42a1880d32d7d642d461d98c0996b595404567300f08e1335cb402d49b75636cc9572313c27f87b063438123411598ac0c28d2e000f054e124410024492534052e4e87c0a627406300d8904c38162c3b6a805b63eb000a7462c4e022a83b1e8143b42bf4040e2b40a0193239400ca363485016882cde01485040c00a2a8c8710bab7bcc381ba41a3700a51fd4860874346db04863e73502901f01041091d4156136b22469049265a61020b37a69806ddc7dc4028d20d2903d10438c02682cc05c000619c7412e70226d04812214901fb3cb16824524791e07eaf243810839240200c5c803f0215247956375249b2004571f15b04644418501051d78000a625001508b791c46828a1455ac02f10f6fc058914c10035a7dad500e4a66d84137d302980a147f8ef107f2c7ca80b342a8b014343833e0a36489490ca95f05a82112e88fc0d2a0aa221796f744904f04c62b81b74033fc13c92b88c08f034e8d053108e0e828091e660239e3da1c3708c1a9e00f5541aa025694f8e408b23402a17ce972b4052a00a488113c5f3f00f716450a0a502fc0400eb4d9b00123b7daf80e95dbb220a3251cc50527070080253ae018c0e35b5c6213983f3800291377aa81da8c6c244b14b86a2088802aad0d1206c9284a0c2085802960bc6209e6798f7022b8b43f0a7e9de1c81355360100a163152e02b37af110514a9acc00afa1c86c0844de4390150465af85f11bbb40146c1084008dc7a6460c845cc8d868a063348085a2328a0788ef42714646464d027b182480210638892098a91d31149658c7d80d346300405063505c12ab0361f10698450281ad2c5ae81345280ce05d4ce2a3141b34f4e80a6bf090c142065912016919c20044c6640c01e0bb010804c169e46109b1750b00cd34db6821933e3f46ed1c72f409829747004c34787c0279883508254e29a1c18388b26a02ba84a0e810bc2f588068df447003b5140260160021ba848201dde013f08e90207d6b9e2201c98a0090212a17990014e14ba00361041e404725d81c818aa9bb642ff989b9c08301eea5029d765150576c091040716219b234450ec6702d781e3100f2a38ce00e55d91820590ece090353738dd0240a785b8132c69324090094d9c0a877cae6856c40a2042e81cf21e03db0995d0cc44243d8009aafc8811f55d88203ef0499703a85773200d8a66ca409e60f84a0916a488702c44598302352895bc2884e8e720014b7309018f86098825ba161f452e4d927e01aea8f1c02f87a4b5008b3cb9142f0dbd99c097e5814f0039421a182710dd00c07de168b004f70485b0ca016ee40040c36470003a1f98e0459064f304d128e5e8445054d84527d09a2a12a10e4970bc545b3f866c84536c003a2105405caf811d03c26c2928185bc25740841f03b819ae440660ad545b7981a8b8b65400b60bb320514fe52302a08004e010842215405ba01b6408c0ac8c2045425316863613d8180b8ddbb44040307cad00db2a5a90a6903e31c091a01a54081e4da7103c16d24706162ef3a449c9cdc30062ee51ae0c1609d398227a1275c23c1feb7a088c64a1a004551f8886630d239400dd12e5c17384bebd14c6126710820b3aae0089a022160478daa5c0b9d6f41802581a822033242712408d087182031f6a701001cbd383423857cdb417a0cbd3e03826d8a2823d9856b850fd1539c098a3483a03866f67480cd41838c331c38806176e0feae04b50ce9204ce3e86d8044d2063819803ac4e0cb72a416022088f8b432f80d99c04290282a01a67810089a03a71d026a147dec029b06cd10c245ca27007bae6b6c0ac5ed9a80964261090b9c6d62a816d2e2a100625c5c9a055ceada700954e584860cae529c31f86cb60197413464045f4cc660173979bc0129055a600079060cc01716a13f81283ef22c0cb5bbaf211acd9e74038f5251d89be36a35404ba0993604a6fb41e04184b4db0168903be8207a071f40283028de034a71a0689163f3140023e0918e028294303086f30998003cc160cc025202a5609502d8ac103782c16017133488003319553e348c56311082c7fea20880b3ca3407d9f523808b6615a800e832f9480204102b431a0d72d80664e0519042414312824215d4bc1144533c207ecba0d601375437001f21e88b00de486550026ae6e190ca00144f824714f33c325c2c1ee076cc8cdd042d4fa8306470304980f6840cce17ecb49040c3a0e6fd08fe3ec1d8123c2822a29381747c
private def patch106 := 0x2e593c1201b8c5a4dc05f246392092ad218300a895e0005024087e40c3e0700809248d16c
private def patch110 := 0x4b0ca5824156d3f190035921a42153a5ba2a8637a8cb3414dd48306080cfd1db0b1b9305500f9c967fc359d181dc0986dad5a02ee8cafb065e39322c439a692920ac25fdab048474cbc04ceaa1e7c16442b99e09e2a26201cc461efb00e6cd20fc14bc60c7c05df25913047108f8786423388b80fe5f53cc29d6d30770d4a5143a89c5468084057945f4a06dd1cc4100d499c9b0289ae0504084646bdc093e45adf00b8657b98165c53868046a5638809e4746620aa5023d9802c49781c361c708f209e2cd02e04bb5232c0e88af60c0077e6205c02b53383204278062d007ab62d440ce4fb6e800da95bad02d293221854e4657e030a01d65a08ecf003303b67573582563346fc028e659b4034b19a4308a099c318686ad74380b66498461aa08b8af1c9c7240f8259b77094137d63ba800bd2b9960d6811caa818845b66415841fae609d2c7850018996693801b2ade380ebe1d834052217fa7056f2483f01e72bfbc410f1daafe058addaf9056f0846f806e4857dc2b863c22e07baa0afd04e95b6b18105c6c7e0090406f5c00d730034008176186858ac5958811ed21d340858ea9a905523aa2501d2274c642245d162808c4e7923050b4eab301cfb67a541019fa0d646071457c0d641b43b0035a5fe501051f40e82a4e5a9c0020d9402185181fde300e461813418b4a6e8003902c3a4051bc950481534cb8843a96590e503dd4118402a60214d00a8a30aee0932c61960d04504890a4f24094c51edafa7e08f0c4de3055808e2601f988bc742b56329da05011eccd016a9308680c5bb5b8003fa31bfa377ee920d053a31c77809130dd24146d2102604f3139b80d213f089804b43c9201191b12a00a626bcef054e0fc0c002b82beb413457392e033d2055e005290cbf00cd940e74147cdda9a05306ff730bba5296f8135badad801804175606dcf81e50c386eac4827190089447f244898099660235022168f8601d9ba580011104d5b2131acbb2a052e30a7b027a9027e8045a4b8d618fad3cce039f80e4a821db9b0f413611bb7e0a4c698f2034884e7e023c2938ac2c7e1b1dc0818ba26704f1204f8828f07f5f4104553d0e0964b255b01928fe7f029c01b2cc148cbb9f41a363e16508bf91c06050fa9fd181418c32f80a6241c77017490a22027b8cf75049bc266f602f260b8903733c78d0104c7313005564206c08c465e8e022a8d0698117a88d180141fe4ee196a0464714b857a8901d08e0c70449caff161a3e484ea035c7291982798dc700112c48564059ebcef403c2750c8827512c7144bde1a0dc19ba0c1f605290c61901da36a84c0d9a0380404e515870026b880ad00e8c673dc27fa2e246073ced99c0c995d470027ba142180fa58fc580065135c502978942f002cc6c5080aae2115618ec8fa27025e8ac058548aa3c7804ecd96f448c0ae1ec00f388ee2811c1abd8c120155b680868a124b037b7d66e86472e93a81149a40a2035f190de1bb77983b027b0f26001440711ee093629e4502f684655806ca45d7800a1106ce08768be6504115df0b85cf1c8bc811a010d0019f20317301f332db3822bb3421011c457cde027c71b6d147014f3701a70ddc980aa4f36783a241dc740c3a600d901a7236bdc13547db8409c68404b0d081b85a00b4c257780e01ee07e03850d19804cb41ca0018724fc04126d1fb4a0668fe0c303c37368e8011c6427813c494250035d150b1002116fbd81d8b477fc33a0062dc0892cb40803ff5fefa8182bc277405a58e5f0066a88af903027b0d5809ac4a51820b1eacd035990741a04d5082d301731eec783304cd334072af086d00e37e71a06750da4ec529c9a3dc05c0c0eb501978927404fb344b18283dcc4f211af1602108398b229027b835280027570624532512c1f03fc67eb00182bf72f00ff1ac9e800b8d9ac204df28483825f8cb6b41211509ce09448496c0ba5726870052c4e22012584d3f835ca2ab2b098c6556b02589716582ddd12d8605d8fe80204ec034118185bed0c006721c9aa00e488742092b88a15824e9636f00d255fd2413310d4c1102788a3c010142c06c0ee02059614dd0153002f24dd6d061b07d9a00b0cdfe2809902e15014da24a10812dba38b44b659ace000a30fc8700697a71781bf39f2e8075dbfcea044107c7d14bd120b182669531f0075893e8e0568f5181014b6176d00c1c2f2144cace3dce0690e458000b4872260a250ed8e403da1b06a0339094cf149f42e21840c43618030e174816025b0950e00f182cb4809dbdb7f4125d081980552fcc0702da0198a8157b439740e08d656e1694dcda204844902e82043102d001193a62607be91e3a031314f7d09a4b2b8242da4f2560131100168033b509470c6fbfd64c3290d78fa012708cad0c98350868534bf51a411194f1c000b3074e8007255d7a8168b558783274c0a06191e121920313770170833c1f2cc10645dc980272f19fb0c33584260608aee254118d3290c0676e3d14145a4f0090e5a0701f00ed191ab00964314110a397ea0c81d91dc9c411493e82a09641f44d043d5461e02458ab5d00b2519d98066cc8202001e73b1b05ba36c3680bd1d89b80604ba25902657cc0f82538b32f43088adc34009078b21026576cc88211a137342cb8ce58413aa63b1a006756171004c06ece806f1ff8400548f343100a078eee81272b0acc0af5e10ea079202e7b02966af09824290c5080f19908cc1454f84e600f43f3898170bb208c07c1d9b82093643c05045c10ee005b1b6b19809887e612072ac3d7c02707a82b01f121c834039dff9aa089a9404d
private def patch114 := 0x24099e08068d3152200a965c0d808ec4c70b1cc35ef0f8217b2da7c12b93352c09acb860b0b468d4c186be1a53f412c1c52520a84a48fa058e1fc4680fdbf8b842464df7900540f6ad3048777c0c8210c102184719b768608d4f3cc703f481eb2806921fee8106140de60afc434c303c686e5f05d5a2dcf82914f074a0a929447b0476722bb829a8b18080cb636a2a1ad250d2501057b37b81c48ffda00150b07880792bf6d903038daa1843148b7d8154ce81dc0537254620190515c5065faf56b81075f415a21dd0de7e009d61db08225bbe1241275b21440622e56b40a2e7e55002ad91e2500c1e1e358024d2b0bc045274e4a817645358c01be144ee055cedaa802d68b2a1020736d8080382530240a069ecf001c33f9c602a01483f002ee52010198cbad18053519cb088d8be1aa4123d4f428096cc38ad0cec0d30f80a5c97258544492b6e17e8ef94d149f60ca40053c9a10c06ca3fa5a039effa71037a820328962c494042fb1ca3140a285293e03867fa5281c6be947c14b04d87609b8671cd037b7f07080d380de2c491a2d1e402c51ec6a00598d2ae00b109fe2807b2311ea09a08e94c042f6e21e828f0610340e65d8b2605e306137012e493ae8159128d5813e4ed91c004f1c49d04835f44102532954a43049ac2b006ccfb82d00008da26014c4185cc04990eeb401bafee3804e938c4409d1370744009896eea092a2762504fa2401180aa1fbd5432754f01029f63a06403e87043b01a73e40e007197d5f004ab0358d045736920020bb4d26c08c5a0d6e081a096a4013636dab00c299dd5013c03c86a0475098b70cc43e02c02418b98440d251dd9c0800d24b913795d52d0407449118041cc56aa07f09ea3404c3390110097049d7412e8012d009981dcf709ee7ded90135c090a813287d97618ec9111c00d87e0e8048cc1f434065e100800658e318304410c317862d2921ec012e130001554f886d13766f06d01bcb674b8066e0883a23868a30901898220981593d617c111052c2006c44fec1046b35ac5801a3e76d40789c94340834b4c420c6b42c7a8a06aa45940961c53ee0826acd30103a8264d00bbc09064056e03920017ecaa99021d7c67f018a8d9b6c00ca050bc01f21db30
private def patch118 := 0x2b69ae6401215a9452017d35167052b04d2e026c800b10148d7b1fa030f1ae72050855ef28129cc62cc048e6da1e0758d46e304d170028828d8e89a00136709b005f52651203798cca281e5897db016584b1380832ed22600fe9a69b82bd9e30301289d71040ada81ced05960ec16000dc5ba3c0c3200d180aaa0fdf502e494804803f4c661c2e0158e7819a6da4d7028979f7502949b88780ec9c555006ae9c35d051d0892e016f49f32c14d8074600904e956b04f964c768e2a1f2bec0e8dabda401b31468e03ff117a582ba0285cc05b1ec60601fd2adc3001c952e780f24c50fc16200906234e63ebb5039285ad582bb17f2a80d263b02e09d8ca0e404f744f1602be0a83d034257e86e1b060307301bf9862781ad3d99c8241c6ef9a0604ea6cd03068fe7d06c082d11c12cd95b6e11a333467045275ac7829016286815bcb99982a1a28650009099268006dc738ec028c56f9c0afe0ec1b044a7bc338402c8883c159cdd8e608b2f389000c19923f023d3ae25415c844a020a3c5be0f0537326e381f8c172280a5c6074e037d1ce131d702a810823d3a82e812cdb58ce068b081f9041d28f8e813fa03e3c326186bf605d12106e0d5d02ab381f0c1b02407e21150e0aca460fe00f98c122804398beec05a640bdc2ae40e82502a490a91828f29f1dc070255a0e06bd051e7053e0e4e008f4cab270144d59806017c9539b0d0a4c8c5805e917ef40f85f3b2201fd22dcb02658dadb022033c8b40ace2db64301f15e4801be926b98253b5337c14dd1983e352b22491052f4428b0006c30a082e121d8d604bf2015201bd7477d00a6cae2400a31f0d2e060c2077e00a920bdb04c04a90ac241e52a2203e24dfa40495664bd020ca13b900911a46360a566cd73000e90cde01d5c025a8701871e2c18dee306301e94f5bb01993d992402685e76a0a3e56dbb05550946f025a2cd6ec145d2a1980a7470cbe00a0235d705020d3e7c24ed1071c07390683501f1910880121c860b006e1f1558008087b9001672e5cf80a9babb9c11cdb90f619fe03207006d899140229942b28007a4f96424c71f03f20a893c57020bbc321c14810399e149c40f8e12fa85acf8205bc040c2a123910e06048634904ae4690f846e49b0a80de9a951c0306aaf5f0aaa8ce2401f8841c3813894aa462a603a1420d3a2a81481faa8bad006ea451200a2a874900ccd4c2d88071c8d4202d7e128a216c501174048d6723700f3a46dac21ae2ebba2962b296601479165d8198188d2033116c16009ce8219e04986306402083ac31c12f97185604d879367043f70659063136212002a9d959c0890d3d7504b40832a829298f194129d8181e00b10ae3903ff716c580aa43d81c257e1f40603ed0c9f8031b7e0ee816a4413f42d20b2e76133eeaac001c18650081c9a6bb9c51f1902240682f89cb04085d12801fab9c5480abc15ed60a46374ee0d2624a1005e1339918069df9cce35fa643480b40031a1047d849e4c283218bb0028f1ec9b00f8479b5802bc7b3cc019e3b23a01bd200320c087420485163e9938144cc810208c04029305182cc13028f8eb26c347c3c9a422d70961002b984cb6802b43082c0ccc35e7e08a2cfd0a05131b6878a709327084892222d8052acf2d004fc3508e814585bd9c2dedf987c04cf02deb10978470c81a13f4540058de0d2c083a342c3046b2e13682640cc7e80bbe1392401cf1cc7f012c894cf86659317882d81fc86e08fab2d75050d2a0318114182d8c00d63903a08189567d04d72d6d58072c673e808aa290fc081adf0c20c43652a381c3a63b3c0dc1f11d4064efed2b043c51114826aa4603424ae3487e099e2d9d503aa5c33b8050380b2c06e627a5209b2894b000b339fb606409ea86004a61bb7208002bac80847193bf81ee3387ac13d4d581a211d1712000a37a33b008c0b0dec473a1bafa06d6bce8c047103f308122c334d013e8b48060276deebf043c67a3a800dc5b3fc0d2c3d63c19b24058d04e53b00c02103404b011817f9d609802add701b02e1b20252a960dc0c8de9b181960984f709d384ad0823627172c09a21990a09de5ec6b01da8924901913f235020406e6e800a68d34e022a87a0884a040b7e01160b74a40906aecbf043a552ef80e5c423280ec5d18521824d447401388010202422b90b45295371100212bdb0303b6706a081d7b81558122d489e004170e086014881eea849b3d192009a611146051d0351e048953e1c84a343b4980b56018e8091016a100269838610025c4b1fc126c95bae03d4fb1eb037177602013a1f8c843350b81721492e166203096c11a815f3ec54033188faa805cafdc4503397a44d017d2fca5032b424b7422f4db69f141b65e1082299938ac0578dbe96194e261c202fe7a4a801ab3c30240344826bc12330f4b30c664e2bc0a1a86d9a00dedd510c09269941e09b48603505ff28e844af4dac9ea028d0dc35009a75530004243a29c12e8b5240025e86f33035376e3601693b16f40355ab55801250b90c008a8666704972c5be812c8e88ca025f0c85201ef72128819a00dbec0a59d5bd2012b0c8c5033b704d481a53b12dc114117b78098e3c8bb016076d1a02168fc940070a0f172099a104980cc12526481bab96230024cd1e86097a0152604092313705668bec5407d99a53a066cca22609433fb96823527d284048c71e96171edf49d034674468044e2e7b8431cc44bc6092a5496a044f5444e85463ef0e8104d7c140216a09f4b00248485502578f23ec0242022ec14be37321012075716024a993474094463e480970238a20c6f4a42e009f096d0441be100a8066ee8c32009e83e2b82531731d450d02345a00e6f1a03022b7f61382298407fc323c2a2f003662cf3304a52166d025610e0980a5cfddd6089ea04500cb207a1f06342490140f7d3ebdc079ab59a7037e5a90606491a41941214cba2814b8f981d021407d9201d73430888eace7ce007021beb100332179b84659cac8811cd078d807564ce8b02387c6708126bdb3e801ba080ea042cf98fd01ef36787818e36961c267dff12400aeeedf301a77f65980283ac82c0fb57b81a08f628d7201678041481bfb4744831f45facc44eaed16502d773a9700362a9b700201fe20a0604e1537
private def patch122 := 0x35e1110ca0af87d4e004ce658ee026cb7a2ec062532f6e00ad3a48500267bb8f80544da51c088664a280b2c0290a00c63bbe902cc0f52ac14518f92617cc00766017f0d9ef05324c61a00bf1e65aa0b225c846006a9cc4d0272b6a0846dfd476a0081290f260584178b481b9c605f8341d76b2c021cee73202528f31305fe18ed3005ce6f850098adb55b04414eb7981ca45f4cc050a3f4ac1b3031c920152581cf8162022ee470ca0a8aa0a448c6060aa068fa2813b48e76c14103051804d5300aa057237ea38271b651b4363caa10a1800f5a1304c72f55e8e903011a01069b7cf4114338c5f059615c4e02603257b412708bdda19f0cd8f40974950f28183c953e80eee04c041465281bc04bc6f69a029d2b833826ce6a1280a46a41a611a29ac398111074f300fdddc4841b0c584d414c917b6282ca865008164c3e12c07071b4640274685a5017dc9049804ae4a43410fd3787e015d948f402378b3c381085edb8c114b2b1e00d812c67384f74cc16003c26d8f009a046ab405694205c0175072ea80a52590b6096ce34a20a0684159016ac7d6b0348561a7e00ac763c903f48566b82363da018156c243aa141331c2f04ba4fd370005cd43e8112d6f55601ff3604f024e33bda800bb99cf008c41c78a096497e8303e15cd78018049416815a8d8264072293b4b11e19920388214bf614557ceaa9e04592f898048f7624b82941278c013b59e118040d1c62d0356091c5803ecc15d025d81dfa403a31566b208b960de81e0329b7007ba6307015fd234e404607ba2081ac4750bc13fce5c9c10ed0aabd019d1fbe6028bade3dc0240a87a01a06aeda503378fe370d7ac90324219231cdc094ee44b3049575019801ac9a7ec16140698e194eda1761ae692c38866e34f18010c9c8c2c0918ebc64030f84b1e8109cb24b8012659b4c051f261520c9b49f4d013cc369a013b922c6207dcf71f1023d97030828387199c0be108f021a56ac4be151a452f30ec303f0c816180605202fa263cd02279741a8009c9d7a80e622a0de0986b9200058403842828b9ee82406d26196e08a865eff03478e8350192c7448055e8631fe099481e79020d9725c8684a2781c3541230a2090eeb08c1b9977338065db60464157404b48051efc6b20d810965186bd8cb39408e621cc00206113d005103b10e01cf44d264096d46f020afe1c4b705732a26f88eccaa5b014297b08e1ada6c00a01fa96e6e81bb45a340215236c9a06b71317c009699c0181f3bf16dc0451d4e400ad41e15e03104f1af827e21088c2f2d41e2a28f8e9cfe0a7f94c10823634f8240206641c63868e99d90a6c9521202a5a34328155d0a82811892fd2e02499526e815cc8751815c0aa988197c65e9a02987eb5189bfc561e02aa640aec02a73145d0503594a780fe4a751413300fd420a689055005791b0188802cca0b0027e36c82116d0f68e00db9902282ac1395d014814c22607151190103278a2cd819e4525e4159c8ea52091ce6413056e2cc370068a0aec40fc98057e0a60a281c04b40075b868fa7c540ce78c26ac0ae42a8e60051990238235975b9455c894040048516a1e05761a810021d3867d00fcce464a033f2f044024d1ddd786a920c01c4c262ab48147f21d9d003998a4385ff3e46301285ba9b60a848d8c40cad612eb02ba86a1c434655c80c06c50c9a2052e5020102ad9cd18411e1d292615cf20c45029892a4380cbb20d6007307df722ad84d05802299522d061a3e117006915a6fc0aa45316000b09689a82888748c0138cb54c40a54501e9053f194e18c76ca363028ae03d3405b12100d054e3f04382a014a68c15c04a88817923e7460d6922e4f84d1b40d14099d78e9e044439baf05494104d802c419ab40a5a48912009c3c7c20b078e83c81bb867da01221c21c204a12749504067f831828c2a610829e64b092245f1d5c30311547a002192d1a5801825d15a08389cad403848804e015594ae4c0d9e2708a09a2bd96804d33fb2201cf42150c0c4d67e5c099ea5dee0cca2cf3b023096ab7402715af00099aca891042f7b0378628247ae40dade549e064d174f7026c8d4dc05f83fb3e41205c29a408fad619502f18ea1f86a1887668aaa2223f0186ef404300798af23029026140c0f99f42e61978d04290334087bb81b8c3350024119de90081c16f1e03318bc2c861bac2a482181cbe2a07870213d088d2b3db0116153e840bb23799229cc2f659020885b2d81d8c025f809ad9ce440ac62c010034f89c52822838d5d0099087f3800ba563b509ec83b3b8eb10be0ac01ea55a2a08e696e8800ae9682402b08d10a407f64e19c05690324f1b5087c9a824c2f77800a5e3e9f203c9199ec115695a0a864ab6720833046950403266e7a205440c0bb82ad0a03640fe4c4626028d2a0db04256d30200df011ebc151cb72320a125e9f705354381e0213b707d82dae2008a06f30ad2609b9633a3014b4821f8087920efe1a18a44b401a37956b827aaad47c51f18dbbc014f24d88050b400d7023b3851dc048dac65e08027a2fc04795ab160298a09354121daf2360a6a3b194050631af781d1b4ea5405244a7640732fa5cd0115902dd01d43ed6b015681b8ea034b0e64a050b17902016dbd0a00130590848297aa35f104d65fc1a0244b2967411292a548063f0f56a09998054c02a8015404094e441341aa82e8b10cbb1e53d017045d484151cc70ba0816f743904fc1570e88c449d358070e4d91c14304839c044b700b708ae9d1e6c0be63080805f471b650150906cc00234aa0e0009a5501413351f995054c2a40a81d041831c0f71e9b0a069823f610cb264e5f0210ba759814453590c2956cd48704c74b4fc81acc353b0142d3f85c1714d9a860515434a3826c2e92942cba07bb019ceb08e0022b7eb428693a201440d655561a10a92949905342ea9c00cb49c0ac54f861a8c0968b0db701e990a998a712d510014c4f50b402a22c7aa01d15aba980fbc910302e81b34e205af178eb109a8c1010252a109380dae122240a9e2387408bd94621055546249c3514631f80a8e4b48a0b34818e6007c2bed98141926a4e04eb151a200cb895158495c9b314034e06d140a3c675710ae5339b4024b21c95c0a39f9cbc314b2807c0072918b0027f28910867f64602617cc7e2f601679321e017623fd241448adb5e016f20986054b0e815002045185c29c123ec218d6dd04401f08d2cb8428172e8413ec46c020900d211403a62199881d5bfd4248a48cfeec07c8772fa00407a3638446c6677c2e2563dbe06a2aa70503ae61d5086789cb73c12998e97e0922a560c054517022000312ee8c2e59a74fc09c49499200e18532a804332dccc05de0acca00b02cba60bd15775b8085207e241059dd0e40a6c5d808000b9340081274168c00ffde416a00c0c833804a360e9404bfab2d6813cd172e208a4b4e2f0bc27dc688a7721f640350c03834052a51378037c82e42825a2cb5ac24c6498560a5c66c3e02d27274f829791c4500dae0f8500123250a001fb8d4b1029b1411e40f39ccbbe1792d863609898c2db069d112010330551aee0a7e1004804f7294eb823eb1d5ac0100e8f1e0266a676204a96125a025513697c10c4e05800856e842c0c636c468043d98de581261938c00522a573b02c67534481e9bde2ec3199a9a2011612487d01f18132a021e39010c03fe48846021d238a9052a2de6880f04802201270eb498060b0699b04bd2dd1b81e3058c680e21e6b8e093e8ba210c2274830025e17b8d031f1a2918070a14f3604dd5227a80dfc7151c01b21149e1a721dc830309874690124b85b2c0ef839638036920c5703c719d8a85d03fc0c01129bb18e150318c4f149e28b3180bec09984277a2cb3803cd0065a046b2234f825b13d9080e748664807cef345104dd32cf402061ebb240691f2d1001b504e5d0c904d70504d8c049741468c720c00ed2308d02a789c8282243791842e3dfd9aa17cef18c502568b498057c39f9c834709aa6e074a8e6f104dd0d10789ce196c5813980f3fa1a008c47802ae870b9868c1b035013b53703609d28955f0c312c76180c04802a010c85ed9c005658792050715ad082849376000c25a0d72057223b6b04bf522b1816a94ad7401f96a6901474d32ed0ce643cb30269aa4148213a421ae05bd104a305133aa0a8010831e64145c472ba0a225fd260cf046c7d88b4c793ac1478ba93a117ebef3502eb61b7080f9c6f2b808a23411809ea6458d00048ccc60456023e58495d0f6ac0a020d5a3052c0de1c813a393a8c0571c15be22f2e12db04430a95d02891bb1bc0dc002e62099816e190d2a1581a0183304b600ab8caeb207eab6664044d23b538206b5c6b80f8ddf850323f1f0ab02047ff1e050cc671c8299dcc53c1a382851103cb13b8206043a01cc0e51f7896025d0264f00012c3c5028919a2380e95d436e110b1c93003bd5bb4582089d1ae413a12904018f23fe7b01bf251c0826b2820f80a061d2be0516dc6b308b68ec828076bb8ac40c82110a00842e04ca04b42d70d8093813e380a9e238dc02731856a04c453862808ec3e7900e51efa0604f6ae31c019d876e800684782cc09062723e1a1e57cdd02af810e682168dcaf0046c66f140858bbe0408848caae826709f7f80e2cbde1c07f430ae001188ea51828996812413ad1881830aacdf0b04774a309868c12b030045a3a90609fe7782f02a38629d8263a2c5f812614a32405af0d01801787cb35822933645000a4d6ef8146f1055e04882452c02809953dc1444ae844185ed453e0070892dd825914f84c2bda138e407eed79ab0d04322698030c2584812856a8de081aa027004fc3b42b02858584c8146c5085802c71bc2e00af6bf770260a951301448259fe2a303b00804c8420c4001e43f7504f55c530607cc75ac804302255700d325dd3c13c104826029f1754400653d5b8807e4721b40ba2150820818ded09026f89423827d93d52413a8e227e09a80c9e3013c14dc202481c88840de9f19ca09fa1296514216d27584832ddcb0098e2504608c0c84e704c7378db01ecb188a81368cb3260916a519a03d975653004046449c069c3f6f809083825700e76b5750449c6f268009606c64189aa8e0200e58de0b008d144df026005befa09ea0d9780ac0105a982731ee3ec12656a04006123a73d017f83500826b21548c32556c8ac0840cdd880c98526b3811fc4d1906b66111b2034f1453b05130ea028176bc48282e19d335608febe84d0a7f87e2d0420c6345c4e4582ce21a1c1fcb804d82eacb81c7bd813030bda2a4c013f1b40101ef874bd0049c6d04408ce222040936aa1210cfc33a0100a944a5d81094b554208aaca4c402328887e866b9866342e3da9c4a01a04e77b0c741cb3085f6a66a1c0d25edacc0884d106900b4433b0004ac5754014302316c120d19c9001417e52300d045e17800d23582608a83fe7f0afe7172401e4ba539c2c6deb35e26b8fb82d049c3d6f282840f818414184c1aa091672a0f04dd3d081805eb68b5c13000f3d806b8fb0210cdf10ece80fe437594062a0242e11c2c0312045249711806fc485e80fa1a934c0a141d80b03346074f8116293c840f6c745b213d314456022229baf09e3b9549c1350c42f002d7154f509e480afd05a2bcd5f80a69b352204ab0c51d00cd8c62b04462c4ca80c29fa28a00f495b4c0c01680c58276192354063e1d2f4543d1146801c287ea101ca3677ac1350d928e06b864b0404083bf4802123501b40fc9b820a05f902838048645ce5811ec3d09c07f5d54e2230edc6b902a183e73006c44a5240dd9b93e8023d01a0e19c88984581a6040c642d795dd502348e329d1cf50f080001a3c39dc113d8d082038f1289f00427db1f027797115c11095a39e00071741902c482473818db4d984303c455581224db2c20c7f5a005814d40b56813309132406d2f44b10180143b6066a9365a80a421303419e8168ed02268781d855bc1b0540c71f79da060eabad104fc02009802c2c8c7c1354ed96c0980135c1049e5103d00c8319bac06984eece09080422d04d11f2be81a7bde01c0e7dd886e0636fd4450c5c3551d02740244b42570cceba0013022030b904f7508120a88c48092d9e56c003096f40048b55a320070be1904494dd34a0052e7a329046e5967f0a3d93589c0b8c8be5c05e8fc9270418690538673934384112d6232009e24142c0491526600043c550941328ff8f201d4ed676012b8a02000fdb45af42a058dd760009140c5015d870a5067414f0f00aba0a8b206eae399c01b05ab8202250379a80731e3c8212c310ce701e958b8182770e90fc2dc5dd9ce09dc3a40703d17080d023827463411f09143811aecdadc14703830301ecb7434001922803a35110700101454a79b02162847f8078dcacea02e11186a01358942d065498769c07ca03b640394f0e4102857dad18042c45408067dc0d2414df08051033950b5f81a2a6db0c01b21a2cc05d00132a0980886328455c463941190e94183900a88ac04d82228c8e2e8d391c07020eaf2027d0c156019e19dae858a3ea11c111d789ee09906ccf001477cb0e867509017002aa2585200b3128910228854488629ae632451543a4a204e70213d11da86e118255a2d3280ac20492e083a0e68904d12ea73816a3f2448102124c8805aa6231c03976390a0238ab52bc2ac2048fc41ed11c410125834d1826d00b4680ef8095981850c885914cc36a34026b1751dc4c5df2092099043d5012198560c015e3bf7541250053e009b05648d247b44ecf81e63127741344ca81607ca2baaf04ca11eac821db051f40cc89be0609568bc2e035337572923d21d69420822196807da066a90454500cd826f05e34853143d2ca0980475590bb4670dd88b1bd588c23e832ec009668203d037b45b5880b5c056f413840803c09b640c4e015f0a3ad82619474b813608c10208a4949c2048109b01066e8c01080cc42de0c08f277dc0039f46b4a80b7bfb7380fb9653e0221504d9c03924574f81ad3b5298093206a00063ef38d5005435fa602389b97740d19e1038080ebe57c049549a2d80ceb2ab040b20b6e2e00d2e5a7800426496a10ba94fd342d79d98d012243cb5703477800405e59dfa34658208b10040ac32c404ad3fa358129b40a380f69a126400510f41b01547fedf85e236e024312c7547803defa1c910dc6a3581006c3b0741240f42ca04003934303535d32e017d24db58134c6d072081ac1d3002658163b01023a28e4024212a8801f4cd2c100907d4fb858f3c240047c909e42067a33ef603ed68246821aaf10f42ab5fa14e077410eba046154a560404c284b829a1e837404e101c180a873a1898141b6d9280f445d54e09a609012022b2db9881f8abd78804c5abd40002b0a11f02dd7c824014cbfa0bc08c9c747c090093ce801ad623628174a28b88115941a8c97e8cd44c016f8504500b74272780db4f7d6c001cfe5c7008346f9402559d40200c81794d0012506d4f04cb0aa4a81ec33a42c1328578f202a44cf47049b30aae8028a95c2c11415c81805b0752f7144b2a30c82581aa20c036937e2a18f229de3034475c45008242c13c0e3da432804b4ff8c804234c4eb025a13a3f8044e082c008d486d79037a71c30017bbd10ac060015e90137660f350cc12360d81ab3a1244090a030b813f301125008728da400e72b4ba00a19f61ea0068e2e6b020782201843b17ad0c2ac5e030609506f46b08f96ff391165041c4c11341ec461800c40d203cb6945184da400578000215890031cfc99e03580eb6f8063c01648018e1299a087858e1d04c407c2101c637c14c1204e72c6195263cbf02d379a808190b9559c0d0dce9d4056ceb9a2049d18eb8025516839807ede2bba198029426044705b108223aad18403c92562c004d074f7032172aab818d232ae824520d1b40858ac12c0329091760138bf01b812f41284407bac710e01b88242806489f308c40645ce8e08bc295f500b283c5b006c0d8d1032ec178da01525e33a01ff38b8d010940316c10316ba6212d6ebe1a04043651e08371b4cc80f55988fa087c4ba11049f016a701b63840f812d07986e18dc069d404175d004825099808410356528a10faf81cf046d2dad609c5955aac6e45b502c094c5a08b03e262480012333e9a410ed58846094e37509047e438328a211a67a40fc973a9e074ec41a0003183c0081d42818d001fde7bdc13042233a1484166ca021826261812d0458c60684e60460c5d0ecf50020325ab4280d5bd9a03fb00070020565d4185da34901c0848ade3e30dafada70c5c4d20a824f98104811c51a83e07f8bfc1414a62920e05d38efa7406d191d2e09281315b02987909585da2758a430dd5582a06feccd8e017b0bd9b861e28e38c092db2c681224a46f0046d3a6a806092dc1281228552d8031d018b800c382a2a85dcb372cc0d2dc50a418fc7e82d198e2059781e32b17680fcd7e912024ecc296090a1dd9b81f3a488140db5b717603130200b002b82259006fbce7542f5170af8077ac850d02f21297785d633e2c40d0c61d9c16f2d1952043a4e68a801b85ecec0071efb5a000c8771201b179cd3801ebfe4e40b5027dee07eca15b2100b75d0706298267840b50fbd9e009f04026022c3ef7c80adb0da90326035a16087a0aa0102501738981e831917c40f538dee0054f3dca01f27e05d0140a38b5031810b1ee01467971a0c5f30cc682379e73b812484423c08e280461008180c7001ae132ad00ff96c19e2150c2aac04942b80480a029eb7806bdfe02c0512f3c86017b3698c0222a700780179b64b607feb60b70bc6588d488cf3d16442f64b54a8072ac696714773408801beb5a0bc51f8a4264185e799b9039248525099ba699d40d858f362082aaec36005f1e1980437c06274012df8a960218f817d04961d85081ceb3e0440ff52c374092c328b804673829609789d5b100fe46d484089275d8002d37623181d42ca71400ddfa27006debb5e1
private def patch126 := 0x116dfc1700aa2a54c803cd8ac38861e4093d80ad649b4e510cd2774032223dd100df1bff24160cd01b403f3295ce03928a2bb82be1754f01389b281207990a19c040c84280812f4b64ac15b4fba2600993849104fe6702f01043d3c0c33e18aaba06d8c2f2005385843d01fcbb092403fdbdea2004d37c830570404538a892f44880491fadf2004ca3fab01b49a249827da967f0102a128460844ff94c0d8d1da3e82368cfc30140591154172917cba0cef0e74b02bf1a00b405dd57f320b0c5501b02ca91cb38135c5392849f62dc6200f52063d005d9ae4b8223b369b02112699c80aa49780b041552d788013b02e0816285109c11bc87bba04696492a023582fc2412c1a9b2802693290c136f8c08601bac6329c35e48f1f60acc7dc0f02fa9009b00faca363c02e66908614072f43b0af991a1480b812af200aa6104de0021281d900a299e3f047f47e8a40a2a4f2080a1eb64f804e965c1c01cb4286780dba23ada29e2c709b0251325d5809ab23d9c5588aa2a01aba7f84c004c9906f8138bb4bb007025f8520682a4b470cdc66a6405394a50182789666f0083ac3e9708c59920d85aea6ed140b947df2e0ace3a93e04aa6f20d0dcc4364fc0c9632288083a29f2700f77ed6d82172afaf44c84e7ee81aa08386b016097e28808fc23a900a522d3e207af0885b03156877f81588f3e700ae245978077b07d2702962e1cc810809bed014149b46a1ade3740315065b0140134c9c168150854b6e061c1fb8804953b7518007cc018414fcf42800a9a5f54e00a997a4f02b68b71ec40f64b37811c092b9d04e43bd1e029916c6ec133d723380a741d5c214fa09724048c4b810814c8ae36a09d8b0d6002fa8dc6b82b389726415a44105a19f807e420516460c50019218e8c0b80c070210112619c04e05fa7002af8763bc550c7230c09423c2a902c38fa2002a407c5d4119c06dc00aa402542033689691040e4ac4000671f8d6a022c45bb400c46b39981d5c200b406464aa9010372c01e02771abcb029b1fe24009f47df240aac3a8840973353d0826e8cf93c123da1a82085ca5e9d037e85e3500a8c964b40fed115ce002f20da404ca5f26a81401cfde4096a408aa07d03ff17049a09b4b8176c5930022123db6206dab1ef20195906ab827f2505080f88be61a1950b6d9e04df55a9001eab13a1c3181bf1420a9619c44027386ef4801449f04c1088d45ba08ba9b27003ed7be1d86221f3ac49448a234c01232411a24457146d0549c69204096e379d209fe9ac4a02e58967f82951aa2e814192989609fa20dec04ed42ccc85bd3e66bc056e48810036d09a3702855e18e84404089f005322a3c609907c9fb05163f6410249b23328148cc29ec16b10215a03257f8e402530679ac2d3612892047f1ace400c891861826aa1670411f9a10600a14824da0460361498279a065a40feddc1b01a068c45502b88a44d8444179e4827563e06a0876e180404a658eb581be4091a42c11d4cbc02583e394047d65e67866023e704343026324058d12c03029d78535028992f5240aa4b86c20a4a50c2b04aa47ef3028b1b60c400a16be86056707daa043d6e847020bb971e4313942c8001b6fae81034d80e860007476470346cae8fe17cc482ee05251563f80aa22dda40ef5c03c618f0c392504b259a2481a1c14010126cf842e0a147042a08c18f828828c04a40024c5b8dc6005041f8b0c2c6ee07806f4780781125a91060816e3c491151437b286612941840ace1329a00271d80301c08cc0a01b43c667800e99e606135af8e5e042f5feec804944d684d4400a1ea06090783c00a95939b023eae74bc2d196059809f86a0bf050f24421815e128d3c0a95f93ce02d51554b0cae1c30c06880882cc52c49dc0a0750f2460046563c08001446738c1074a355809829d07e03cb7329c04e6c5926c0d89f68ba19146f61c00318cc6f8406303c5c40da3398a09829bc3c04d70aedc8096c0688c0fa8b9d8c09dc0bd6d0cf71a29a802945c47410cda31820a140602a04a852e51827b98701005162b212026ae2eb32c785b08a01a53f10042ab9ee3d8196a555d904ee336528241adb0841351089580978165e401cb20fb481b71efbb42315d4d2e0836c3daa011b81705055640061c0e80cbdc206b2f8829045053ae80e420828dc4ca8aae32213aa6f311bf82ff5504f49e8d2821c5c8d4e057af89bd0a185958181f1ab192013dc590b2056aefa000b8313b7b8097c404c428d5c64e6071064ae204a849e75850a27bc6813b0419c00952411d6048f526408207a1098804a2260a6053af9da704ad3e4a905a4195be413645a27c04cf08c4100806dd590594be11ac136c10234056b00ccf04db1588402641b72b00c615157209ac5c80202bf1ed95824b8017a032153a9f21031045c3022379705062eacc2ec0d31aac1600be5a75803aa71252864e18d67812751b998028e3bf591b9560510026791f3a84df5b633a15c4ec9b809fc84c0380014156640191f4c0605f4f808604d90a61e02053252ec218df2410099056c8c0cc629a64084fc353200c55e910403bb07cc7013d8643182242cb2cc06ca128ea03b2f160814a72d2a801c5b8b2280640fde5a07e8cc4ab03c06a08e044c0b5d500219c1cf6038afadb7040a6048f02231a383c003218908023f0b07a0b20786180017c2248c0115a9d46085abac5201038564500de9a7cc822f1aed302144fa1e303a06e64485ecb264f8225197d74144e50b2e03116831000a4233c7c296148dbe06e2112d600506b94b826387102021dc70e9a0844b552104c70281b066304114032c8c280c086cb48001825285a301be2b19340d2d614c4026f08813029677cc8001541e3c409a5e92ee12dcfb9a2097e7e4c8821d9738440fd58b85811cd0255204ba15822825c03c28411514506412cec46b51cad0948580004210a030c115b8c0684e745a0c6d48a5c81de862a681148f8b4e27b680a45049a35a21825313f2ec0811bd47206d0df0bd189f157a0003b41a1300c3c1b5d806b4b52300c534dc458168118be011651028608108bdec09407eaae013e39a71c50d143a24025b018fb00241239e020c0028e8127c8296c08f07f85004a809e2d8016c0f28c821954dc8094c17c8303e55ea7f025010e0080945f10c206c8526af03fc5aa7e05cd34a0340d29acaca08ac8dce208ed81249017f8dcb880545fb232067abc61601137e2a40107beb190308156866061e35ed90c8921c8a816117cb9410a93626207c61125e0bfe4b0dd00deb16a2451452014a09204acad

private def residues : List ℕ := [2, 6, 10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 74, 78, 82, 86, 90, 94, 98, 102, 106, 110, 114, 118, 122, 126]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem complete : ∀ r ∈ residues, goal r := by
  simp only [residues, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨of_checked rows2 patch2 (by unfold checked; decide +kernel),
    of_checked rows6 patch6 (by unfold checked; decide +kernel),
    of_checked rows10 patch10 (by unfold checked; decide +kernel),
    of_checked rows14 patch14 (by unfold checked; decide +kernel),
    of_checked rows18 patch18 (by unfold checked; decide +kernel),
    of_checked rows22 patch22 (by unfold checked; decide +kernel),
    of_checked rows26 patch26 (by unfold checked; decide +kernel),
    of_checked rows30 patch30 (by unfold checked; decide +kernel),
    of_checked rows34 patch34 (by unfold checked; decide +kernel),
    of_checked rows38 patch38 (by unfold checked; decide +kernel),
    of_checked rows42 patch42 (by unfold checked; decide +kernel),
    of_checked rows46 patch46 (by unfold checked; decide +kernel),
    of_checked rows50 patch50 (by unfold checked; decide +kernel),
    of_checked rows54 patch54 (by unfold checked; decide +kernel),
    of_checked rows58 patch58 (by unfold checked; decide +kernel),
    of_checked rows62 patch62 (by unfold checked; decide +kernel),
    of_checked rows66 patch66 (by unfold checked; decide +kernel),
    of_checked rows70 patch70 (by unfold checked; decide +kernel),
    of_checked rows74 patch74 (by unfold checked; decide +kernel),
    of_checked rows78 patch78 (by unfold checked; decide +kernel),
    of_checked rows82 patch82 (by unfold checked; decide +kernel),
    of_checked rows86 patch86 (by unfold checked; decide +kernel),
    of_checked rows90 patch90 (by unfold checked; decide +kernel),
    of_checked rows94 patch94 (by unfold checked; decide +kernel),
    of_checked rows98 patch98 (by unfold checked; decide +kernel),
    of_checked rows102 patch102 (by unfold checked; decide +kernel),
    of_checked rows106 patch106 (by unfold checked; decide +kernel),
    of_checked rows110 patch110 (by unfold checked; decide +kernel),
    of_checked rows114 patch114 (by unfold checked; decide +kernel),
    of_checked rows118 patch118 (by unfold checked; decide +kernel),
    of_checked rows122 patch122 (by unfold checked; decide +kernel),
    of_checked rows126 patch126 (by unfold checked; decide +kernel)⟩

private theorem cover (n : ℕ) (lo : 550000000 < n) (hi : n ≤ 1000000000)
    (hr : n % 4 = 2) : represented n := by
  have hl : (List.range 32).map (fun j => 4*j+2) = residues := by decide
  have hm : n % 128 ∈ residues := by
    rw [← hl]
    exact List.mem_map.mpr ⟨n%128/4, List.mem_range.mpr (by omega), by omega⟩
  exact complete _ hm n lo hi hr rfl

end CubeStrips

theorem OMA.solution : OMA.R_oeis_a343411_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro n lo hi hr
  exact CubeStrips.cover n lo hi hr
