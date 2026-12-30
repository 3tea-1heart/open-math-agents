import OMAReductions.R_oeis_a343411_R1_H2_R1_H1_R1_H1_R2_H2_R1

/-!
For each residue r modulo 128 with r % 8 = 4 the bit numbered b certifies the value
1000000000 + r - 128b. Combine the two floor terms first, shifting the longer
row by each member of the shorter one. Use row pairs with at least one group of
size 26 or larger. For x divisible by four we use the larger selection
with threshold 10, since each such pair is reused more often.
Then add even cubes and powers of two
with exponent at least seven. The final 19372 tuples are packed in 37-bit
fields. A kernel check for each residue covers 6406244 consecutive quotients,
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
  let mask := 2^6406244 - 1
  (regular rows ||| patches) &&& mask = mask

private def goal (r : ℕ) : Prop := ∀ n : ℕ, 180001000 < n → n ≤ 1000000000 →
    n % 8 = 4 → n % 128 = r → represented n

private theorem of_checked {r : ℕ} (rows : List (Strip sumRep r)) (p : ℕ)
    (h : checked rows p) : goal r := by
  intro n lo hi hpos hr
  let b := 7812500 - n/128
  have he : n + 128*b = 1000000000 + r := by dsimp [b]; omega
  have hb : b < 6406244 := by unfold b; omega
  have hm : ((2^6406244-1 : ℕ).testBit b) = true := by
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
private def z4 := 0xa68ed11a0b4
private def rowZ0 := mkRow Z 0 0xb3f61eb7d57a7f49e87cf79bf31e57c979011fe33c4f86f07e03bef7aeefdd3b8f6eed7da3b2f62ec017fae759eadd4fa874de95d1fa2741e7dcef9c735e65cc017f2ce53c9b91f20e3bc6b8bf14e23c3b85f08e0bc0b800
private def y4 := 0x4c19031060c401782e05a0b18602b0540a41430804e0981282460808c11021040c001
private def rowZ106 := mkRow Z 106 0x166ec1d6baa74ee91d0b9e736e61cab9271ee31c4b87d0ce0dc037d6f4dddba3716dcdadb43656c4d7dae3596af959a9b5069ad29a3b44682cf99db3866acc997b2c652c9f13323640c758d317628c458730b610c15813
private def y26 := 0x7d8bb0f60ec
private def rowY32 := mkRow Y 32 0x9c734e61cc096728e49c838e718e29c4386708e09c037e6f8de9bc3780ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586b0159aa3526a0d39a634a690d19a2342680cf99e33a670ce01b334664cc19732c654ca193324644c818f31c634c618c016628c498830e618c2984306608c09803
private def z100 := 0xb290514a114
private def rowZ85 := mkRow Z 85 0xb2f602bfd7eacf53e9bd1fa0f3be6bcbf94f23e3bc5f88f0be0bc007feff9f3bcf76ee7dc3b6f6aecfd93b0f5eeb7d63aaf52ea013fa7e4ce93d1ba1f40e7bceb9bf34e63cbb95f28e4bc8b9001fe3f8738cf16e27c4386f0ae0fc1380f
private def y47 := 0x41e63c8788f01e
private def rowZ64 := mkRow Z 64 0xb275eeb1d4ba814ce8dd039d734e5dca39171ce2dc4385704dfdbe3796f01d9b9b706dada9b3b646c2d79adb586aad49a7b4c692d2023343680cf59d337668cc59732b650c959131f638c658c016626c4186b0a60ec1180b
private def y68 := 0x4e194326230c217c2e85cc361642b8550a984c2884f09a1330584908e114226030821
private def rowZ42 := mkRow Z 42 0xb1f5deafd47a5f45e7fcfe9cf33e5bc9f90f1be2bc3f84f03dfbbdf78eebdcbb7f6fcd9da7b3763ec1d77ad757ea9d47a774be91d17a173fe7f8f39cf36e67cc396f2ae4fc9390f1ee37c638af12e1fc3f06709e0dc0f807
private def y90 := 0x46c6d89b0b606c
private def rowY96 := mkRow Y 96 0x136e65cbb95726e45c7b8d716e25c408770ae0dc0b7f6fadedbcb776eadcdb8b6f6dadadb4b680ced95b1b616bed75adb596aed55a9b5169ed35a5b4969011da2b43682cfd9eb3b672cdd9ab33662cbd96b2b652ca013b25646c858fb1d636c658bb15626c4587b0d616c258400760ac0d80b
private def z36 := 0x9a8d50ea054
private def rowZ21 := mkRow Z 21 0xb175ceadd43a5744e7dce39973025f4b393720e35c5387708e05bf37b6f0dd5b936f6d8da5b4067cccd8db035d6b4d5daa35169cd2da4345684cfd9e3396700df1b333660cb595327648c858f31b630c558930f618c2584007c0cc0d803
private def y111 := 0x49e73ca78cf09e
private def pairs4_0 := ([
    fromY 4 rowY0 z4,
    fromZ 4 rowZ0 y4,
    fromZ 4 rowZ106 y26,
    fromY 4 rowY32 z100,
    fromZ 4 rowZ85 y47,
    fromZ 4 rowZ64 y68,
    fromZ 4 rowZ42 y90,
    fromY 4 rowY96 z36,
    fromZ 4 rowZ21 y111] : List (Strip pairRep 4))
private def z12 := 0x978cf0de03c
private def y12 := 0x9912d63ac357eaf21dab7566abd5642b54ea8d4fa9c836a5d49a8f51902d43a835
private def z108 := 0xa38e710e09c
private def y34 := 0x41c6388708e01c
private def y55 := 0x4ce79cb38e70ce
private def y76 := 0x4d592b156244157aae55aab4862ab554aa55490854ea9952aa5208a8d512a15424015
private def z44 := 0x11716e15c
private def y98 := 0x49c738a70ce09c
private def y119 := 0x44e69c938a704e
private def pairs12_0 := ([
    fromY 12 rowY0 z12,
    fromZ 12 rowZ0 y12,
    fromY 12 rowY32 z108,
    fromZ 12 rowZ106 y34,
    fromZ 12 rowZ85 y55,
    fromZ 12 rowZ64 y76,
    fromY 12 rowY96 z44,
    fromZ 12 rowZ42 y98,
    fromZ 12 rowZ21 y119] : List (Strip pairRep 12))
private def z20 := 0x111162144
private def y20 := 0x9731e63c4397f2ee5bcb78672be55ca794f08e4fc9b92f25e09c8f91721e43c039
private def z116 := 0x948c90d2024
private def y42 := 0x44c698930a604c
private def y63 := 0x47e6fc9f8bf07e
private def y84 := 0x9b32662cc197f0f65ccb59632be16ca994b2864fc1d93325648c8f81b22642c819
private def z52 := 0xac8f91320e4
private def y106 := 0x4cc798b30e60cc
private def y127 := 0x7fcbf8ff0fe
private def pairs20_0 := ([
    fromY 20 rowY0 z20,
    fromZ 20 rowZ0 y20,
    fromY 20 rowY32 z116,
    fromZ 20 rowZ106 y42,
    fromZ 20 rowZ85 y63,
    fromZ 20 rowZ64 y84,
    fromY 20 rowY96 z52,
    fromZ 20 rowZ42 y106,
    fromZ 20 rowZ21 y127] : List (Strip pairRep 20))
private def z28 := 0xa98f31260cc
private def y7 := 0x4ae75cab8d70ae
private def y28 := 0x95b1b616c287daeb5b6b2d650bb556a6d45a8a0f69ad2da4b4940ed15a1b416828
private def z124 := 0x10b15612c
private def y50 := 0x47c6f89f0be07c
private def y71 := 0x42e65c8b89702e
private def y92 := 0x4cd95123626c0d79aea1c6b4d61ab355428d49a834e69a831a534868cd1502342680d
private def z60 := 0x9d8db0f606c
private def y114 := 0x7f8bf0fe0fc
private def pairs28_0 := ([
    fromY 28 rowY0 z28,
    fromZ 28 rowZ21 y7,
    fromZ 28 rowZ0 y28,
    fromY 28 rowY32 z124,
    fromZ 28 rowZ106 y50,
    fromZ 28 rowZ85 y71,
    fromZ 28 rowZ64 y92,
    fromY 28 rowY96 z60,
    fromZ 28 rowZ42 y114] : List (Strip pairRep 28))
private def y15 := 0x45e6bc978af05e
private def y36 := 0x9b12c638c317e2f61d8b71662bc56c2b14e28c4f89d83625c4988f11b02c438831
private def y58 := 0x4ac758ab0d60ac
private def y79 := 0x4de7bcb78ef0de
private def z68 := 0x11d17a174
private def y100 := 0x4d192316228c117a2e45ac351622b4548a584a2844e89912b0544888d112216028811
private def y122 := 0x42c6588b09602c
private def pairs36_0 := ([
    fromY 36 rowY0 z36,
    fromZ 36 rowZ21 y15,
    fromY 36 rowY32 z4,
    fromZ 36 rowZ0 y36,
    fromZ 36 rowZ106 y58,
    fromZ 36 rowZ85 y79,
    fromY 36 rowY96 z68,
    fromZ 36 rowZ64 y100,
    fromZ 36 rowZ42 y122] : List (Strip pairRep 36))
private def y2 := 0x45c6b8970ae05c
private def y23 := 0x40e61c8388700e
private def y44 := 0x4e594b22232c257cae95c436564ab9552a884ca894f29a5310594928e514a22032825
private def y66 := 0x4dc7b8b70ee0dc
private def y87 := 0x48e71ca38c708e
private def z76 := 0xaf8ff13e0fc
private def y108 := 0x4c590b1160440578ae15a2b0860ab1542a45410814e298528a420828c510a11404005
private def pairs44_0 := ([
    fromY 44 rowY0 z44,
    fromZ 44 rowZ42 y2,
    fromZ 44 rowZ21 y23,
    fromY 44 rowY32 z12,
    fromZ 44 rowZ0 y44,
    fromZ 44 rowZ106 y66,
    fromZ 44 rowZ85 y87,
    fromY 44 rowY96 z76,
    fromZ 44 rowZ64 y108] : List (Strip pairRep 44))
private def y10 := 0x48c718a30c608c
private def y31 := 0x4be77caf8df0be
private def y52 := 0x4e99531a61c4297d2ea5b4b38652ba554a694708a4f49a92d24e0948e91521a41c029
private def y74 := 0x40c6188308600c
private def y95 := 0x43e67c8f89f03e
private def z84 := 0xa08e1102084
private def y116 := 0x4c997122624c09792ee1c4b49612b255c289492824e49b8312524848c917022424809
private def pairs52_0 := ([
    fromY 52 rowY0 z52,
    fromZ 52 rowZ42 y10,
    fromZ 52 rowZ21 y31,
    fromY 52 rowY32 z20,
    fromZ 52 rowZ0 y52,
    fromZ 52 rowZ106 y74,
    fromZ 52 rowZ85 y95,
    fromY 52 rowY96 z84,
    fromZ 52 rowZ64 y116] : List (Strip pairRep 52))
private def y18 := 0x4bc778af0de0bc
private def y39 := 0x46e6dc9b8b706e
private def y60 := 0x4e89bb2762ec1d7d0f75ceb5d63aba16ea9d4ba874f41dd33a5748e8e81ba2742e81d
private def y82 := 0x43c6788f09e03c
private def z92 := 0x918c30c600c
private def y103 := 0x7dcbb8f70ee
private def y124 := 0x97b1f63443d7faef5beb6867abf55ea7d4d08f4fe9bd2fa5a09e8fd17a1f43403d
private def pairs60_0 := ([
    fromY 60 rowY0 z60,
    fromZ 60 rowZ42 y18,
    fromY 60 rowY32 z28,
    fromZ 60 rowZ21 y39,
    fromZ 60 rowZ0 y60,
    fromZ 60 rowZ106 y82,
    fromY 60 rowY96 z92,
    fromZ 60 rowZ85 y103,
    fromZ 60 rowZ64 y124] : List (Strip pairRep 60))
private def pairs68_0 := ([
    fromY 68 rowY0 z68,
    fromZ 68 rowZ64 y4,
    fromZ 68 rowZ42 y26,
    fromY 68 rowY32 z36,
    fromZ 68 rowZ21 y47,
    fromZ 68 rowZ0 y68,
    fromZ 68 rowZ106 y90,
    fromY 68 rowY96 z100,
    fromZ 68 rowZ85 y111] : List (Strip pairRep 68))
private def pairs76_0 := ([
    fromY 76 rowY0 z76,
    fromZ 76 rowZ64 y12,
    fromY 76 rowY32 z44,
    fromZ 76 rowZ42 y34,
    fromZ 76 rowZ21 y55,
    fromZ 76 rowZ0 y76,
    fromY 76 rowY96 z108,
    fromZ 76 rowZ106 y98,
    fromZ 76 rowZ85 y119] : List (Strip pairRep 76))
private def pairs84_0 := ([
    fromY 84 rowY0 z84,
    fromZ 84 rowZ64 y20,
    fromY 84 rowY32 z52,
    fromZ 84 rowZ42 y42,
    fromZ 84 rowZ21 y63,
    fromZ 84 rowZ0 y84,
    fromY 84 rowY96 z116,
    fromZ 84 rowZ106 y106,
    fromZ 84 rowZ85 y127] : List (Strip pairRep 84))
private def pairs92_0 := ([
    fromY 92 rowY0 z92,
    fromZ 92 rowZ85 y7,
    fromZ 92 rowZ64 y28,
    fromY 92 rowY32 z60,
    fromZ 92 rowZ42 y50,
    fromZ 92 rowZ21 y71,
    fromZ 92 rowZ0 y92,
    fromY 92 rowY96 z124,
    fromZ 92 rowZ106 y114] : List (Strip pairRep 92))
private def pairs100_0 := ([
    fromY 100 rowY0 z100,
    fromZ 100 rowZ85 y15,
    fromY 100 rowY32 z68,
    fromZ 100 rowZ64 y36,
    fromZ 100 rowZ42 y58,
    fromZ 100 rowZ21 y79,
    fromY 100 rowY96 z4,
    fromZ 100 rowZ0 y100,
    fromZ 100 rowZ106 y122] : List (Strip pairRep 100))
private def pairs108_0 := ([
    fromY 108 rowY0 z108,
    fromZ 108 rowZ106 y2,
    fromZ 108 rowZ85 y23,
    fromY 108 rowY32 z76,
    fromZ 108 rowZ64 y44,
    fromZ 108 rowZ42 y66,
    fromZ 108 rowZ21 y87,
    fromY 108 rowY96 z12,
    fromZ 108 rowZ0 y108] : List (Strip pairRep 108))
private def pairs116_0 := ([
    fromY 116 rowY0 z116,
    fromZ 116 rowZ106 y10,
    fromZ 116 rowZ85 y31,
    fromY 116 rowY32 z84,
    fromZ 116 rowZ64 y52,
    fromZ 116 rowZ42 y74,
    fromZ 116 rowZ21 y95,
    fromY 116 rowY96 z20,
    fromZ 116 rowZ0 y116] : List (Strip pairRep 116))
private def pairs124_0 := ([
    fromY 124 rowY0 z124,
    fromZ 124 rowZ106 y18,
    fromY 124 rowY32 z92,
    fromZ 124 rowZ85 y39,
    fromZ 124 rowZ64 y60,
    fromZ 124 rowZ42 y82,
    fromY 124 rowY96 z28,
    fromZ 124 rowZ21 y103,
    fromZ 124 rowZ0 y124] : List (Strip pairRep 124))
private def rowZ2 := mkRow Z 2 0xb435068b4e1903085e0b966c2c0550a4142c784c092118225830801
private def rowZ125 := mkRow Z 125 0x1676b4566a7b3763ec1d7d0f99deb5d5faa753426647a774be91d1d03985e85d
private def rowY12 := mkRow Y 12 0x9912d63ac357eaf21dab7566abd5642b54ea8d4fa9c836a5d49a8f51902d43a835
private def z120 := 0x2b4d099531261c3e9712ca564ab84d2824d49492703a444829
private def rowZ114 := mkRow Z 114 0x159682ca590d115f2b8564ac1962a6540a694c31451ca21412806
private def rowY20 := mkRow Y 20 0x9731e63c4397f2ee5bcb78672be55ca794f08e4fc9b92f25e09c8f91721e43c039
private def z112 := 0xae0fc1380f0
private def rowZ109 := mkRow Z 109 0x164698cd89ad34638c11762d61ab3515e2a45189d83ac744b89111621602b051
private def rowY28 := mkRow Y 28 0x95b1b616c287daeb5b6b2d650bb556a6d45a8a0f69ad2da4b4940ed15a1b416828
private def z104 := 0x163696d2899b1b606bad750d3576a8d45a8a0e696d21a2b45404d
private def rowZ98 := mkRow Z 98 0x15daaccf99330e5fb3d96f2c655ca764b27e4cc9391ec3643c819
private def rowY36 := mkRow Y 36 0x9b12c638c317e2f61d8b71662bc56c2b14e28c4f89d83625c4988f11b02c438831
private def z96 := 0x9c0d80f0060
private def rowZ93 := mkRow Z 93 0x5559eb2562444686af55bab15590b195aa553ea654a414626a3543a815
private def rowY44 := mkRow Y 44 0x4e594b22232c257cae95c436564ab9552a884ca894f29a5310594928e514a22032825
private def z88 := 0x160690cc193118600ba1682c6170a81442704cc16120228420818
private def rowZ82 := mkRow Z 82 0x15f68ece697b175feb9d6cccf56ea7d43a798de95d1fa2743303d
private def rowY52 := mkRow Y 52 0x4e99531a61c4297d2ea5b4b38652ba554a694708a4f49a92d24e0948e91521a41c029
private def z80 := 0x114168150
private def rowZ77 := mkRow Z 77 0x15269c5369d322614bc9770ed9b4b095529251c2363d2624948c91702d834809
private def rowY60 := mkRow Y 60 0x4e89bb2762ec1d7d0f75ceb5d63aba16ea9d4ba874f41dd33a5748e8e81ba2742e81d
private def z72 := 0x1622a2ce590b096043c56cac1552a8848a794c292521031432805
private def rowZ66 := mkRow Z 66 0x2b8d1196315a28bf1722cc56b2d14e2844d89562a23c448831
private def rowZ61 := mkRow Z 61 0x15b686cad95129a26bed71acb59432659a9b5069ad350698a68ed11a0b414026
private def rowY76 := mkRow Y 76 0x4d592b156244157aae55aab4862ab554aa55490854ea9952aa5208a8d512a15424015
private def z56 := 0x16669ccf89b31e60cbb96f0d657ca994727e0ec9792322e43c059
private def rowZ50 := mkRow Z 50 0x1656a35359ab1d60abc676ad557aa9548c8d4ea97522a3185a855
private def rowY84 := mkRow Y 84 0x9b32662cc197f0f65ccb59632be16ca994b2864fc1d93325648c8f81b22642c819
private def z48 := 0x960cc0d8030
private def rowZ45 := mkRow Z 45 0x1662cb561a0328620c1882cf85c0b21582a614b261402684a091822c38440821
private def rowY92 := mkRow Y 92 0x4cd95123626c0d79aea1c6b4d61ab355428d49a834e69a831a534868cd1502342680d
private def z40 := 0x2aecfd93b1a21ebdd6fac75742bd4ba7f4ce96827a3743e81d
private def rowZ34 := mkRow Z 34 0x162694cc996d1a604ba9692cd974a89452724db1692122a424836
private def rowY100 := mkRow Y 100 0x4d192316228c117a2e45ac351622b4548a584a2844e89912b0544888d112216028811
private def z32 := 0xb4108150120
private def rowZ29 := mkRow Z 29 0x161692d08a0d31632c0574ae21c33455caa1512a0840c714b290514a22043045
private def rowY108 := mkRow Y 108 0x4c590b1160440578ae15a2b0860ab1542a45410814e298528a420828c510a11404005
private def z24 := 0x1562a8cf19230c5ec3d16e2c4558a584a27c4c89311b034438811
private def rowZ18 := mkRow Z 18 0x2a6ced91b0b6133cd6dac3556aa649a7b4c692d24c3343680d
private def rowY116 := mkRow Y 116 0x4c997122624c09792ee1c4b49612b255c289492824e49b8312524848c917022424809
private def z16 := 0xa20e4108090
private def rowZ13 := mkRow Z 13 0x579a332e63c4768b2fe5ccb395f0bd96ca794326e4bc1762b23e44c839
private def rowY124 := mkRow Y 124 0x97b1f63443d7faef5beb6867abf55ea7d4d08f4fe9bd2fa5a09e8fd17a1f43403d
private def z8 := 0x15d68acc896b155fab95690cd56aa7542a720da9551ea25424035
private def pairs4_1 := ([
    fromY 4 rowY0 z4,
    fromZ 4 rowZ2 y2,
    fromZ 4 rowZ0 y4,
    fromZ 4 rowZ125 y7,
    fromY 4 rowY12 z120,
    fromZ 4 rowZ114 y18,
    fromY 4 rowY20 z112,
    fromZ 4 rowZ109 y23,
    fromZ 4 rowZ106 y26,
    fromY 4 rowY28 z104,
    fromY 4 rowY32 z100,
    fromZ 4 rowZ98 y34,
    fromY 4 rowY36 z96,
    fromZ 4 rowZ93 y39,
    fromY 4 rowY44 z88,
    fromZ 4 rowZ85 y47,
    fromZ 4 rowZ82 y50,
    fromY 4 rowY52 z80,
    fromZ 4 rowZ77 y55,
    fromY 4 rowY60 z72,
    fromZ 4 rowZ66 y66,
    fromZ 4 rowZ64 y68,
    fromZ 4 rowZ61 y71,
    fromY 4 rowY76 z56,
    fromZ 4 rowZ50 y82,
    fromY 4 rowY84 z48,
    fromZ 4 rowZ45 y87,
    fromZ 4 rowZ42 y90,
    fromY 4 rowY92 z40,
    fromY 4 rowY96 z36,
    fromZ 4 rowZ34 y98,
    fromY 4 rowY100 z32,
    fromZ 4 rowZ29 y103,
    fromY 4 rowY108 z24,
    fromZ 4 rowZ21 y111,
    fromZ 4 rowZ18 y114,
    fromY 4 rowY116 z16,
    fromZ 4 rowZ13 y119,
    fromY 4 rowY124 z8] : List (Strip pairRep 4))
private def rowY4 := mkRow Y 4 0x4c19031060c401782e05a0b18602b0540a41430804e0981282460808c11021040c001
private def rowY68 := mkRow Y 68 0x4e194326230c217c2e85cc361642b8550a984c2884f09a1330584908e114226030821
private def pairs12_1 := ([
    fromY 12 rowY0 z12,
    fromY 12 rowY4 z8,
    fromZ 12 rowZ2 y10,
    fromZ 12 rowZ0 y12,
    fromZ 12 rowZ125 y15,
    fromY 12 rowY20 z120,
    fromZ 12 rowZ114 y26,
    fromY 12 rowY28 z112,
    fromZ 12 rowZ109 y31,
    fromY 12 rowY32 z108,
    fromZ 12 rowZ106 y34,
    fromY 12 rowY36 z104,
    fromZ 12 rowZ98 y42,
    fromY 12 rowY44 z96,
    fromZ 12 rowZ93 y47,
    fromY 12 rowY52 z88,
    fromZ 12 rowZ85 y55,
    fromZ 12 rowZ82 y58,
    fromY 12 rowY60 z80,
    fromZ 12 rowZ77 y63,
    fromY 12 rowY68 z72,
    fromZ 12 rowZ66 y74,
    fromZ 12 rowZ64 y76,
    fromZ 12 rowZ61 y79,
    fromY 12 rowY84 z56,
    fromZ 12 rowZ50 y90,
    fromY 12 rowY92 z48,
    fromZ 12 rowZ45 y95,
    fromY 12 rowY96 z44,
    fromZ 12 rowZ42 y98,
    fromY 12 rowY100 z40,
    fromZ 12 rowZ34 y106,
    fromY 12 rowY108 z32,
    fromZ 12 rowZ29 y111,
    fromY 12 rowY116 z24,
    fromZ 12 rowZ21 y119,
    fromZ 12 rowZ18 y122,
    fromY 12 rowY124 z16,
    fromZ 12 rowZ13 y127] : List (Strip pairRep 12))
private def pairs20_1 := ([
    fromY 20 rowY0 z20,
    fromZ 20 rowZ18 y2,
    fromY 20 rowY4 z16,
    fromZ 20 rowZ13 y7,
    fromY 20 rowY12 z8,
    fromZ 20 rowZ2 y18,
    fromZ 20 rowZ0 y20,
    fromZ 20 rowZ125 y23,
    fromY 20 rowY28 z120,
    fromY 20 rowY32 z116,
    fromZ 20 rowZ114 y34,
    fromY 20 rowY36 z112,
    fromZ 20 rowZ109 y39,
    fromZ 20 rowZ106 y42,
    fromY 20 rowY44 z104,
    fromZ 20 rowZ98 y50,
    fromY 20 rowY52 z96,
    fromZ 20 rowZ93 y55,
    fromY 20 rowY60 z88,
    fromZ 20 rowZ85 y63,
    fromZ 20 rowZ82 y66,
    fromY 20 rowY68 z80,
    fromZ 20 rowZ77 y71,
    fromY 20 rowY76 z72,
    fromZ 20 rowZ66 y82,
    fromZ 20 rowZ64 y84,
    fromZ 20 rowZ61 y87,
    fromY 20 rowY92 z56,
    fromY 20 rowY96 z52,
    fromZ 20 rowZ50 y98,
    fromY 20 rowY100 z48,
    fromZ 20 rowZ45 y103,
    fromZ 20 rowZ42 y106,
    fromY 20 rowY108 z40,
    fromZ 20 rowZ34 y114,
    fromY 20 rowY116 z32,
    fromZ 20 rowZ29 y119,
    fromY 20 rowY124 z24,
    fromZ 20 rowZ21 y127] : List (Strip pairRep 20))
private def pairs28_1 := ([
    fromY 28 rowY0 z28,
    fromY 28 rowY4 z24,
    fromZ 28 rowZ21 y7,
    fromZ 28 rowZ18 y10,
    fromY 28 rowY12 z16,
    fromZ 28 rowZ13 y15,
    fromY 28 rowY20 z8,
    fromZ 28 rowZ2 y26,
    fromZ 28 rowZ0 y28,
    fromZ 28 rowZ125 y31,
    fromY 28 rowY32 z124,
    fromY 28 rowY36 z120,
    fromZ 28 rowZ114 y42,
    fromY 28 rowY44 z112,
    fromZ 28 rowZ109 y47,
    fromZ 28 rowZ106 y50,
    fromY 28 rowY52 z104,
    fromZ 28 rowZ98 y58,
    fromY 28 rowY60 z96,
    fromZ 28 rowZ93 y63,
    fromY 28 rowY68 z88,
    fromZ 28 rowZ85 y71,
    fromZ 28 rowZ82 y74,
    fromY 28 rowY76 z80,
    fromZ 28 rowZ77 y79,
    fromY 28 rowY84 z72,
    fromZ 28 rowZ66 y90,
    fromZ 28 rowZ64 y92,
    fromZ 28 rowZ61 y95,
    fromY 28 rowY96 z60,
    fromY 28 rowY100 z56,
    fromZ 28 rowZ50 y106,
    fromY 28 rowY108 z48,
    fromZ 28 rowZ45 y111,
    fromZ 28 rowZ42 y114,
    fromY 28 rowY116 z40,
    fromZ 28 rowZ34 y122,
    fromY 28 rowY124 z32,
    fromZ 28 rowZ29 y127] : List (Strip pairRep 28))
private def pairs36_1 := ([
    fromY 36 rowY0 z36,
    fromZ 36 rowZ34 y2,
    fromY 36 rowY4 z32,
    fromZ 36 rowZ29 y7,
    fromY 36 rowY12 z24,
    fromZ 36 rowZ21 y15,
    fromZ 36 rowZ18 y18,
    fromY 36 rowY20 z16,
    fromZ 36 rowZ13 y23,
    fromY 36 rowY28 z8,
    fromY 36 rowY32 z4,
    fromZ 36 rowZ2 y34,
    fromZ 36 rowZ0 y36,
    fromZ 36 rowZ125 y39,
    fromY 36 rowY44 z120,
    fromZ 36 rowZ114 y50,
    fromY 36 rowY52 z112,
    fromZ 36 rowZ109 y55,
    fromZ 36 rowZ106 y58,
    fromY 36 rowY60 z104,
    fromZ 36 rowZ98 y66,
    fromY 36 rowY68 z96,
    fromZ 36 rowZ93 y71,
    fromY 36 rowY76 z88,
    fromZ 36 rowZ85 y79,
    fromZ 36 rowZ82 y82,
    fromY 36 rowY84 z80,
    fromZ 36 rowZ77 y87,
    fromY 36 rowY92 z72,
    fromY 36 rowY96 z68,
    fromZ 36 rowZ66 y98,
    fromZ 36 rowZ64 y100,
    fromZ 36 rowZ61 y103,
    fromY 36 rowY108 z56,
    fromZ 36 rowZ50 y114,
    fromY 36 rowY116 z48,
    fromZ 36 rowZ45 y119,
    fromZ 36 rowZ42 y122,
    fromY 36 rowY124 z40] : List (Strip pairRep 36))
private def pairs44_1 := ([
    fromY 44 rowY0 z44,
    fromZ 44 rowZ42 y2,
    fromY 44 rowY4 z40,
    fromZ 44 rowZ34 y10,
    fromY 44 rowY12 z32,
    fromZ 44 rowZ29 y15,
    fromY 44 rowY20 z24,
    fromZ 44 rowZ21 y23,
    fromZ 44 rowZ18 y26,
    fromY 44 rowY28 z16,
    fromZ 44 rowZ13 y31,
    fromY 44 rowY32 z12,
    fromY 44 rowY36 z8,
    fromZ 44 rowZ2 y42,
    fromZ 44 rowZ0 y44,
    fromZ 44 rowZ125 y47,
    fromY 44 rowY52 z120,
    fromZ 44 rowZ114 y58,
    fromY 44 rowY60 z112,
    fromZ 44 rowZ109 y63,
    fromZ 44 rowZ106 y66,
    fromY 44 rowY68 z104,
    fromZ 44 rowZ98 y74,
    fromY 44 rowY76 z96,
    fromZ 44 rowZ93 y79,
    fromY 44 rowY84 z88,
    fromZ 44 rowZ85 y87,
    fromZ 44 rowZ82 y90,
    fromY 44 rowY92 z80,
    fromZ 44 rowZ77 y95,
    fromY 44 rowY96 z76,
    fromY 44 rowY100 z72,
    fromZ 44 rowZ66 y106,
    fromZ 44 rowZ64 y108,
    fromZ 44 rowZ61 y111,
    fromY 44 rowY116 z56,
    fromZ 44 rowZ50 y122,
    fromY 44 rowY124 z48,
    fromZ 44 rowZ45 y127] : List (Strip pairRep 44))
private def pairs52_1 := ([
    fromY 52 rowY0 z52,
    fromZ 52 rowZ50 y2,
    fromY 52 rowY4 z48,
    fromZ 52 rowZ45 y7,
    fromZ 52 rowZ42 y10,
    fromY 52 rowY12 z40,
    fromZ 52 rowZ34 y18,
    fromY 52 rowY20 z32,
    fromZ 52 rowZ29 y23,
    fromY 52 rowY28 z24,
    fromZ 52 rowZ21 y31,
    fromY 52 rowY32 z20,
    fromZ 52 rowZ18 y34,
    fromY 52 rowY36 z16,
    fromZ 52 rowZ13 y39,
    fromY 52 rowY44 z8,
    fromZ 52 rowZ2 y50,
    fromZ 52 rowZ0 y52,
    fromZ 52 rowZ125 y55,
    fromY 52 rowY60 z120,
    fromZ 52 rowZ114 y66,
    fromY 52 rowY68 z112,
    fromZ 52 rowZ109 y71,
    fromZ 52 rowZ106 y74,
    fromY 52 rowY76 z104,
    fromZ 52 rowZ98 y82,
    fromY 52 rowY84 z96,
    fromZ 52 rowZ93 y87,
    fromY 52 rowY92 z88,
    fromZ 52 rowZ85 y95,
    fromY 52 rowY96 z84,
    fromZ 52 rowZ82 y98,
    fromY 52 rowY100 z80,
    fromZ 52 rowZ77 y103,
    fromY 52 rowY108 z72,
    fromZ 52 rowZ66 y114,
    fromZ 52 rowZ64 y116,
    fromZ 52 rowZ61 y119,
    fromY 52 rowY124 z56] : List (Strip pairRep 52))
private def pairs60_1 := ([
    fromY 60 rowY0 z60,
    fromY 60 rowY4 z56,
    fromZ 60 rowZ50 y10,
    fromY 60 rowY12 z48,
    fromZ 60 rowZ45 y15,
    fromZ 60 rowZ42 y18,
    fromY 60 rowY20 z40,
    fromZ 60 rowZ34 y26,
    fromY 60 rowY28 z32,
    fromZ 60 rowZ29 y31,
    fromY 60 rowY32 z28,
    fromY 60 rowY36 z24,
    fromZ 60 rowZ21 y39,
    fromZ 60 rowZ18 y42,
    fromY 60 rowY44 z16,
    fromZ 60 rowZ13 y47,
    fromY 60 rowY52 z8,
    fromZ 60 rowZ2 y58,
    fromZ 60 rowZ0 y60,
    fromZ 60 rowZ125 y63,
    fromY 60 rowY68 z120,
    fromZ 60 rowZ114 y74,
    fromY 60 rowY76 z112,
    fromZ 60 rowZ109 y79,
    fromZ 60 rowZ106 y82,
    fromY 60 rowY84 z104,
    fromZ 60 rowZ98 y90,
    fromY 60 rowY92 z96,
    fromZ 60 rowZ93 y95,
    fromY 60 rowY96 z92,
    fromY 60 rowY100 z88,
    fromZ 60 rowZ85 y103,
    fromZ 60 rowZ82 y106,
    fromY 60 rowY108 z80,
    fromZ 60 rowZ77 y111,
    fromY 60 rowY116 z72,
    fromZ 60 rowZ66 y122,
    fromZ 60 rowZ64 y124,
    fromZ 60 rowZ61 y127] : List (Strip pairRep 60))
private def pairs68_1 := ([
    fromY 68 rowY0 z68,
    fromZ 68 rowZ66 y2,
    fromZ 68 rowZ64 y4,
    fromZ 68 rowZ61 y7,
    fromY 68 rowY12 z56,
    fromZ 68 rowZ50 y18,
    fromY 68 rowY20 z48,
    fromZ 68 rowZ45 y23,
    fromZ 68 rowZ42 y26,
    fromY 68 rowY28 z40,
    fromY 68 rowY32 z36,
    fromZ 68 rowZ34 y34,
    fromY 68 rowY36 z32,
    fromZ 68 rowZ29 y39,
    fromY 68 rowY44 z24,
    fromZ 68 rowZ21 y47,
    fromZ 68 rowZ18 y50,
    fromY 68 rowY52 z16,
    fromZ 68 rowZ13 y55,
    fromY 68 rowY60 z8,
    fromZ 68 rowZ2 y66,
    fromZ 68 rowZ0 y68,
    fromZ 68 rowZ125 y71,
    fromY 68 rowY76 z120,
    fromZ 68 rowZ114 y82,
    fromY 68 rowY84 z112,
    fromZ 68 rowZ109 y87,
    fromZ 68 rowZ106 y90,
    fromY 68 rowY92 z104,
    fromY 68 rowY96 z100,
    fromZ 68 rowZ98 y98,
    fromY 68 rowY100 z96,
    fromZ 68 rowZ93 y103,
    fromY 68 rowY108 z88,
    fromZ 68 rowZ85 y111,
    fromZ 68 rowZ82 y114,
    fromY 68 rowY116 z80,
    fromZ 68 rowZ77 y119,
    fromY 68 rowY124 z72] : List (Strip pairRep 68))
private def pairs76_1 := ([
    fromY 76 rowY0 z76,
    fromY 76 rowY4 z72,
    fromZ 76 rowZ66 y10,
    fromZ 76 rowZ64 y12,
    fromZ 76 rowZ61 y15,
    fromY 76 rowY20 z56,
    fromZ 76 rowZ50 y26,
    fromY 76 rowY28 z48,
    fromZ 76 rowZ45 y31,
    fromY 76 rowY32 z44,
    fromZ 76 rowZ42 y34,
    fromY 76 rowY36 z40,
    fromZ 76 rowZ34 y42,
    fromY 76 rowY44 z32,
    fromZ 76 rowZ29 y47,
    fromY 76 rowY52 z24,
    fromZ 76 rowZ21 y55,
    fromZ 76 rowZ18 y58,
    fromY 76 rowY60 z16,
    fromZ 76 rowZ13 y63,
    fromY 76 rowY68 z8,
    fromZ 76 rowZ2 y74,
    fromZ 76 rowZ0 y76,
    fromZ 76 rowZ125 y79,
    fromY 76 rowY84 z120,
    fromZ 76 rowZ114 y90,
    fromY 76 rowY92 z112,
    fromZ 76 rowZ109 y95,
    fromY 76 rowY96 z108,
    fromZ 76 rowZ106 y98,
    fromY 76 rowY100 z104,
    fromZ 76 rowZ98 y106,
    fromY 76 rowY108 z96,
    fromZ 76 rowZ93 y111,
    fromY 76 rowY116 z88,
    fromZ 76 rowZ85 y119,
    fromZ 76 rowZ82 y122,
    fromY 76 rowY124 z80,
    fromZ 76 rowZ77 y127] : List (Strip pairRep 76))
private def pairs84_1 := ([
    fromY 84 rowY0 z84,
    fromZ 84 rowZ82 y2,
    fromY 84 rowY4 z80,
    fromZ 84 rowZ77 y7,
    fromY 84 rowY12 z72,
    fromZ 84 rowZ66 y18,
    fromZ 84 rowZ64 y20,
    fromZ 84 rowZ61 y23,
    fromY 84 rowY28 z56,
    fromY 84 rowY32 z52,
    fromZ 84 rowZ50 y34,
    fromY 84 rowY36 z48,
    fromZ 84 rowZ45 y39,
    fromZ 84 rowZ42 y42,
    fromY 84 rowY44 z40,
    fromZ 84 rowZ34 y50,
    fromY 84 rowY52 z32,
    fromZ 84 rowZ29 y55,
    fromY 84 rowY60 z24,
    fromZ 84 rowZ21 y63,
    fromZ 84 rowZ18 y66,
    fromY 84 rowY68 z16,
    fromZ 84 rowZ13 y71,
    fromY 84 rowY76 z8,
    fromZ 84 rowZ2 y82,
    fromZ 84 rowZ0 y84,
    fromZ 84 rowZ125 y87,
    fromY 84 rowY92 z120,
    fromY 84 rowY96 z116,
    fromZ 84 rowZ114 y98,
    fromY 84 rowY100 z112,
    fromZ 84 rowZ109 y103,
    fromZ 84 rowZ106 y106,
    fromY 84 rowY108 z104,
    fromZ 84 rowZ98 y114,
    fromY 84 rowY116 z96,
    fromZ 84 rowZ93 y119,
    fromY 84 rowY124 z88,
    fromZ 84 rowZ85 y127] : List (Strip pairRep 84))
private def pairs92_1 := ([
    fromY 92 rowY0 z92,
    fromY 92 rowY4 z88,
    fromZ 92 rowZ85 y7,
    fromZ 92 rowZ82 y10,
    fromY 92 rowY12 z80,
    fromZ 92 rowZ77 y15,
    fromY 92 rowY20 z72,
    fromZ 92 rowZ66 y26,
    fromZ 92 rowZ64 y28,
    fromZ 92 rowZ61 y31,
    fromY 92 rowY32 z60,
    fromY 92 rowY36 z56,
    fromZ 92 rowZ50 y42,
    fromY 92 rowY44 z48,
    fromZ 92 rowZ45 y47,
    fromZ 92 rowZ42 y50,
    fromY 92 rowY52 z40,
    fromZ 92 rowZ34 y58,
    fromY 92 rowY60 z32,
    fromZ 92 rowZ29 y63,
    fromY 92 rowY68 z24,
    fromZ 92 rowZ21 y71,
    fromZ 92 rowZ18 y74,
    fromY 92 rowY76 z16,
    fromZ 92 rowZ13 y79,
    fromY 92 rowY84 z8,
    fromZ 92 rowZ2 y90,
    fromZ 92 rowZ0 y92,
    fromZ 92 rowZ125 y95,
    fromY 92 rowY96 z124,
    fromY 92 rowY100 z120,
    fromZ 92 rowZ114 y106,
    fromY 92 rowY108 z112,
    fromZ 92 rowZ109 y111,
    fromZ 92 rowZ106 y114,
    fromY 92 rowY116 z104,
    fromZ 92 rowZ98 y122,
    fromY 92 rowY124 z96,
    fromZ 92 rowZ93 y127] : List (Strip pairRep 92))
private def pairs100_1 := ([
    fromY 100 rowY0 z100,
    fromZ 100 rowZ98 y2,
    fromY 100 rowY4 z96,
    fromZ 100 rowZ93 y7,
    fromY 100 rowY12 z88,
    fromZ 100 rowZ85 y15,
    fromZ 100 rowZ82 y18,
    fromY 100 rowY20 z80,
    fromZ 100 rowZ77 y23,
    fromY 100 rowY28 z72,
    fromY 100 rowY32 z68,
    fromZ 100 rowZ66 y34,
    fromZ 100 rowZ64 y36,
    fromZ 100 rowZ61 y39,
    fromY 100 rowY44 z56,
    fromZ 100 rowZ50 y50,
    fromY 100 rowY52 z48,
    fromZ 100 rowZ45 y55,
    fromZ 100 rowZ42 y58,
    fromY 100 rowY60 z40,
    fromZ 100 rowZ34 y66,
    fromY 100 rowY68 z32,
    fromZ 100 rowZ29 y71,
    fromY 100 rowY76 z24,
    fromZ 100 rowZ21 y79,
    fromZ 100 rowZ18 y82,
    fromY 100 rowY84 z16,
    fromZ 100 rowZ13 y87,
    fromY 100 rowY92 z8,
    fromY 100 rowY96 z4,
    fromZ 100 rowZ2 y98,
    fromZ 100 rowZ0 y100,
    fromZ 100 rowZ125 y103,
    fromY 100 rowY108 z120,
    fromZ 100 rowZ114 y114,
    fromY 100 rowY116 z112,
    fromZ 100 rowZ109 y119,
    fromZ 100 rowZ106 y122,
    fromY 100 rowY124 z104] : List (Strip pairRep 100))
private def pairs108_1 := ([
    fromY 108 rowY0 z108,
    fromZ 108 rowZ106 y2,
    fromY 108 rowY4 z104,
    fromZ 108 rowZ98 y10,
    fromY 108 rowY12 z96,
    fromZ 108 rowZ93 y15,
    fromY 108 rowY20 z88,
    fromZ 108 rowZ85 y23,
    fromZ 108 rowZ82 y26,
    fromY 108 rowY28 z80,
    fromZ 108 rowZ77 y31,
    fromY 108 rowY32 z76,
    fromY 108 rowY36 z72,
    fromZ 108 rowZ66 y42,
    fromZ 108 rowZ64 y44,
    fromZ 108 rowZ61 y47,
    fromY 108 rowY52 z56,
    fromZ 108 rowZ50 y58,
    fromY 108 rowY60 z48,
    fromZ 108 rowZ45 y63,
    fromZ 108 rowZ42 y66,
    fromY 108 rowY68 z40,
    fromZ 108 rowZ34 y74,
    fromY 108 rowY76 z32,
    fromZ 108 rowZ29 y79,
    fromY 108 rowY84 z24,
    fromZ 108 rowZ21 y87,
    fromZ 108 rowZ18 y90,
    fromY 108 rowY92 z16,
    fromZ 108 rowZ13 y95,
    fromY 108 rowY96 z12,
    fromY 108 rowY100 z8,
    fromZ 108 rowZ2 y106,
    fromZ 108 rowZ0 y108,
    fromZ 108 rowZ125 y111,
    fromY 108 rowY116 z120,
    fromZ 108 rowZ114 y122,
    fromY 108 rowY124 z112,
    fromZ 108 rowZ109 y127] : List (Strip pairRep 108))
private def pairs116_1 := ([
    fromY 116 rowY0 z116,
    fromZ 116 rowZ114 y2,
    fromY 116 rowY4 z112,
    fromZ 116 rowZ109 y7,
    fromZ 116 rowZ106 y10,
    fromY 116 rowY12 z104,
    fromZ 116 rowZ98 y18,
    fromY 116 rowY20 z96,
    fromZ 116 rowZ93 y23,
    fromY 116 rowY28 z88,
    fromZ 116 rowZ85 y31,
    fromY 116 rowY32 z84,
    fromZ 116 rowZ82 y34,
    fromY 116 rowY36 z80,
    fromZ 116 rowZ77 y39,
    fromY 116 rowY44 z72,
    fromZ 116 rowZ66 y50,
    fromZ 116 rowZ64 y52,
    fromZ 116 rowZ61 y55,
    fromY 116 rowY60 z56,
    fromZ 116 rowZ50 y66,
    fromY 116 rowY68 z48,
    fromZ 116 rowZ45 y71,
    fromZ 116 rowZ42 y74,
    fromY 116 rowY76 z40,
    fromZ 116 rowZ34 y82,
    fromY 116 rowY84 z32,
    fromZ 116 rowZ29 y87,
    fromY 116 rowY92 z24,
    fromZ 116 rowZ21 y95,
    fromY 116 rowY96 z20,
    fromZ 116 rowZ18 y98,
    fromY 116 rowY100 z16,
    fromZ 116 rowZ13 y103,
    fromY 116 rowY108 z8,
    fromZ 116 rowZ2 y114,
    fromZ 116 rowZ0 y116,
    fromZ 116 rowZ125 y119,
    fromY 116 rowY124 z120] : List (Strip pairRep 116))
private def pairs124_1 := ([
    fromY 124 rowY0 z124,
    fromY 124 rowY4 z120,
    fromZ 124 rowZ114 y10,
    fromY 124 rowY12 z112,
    fromZ 124 rowZ109 y15,
    fromZ 124 rowZ106 y18,
    fromY 124 rowY20 z104,
    fromZ 124 rowZ98 y26,
    fromY 124 rowY28 z96,
    fromZ 124 rowZ93 y31,
    fromY 124 rowY32 z92,
    fromY 124 rowY36 z88,
    fromZ 124 rowZ85 y39,
    fromZ 124 rowZ82 y42,
    fromY 124 rowY44 z80,
    fromZ 124 rowZ77 y47,
    fromY 124 rowY52 z72,
    fromZ 124 rowZ66 y58,
    fromZ 124 rowZ64 y60,
    fromZ 124 rowZ61 y63,
    fromY 124 rowY68 z56,
    fromZ 124 rowZ50 y74,
    fromY 124 rowY76 z48,
    fromZ 124 rowZ45 y79,
    fromZ 124 rowZ42 y82,
    fromY 124 rowY84 z40,
    fromZ 124 rowZ34 y90,
    fromY 124 rowY92 z32,
    fromZ 124 rowZ29 y95,
    fromY 124 rowY96 z28,
    fromY 124 rowY100 z24,
    fromZ 124 rowZ21 y103,
    fromZ 124 rowZ18 y106,
    fromY 124 rowY108 z16,
    fromZ 124 rowZ13 y111,
    fromY 124 rowY116 z8,
    fromZ 124 rowZ2 y122,
    fromZ 124 rowZ0 y124,
    fromZ 124 rowZ125 y127] : List (Strip pairRep 124))
private def rows4 := ([
    shiftX 4 pairs4_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 4 pairs124_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 4 pairs108_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 4 pairs92_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 4 pairs76_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 4 pairs68_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 4 pairs60_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 4 pairs44_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 4 pairs28_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 4 pairs12_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 4))
private def rows12 := ([
    shiftX 12 pairs12_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 12 pairs4_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 12 pairs116_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 12 pairs100_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 12 pairs84_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 12 pairs76_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 12 pairs68_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 12 pairs52_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 12 pairs36_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 12 pairs20_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 12))
private def rows20 := ([
    shiftX 20 pairs20_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 20 pairs12_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 20 pairs124_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 20 pairs108_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 20 pairs92_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 20 pairs84_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 20 pairs76_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 20 pairs60_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 20 pairs44_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 20 pairs28_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 20))
private def rows28 := ([
    shiftX 28 pairs28_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 28 pairs20_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 28 pairs4_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 28 pairs116_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 28 pairs100_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 28 pairs92_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 28 pairs84_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 28 pairs68_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 28 pairs52_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 28 pairs36_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 28))
private def rows36 := ([
    shiftX 36 pairs36_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 36 pairs28_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 36 pairs12_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 36 pairs124_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 36 pairs108_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 36 pairs100_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 36 pairs92_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 36 pairs76_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 36 pairs60_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 36 pairs44_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 36))
private def rows44 := ([
    shiftX 44 pairs44_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 44 pairs36_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 44 pairs20_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 44 pairs4_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 44 pairs116_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 44 pairs108_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 44 pairs100_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 44 pairs84_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 44 pairs68_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 44 pairs52_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 44))
private def rows52 := ([
    shiftX 52 pairs52_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 52 pairs44_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 52 pairs28_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 52 pairs12_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 52 pairs124_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 52 pairs116_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 52 pairs108_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 52 pairs92_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 52 pairs76_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 52 pairs60_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 52))
private def rows60 := ([
    shiftX 60 pairs60_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 60 pairs52_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 60 pairs36_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 60 pairs20_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 60 pairs4_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 60 pairs124_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 60 pairs116_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 60 pairs100_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 60 pairs84_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 60 pairs68_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 60))
private def rows68 := ([
    shiftX 68 pairs68_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 68 pairs60_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 68 pairs44_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 68 pairs28_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 68 pairs12_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 68 pairs4_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 68 pairs124_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 68 pairs108_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 68 pairs92_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 68 pairs76_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 68))
private def rows76 := ([
    shiftX 76 pairs76_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 76 pairs68_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 76 pairs52_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 76 pairs36_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 76 pairs20_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 76 pairs12_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 76 pairs4_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 76 pairs116_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 76 pairs100_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 76 pairs84_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 76))
private def rows84 := ([
    shiftX 84 pairs84_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 84 pairs76_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 84 pairs60_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 84 pairs44_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 84 pairs28_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 84 pairs20_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 84 pairs12_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 84 pairs124_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 84 pairs108_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 84 pairs92_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 84))
private def rows92 := ([
    shiftX 92 pairs92_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 92 pairs84_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 92 pairs68_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 92 pairs52_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 92 pairs36_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 92 pairs28_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 92 pairs20_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 92 pairs4_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 92 pairs116_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 92 pairs100_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 92))
private def rows100 := ([
    shiftX 100 pairs100_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 100 pairs92_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 100 pairs76_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 100 pairs60_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 100 pairs44_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 100 pairs36_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 100 pairs28_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 100 pairs12_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 100 pairs124_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 100 pairs108_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 100))
private def rows108 := ([
    shiftX 108 pairs108_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 108 pairs100_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 108 pairs84_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 108 pairs68_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 108 pairs52_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 108 pairs44_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 108 pairs36_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 108 pairs20_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 108 pairs4_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 108 pairs116_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 108))
private def rows116 := ([
    shiftX 116 pairs116_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 116 pairs108_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 116 pairs92_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 116 pairs76_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 116 pairs60_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 116 pairs52_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 116 pairs44_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 116 pairs28_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 116 pairs12_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 116 pairs124_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 116))
private def rows124 := ([
    shiftX 124 pairs124_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 124 pairs116_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 124 pairs100_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 124 pairs84_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 124 pairs68_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 124 pairs60_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 124 pairs52_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 124 pairs36_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 124 pairs20_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 124 pairs4_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 124))
private def patch4 := 0x32d66997821a41919c056177f260228f771a021e8c93182c79214300dc9b7dd8092af107100939b49202bc050664148d7e8c8387ab22d10d4c2e8f9825c38a45804ad27f74043a46bcb01e68954684a7b6cd64642d9eee40b2421cdb04495d75902a8a802c800925fb5c076b1410800cb9a89a015542f9e4237a57bba0550e4b1205103a92200e91dfefc01b9a96d000bc8c7bf04787a83186bf97b3d00ada34c0a064923c2e00069b467966b85cad0244a3f48e02852c1c105134a4fc06b61056382811f15e01a00c9c060a9b95e1a86af96b67410dc6365a3af2690c000ee9b229843234ad9c2bae4b9a80a4642a3f0d2352eba82b702562414817204e089ad12590d8c096280698a9f43025ca60a8427010c9c30c694456d0202bf463c11dde1100154b1720d04904cd4d01d540c7841400604da04d0ed2f70d125d453886ba3febc3588f812c1a849cc480537428ca820b3f64e815b026ab6038d3041d0336569a10a3cbb036c2f81feb4428c82cf0008249946600cf4b8470236641c2e037928196218c984390264928a70077e56a6c0376e6f1a0d5442237014e408a1c27f24db0018d232af601579861400fe49c5dc2306638ce0a908410d035289eab828e2177183046001180688d06f3052852a370029a96e4c0f6c1268e0ae23e85f01c196c0e819e46808855b4930d200331127a023f94c1481f010fcf44f017bdb6033825bbe04756151685fbc0b074272625c9e13b8e93040213649a38058370cdc1588bb0c801fefbad60d473f66e82b50f524046e4c8f5c0a9474d0903d481a92869306d7f806018eeac0a605c1bf026e8731b841f3e0b900cf1ef4b22190e0b2704b12554e82040c4c900a4a478b607f0f797002ce89ae2820fbe10f804fe598501aa665c9505651103e028c01082415344d2c63473260a704076c31f0511c179d4145916af8062d1944f0b4a435a5824e35c34c0bd6368d812812b4a2055c21c390209180c1c15649d09e08cee58b704c70833f0142105e54217a3fbb406a105dc101c4942538620ba251414dc1234600d92b8bb0867940a4802493aecc0a524090419e44223102d88e01a85fca93b301454b4bac05251fc9b04d260e1b819e44e0fc26da3db4e108c75fa2151310ef9015db24c3c014a4babe0a6082c71053029ebc811ac55770103c7fe10036e7939201e19129a1452828ec8077242a8649c4ad92502001d7ce82978a163008623fa5e08c8376c901c192a4f040abc3b7014c851aee23700bfa4044f72e3d00571e3e600721e857409284a693051805ee38203b0699410d10ed6a017ea5b6f03e4738ea023d34f450258e479ea140d0e2100c6f6ce5281ab42e1b815048000007fcc924b032908baf029696f408147c123261642efe4c02ef834e480b14547b86e560497e06e90744505321e68b8190427534531d63a0e18c074e940d3a20a0b859b3f07740a454a6760a781d48301968c2d4828024a2780442478e209d8a144203b86dd1709d2977c6804224612023b4ff26501d172969802948f09c289239874201d230b00c876368e828b1e70002f819c4740868de123049660a8581eba80ae8139d1d29a09ec904d108a08770a003fc891f013ed121be0a622503b0bbb720f182719ee6581365182f408f86a665033f4e980819eae1b502d04d365c003709a2a020a8ca680a4baff19c2d69fc27a02871b13803b52b3820a8a9334140becb3e9008e41ae870a59866cb81d132f970053a3b04005150b17d1a9c65b6c04ec450590229611c3817b4d41f804b82670980a3b8ab30131d232ba04e62d36903b0766b08629b412e000962239408882f2a401b08cc5a81ac0e2ca001a1d0576008b1d0630963854f70a761655d409b218aba04791481603cd75484816438e9b834580391e013cb9b2a01340f3c18231022a0426521b36e09a861d9e12b5830af02482a258009b5bf52c09b66917204566505e027f8304c027b09b6d411d51a0630d091f82a81ed3a20f00d71c440e15ac45f4300018d23a02789344f013647cb4c18c4b05a30c7e4e0e101a3bdb5680978baea809c46f12104166d44a093613cd5832c54396609f2628510245862a30904c305ec134057b8215b2dca6f0cdf358988d7991dcdc026d4be740130a1f3f0b027a8dd066c9565d806ea271c0030ec92f21348740f0827398f4200e541edfc096e2d1ea13337ec12864f13b8142ae421e8e059662b330cce34eb080b741579073f86605200c51785202d83af91844242e6d82d31ca3c40940a4c35007a8b81b846a16bda807e56561206e4c026c045b3eb13024b08584c229912e9c12b44ff660a137971a01114284e031a94632c16c2c9e4f04d33368d00ce1b2d500bd1ea33005dca8ed80b3135f81825884a7440b8dc5456097431db503412b38300f52b7c244dd52ed6c36f4c9234045a0972a893dc1f1cc2d45015c208f2919a30ce92043c89393a38d800a57adfc049ad2a9d0aef7e66680c3b9a9e42a4a0a0f001971246e04175a8de8029357afc01d2240621480d728b046416b1a851d3899740f6492d58080a9d22304a546809025c9c43d403e61924004c0efdfd0bfa5a0ef09dfa8795c028617a6404ea99afb04dc10a25805e4353cc24f21a184184e04e6d0cb7286a685f934706013409809603a8eb23c03967125a01193f35fc0a4dff8741656f1c551474282f68010c362680ef9b40621220ed2400493426740096139d281234c0320081424a740498346a90042c301604a5d8cd0c000d0c058044537302059503dbdc26100d692006a85b2d0beb47f1a88ee898cf8223e160020688b1a68041a550c8012d3fe1680f05753aa025ce126700d76435f01a938f47c265a0e89c093c77c280472006f186232874f025d53b608191c83c64049e3aa2a023f2253940fe8a7cca138704c5d00ff7b4f2025886044025a20d07000e61bf4803cc4dd11864a99243c0c81d781a085499d99003584009000a229c6c10552d38e072cd8c20041c5a26085f22747e4441d0fe2e007706c1a03217484c9100330a002cd9adb4e13ce7cf0d018c788ec01ffa767081244bb9e41716d19341bb1680470a490bc51c2565d6c1003e8fe49704ac0f008848e4073c80fd14f34404682bb1d0a125076c01183ea2f8442a0704a03087731503da5bcb506112b32a04e20b3532029ac8a9804940ea948138bcb48008e87a62c10e6d5e7508eb17f9a81cdaef6e8121cd58d008ea73cf000bb0f59a89a9900aec05bc89e500756bb99600e077eee86409b707c0ec5970dc277e9fdf7044a338d109e5b0f20c219dc844e18be87052017538788024d06c104099dda2b208c08483800a04a97a85a03722742e89970880840a24ce0b0272a0a003312cc980f10de48208d8748540be65c43c82450b232810d92c172080ca452502855894080b435f90865b41ae4200d6c5a8f04394787705a4b6326c0f317221017d447a3401ab20b8a0569b973502ff90239c12b0bae9e0ad157d3000b1bec1f800d9f4a2816f2d000b02a75e92509de08899007814ed6c18bc6f0e202a5758400135b8a66c0ce0e1d260652d0d72040411b0c8226212018104947806138ce75be03c33b512063e8ab2f00bc89558c08c86949d045b3ae1d00013ee2a82494d660e18e40f917145e38c1f80ae93fc4004d0fc5ee0076e8dda09896892309dc2936a80225d0bac18967cc1d03ed4dcaf0597956a7811e43a87c029c12713131d4213d81fc29b06c2b85a631e07640ce570c5934e1601b730455c2d841851a042ac763e0be25681c00c4a72b0003e5ef0ec18a26bc13009a7b662854d3952ac0e015338808822517f01453117e009bb7c7c0313cd50d007cea900f010f746d40a0f2144480ce9a38ea03b6aea8d0b406843b86330fc0e0258ca9dfa15ac1bec310666e90080602b5a98110cdd9340760add39015c60335020d09570050ac1f3401022f30ff04262e6b802320910cc10d8d0a220124732ef0c3c182b200ed212b2406e165cfe026c8d6cf0bf14ce758076bce2b8291db1b5a1056edd5511af53f4b815a119afc0d1150bde08b62e06e01e34555e0003bd0180314026202069284e4014552162a81e518b7e40f58334201392b027b01fc7584c860c2043180955ba2be07ec481d00ace66cc188e1bb606801ad36570006cf28590bb657230012ba1ca8030a4e88e005b08be6b03f84964180da3b21302d8d293f210ae502f403315d4c2805e934bcc0f40f535828745808e0c391268f81919169fc04a9b5ba2120adb1d219a36d0dd81b893c92022b8915e40646ca4ae0ad26b422816a9f89d84b096940202b4ecc8501757586300233be0900ee42242804fccd1a9097e3176d01a820f8840f350d2ee0270d85d6041e38a2e804e3388682e9957904052493e6b043b164640a0a9da1100e51610c802f49d29600725c532854eb5f37010050312e048ad4d82020571e58007aaaba082419be330184837d280b0126f3f81bf19a86410d47a14607f473d250322540e9815bb13668219c61dda07126360e042d1ee6802108f845006e9b7aea07ca5f58c02f2606b584a8b8e4e00c099601e03c2e34bc09162eb6c06079bb1f40309d60ae15786ce8004070f8b8020504a5a00ed14007c0764a0c37014f061710083a16acc2078905c21170662d0039a2fef6891c20fa282a31ad0ce130650acf00ec71a9180c6b2c7982d61649c0117ce7c3a090e7362481a20cd9240619c8050074a9d0a3001654b3781b62be0e40fbc66aec06a666e1a0b52592690017b6664400e1c522c0048d11d00a8e606cc81749c89300915b006415e0bb94704042507480a4b8d0380681c182a058057e75027068c7081671289d40b60bfcc6063a1e65608f824b6501f50735904c197223e082800c7e033856699808e0a2b380ae98328c1054bc625040d04c61807db3f6e80c147e4b0157818e8012f943f0884e4813aec0d116288a069cadc9801246dc9501d6a203c808c89dd36081233c2001846d87785cc2571f827b98837806c2711da00135931e01ec9d00e00849ae052077872133084c654e881f107a5387018390462526c1d4b01a74953606020a30680ce5610b007f01ccef038a47889047d33e674204075d8807fa3a85103ef20c7281c8a0853009dd43c1010fcd6d5d00c16de8001ef14a3fc2f38de940178e0417b01a76c45801d31b157407c18a33207f00aca300366d4868046b7a0700fec220780508af5c103ce2689a81ca19c6240a498f81615ae0ee5d0ab1538e081f70b22f8057c0a56a02b4542a703b91b0bb0162ac9590047042d6e174c00da20a1a67e53017e2ce33020a12acd005788720f00a26a49d886d3007782351b317a05f86561b03d20769600e7b036a026f5902ee15c67021d0b4b4e67a01e78f444427fd55bfa07308584410836c46d00e0156a480ba16e8bc0118b7603083d0ad5a04453365e04f881914a17187d10c03e40f031052a32407028619719a27b64183b032e4fc8600d8009a780c1c2c458117cd70c002c84b4e6049a34f3a82c9c1bc28164636a10020066e228092b4f3882f782802e06929d06203913c67009e88d32c42e2d0581a1332cc12503cc1dc5b857b2b928009b98681a02d44f2930102049530578ab234c0658a2d1607744c8e5014a6925c0125b1619c0d440a3be0046d601e03c30a47c01bc12165803d1a617605de18e280bce0a03e0109b2409c0de0b5ae4139c8aa3e138438a8180879f19b008943f4ec06ac9101d08404133401d99372e8059d41c341676970a3039e14ca501939ca6b00a48e7c3627046b51013743b47f81bd1265d824dcc64fa040cbe93c0a292972f81aca2d03809e177050011cbb9b4011867c33018a1097bc0de0f602006329351c02a0450eb004b0e0a400bf8feb42171c3d536008f31f3d0086b362640a195c262261699ceb02715ce20015113a8a0053d8b24605783b2210355358a3009b2917e4079573296204462e7409626500c84219539f40ea85e03601d4cc81909ec54cd9059b0d36ec0959728d614b6b70b2007d61ea104f7a9270440d599034021cca83f1360286ab81ae1984a406bd7ea2c048cb68e300466308e841093c9e80c852209a01ac162811389240628138a556b001dd0348a0454999c603862bc0304a08a59e00dfcb88d814b22ea3e03064728200242e661c0cc90f104065c3e1a709936201b80763183540cc8ef24404181625503970b440848731e1202cc09d320141ebb089082637b2c00fcad04e02df8b002210029ddff089130f31818e9e15182b34264041246c48c100130d33e016b8b57d0005154b960222c586a0a8146cd3006531b06407657a0f806d01193c01d850cd909c090322802fd8b11606f64b876097e60c0280c59f58980a741a42602dc86e1803074780b016d15073c09355a1e415a88a54c099206b3085b09772bc2c5833b64026a959fa0b8201c56852ca8355c0b1060be413f29f9a001573ab1a00faa3a7700135879042132b118c037717057014e9b473c489411c7406626711e00236164d01b98973200c590491a043611e3a01ac5da31813d2336340ce4aa26e12922f25d03413624b04e29029140de44c04803e87360d024657222013f2942940dc07a08a06ba510a9029410301017a22e1f406a1133e406d83e04a01ae5b26f85a90084a807117086e01064f6560adf47e4a013228f3b801b58201406601056e033e34809850f2994a00a3d28a58027625255011c0432c811f9817f8084cbf41c032c54a3600462d12381961ad26c03b94cb360202b0d5201a03c10480f0a7a5fc2851551c606cc0b026093228b2080b199b8a020c17619a06705c0ad035b1ba12006bac551808995681e06a0498140b520766f0075aec1f80d405b19803440823f015a18722808f96d8d80d646304e04ac9952b00a65da3b842b1b28ac2c3c35ae814d49c8d6031624a9f89ac02c12021e569a0e059e325ae00145d03681a48ea1f44cbc8b9ee007487df500725ae760000a836802d40170f6040a02a1d02b822cd8801dad539807d84cc3a03e2a192702db12ccd8945a58058296d3c8100558860fa0b391c05e04ee2af0c80c00cb1de2284a097b01190eb1f012b1717440469492d2068e07020119b2b10b01999141940a68f629404969e00e026c31ad984922ca21c4d0413832067818c8603022f47405731b53b805c8fd3bc0114b2cc401365902380819408a00c54ba0be01520763c08035a4248092a6663c0b88e9126067008c63029546a0e08c5a6f58c4910bbb8c0078b380b018e2890781670556240b18fa0f60668078220b2c1aa17007c1e37bc073d451ce0126891cf081c5943084fa99377004814ca5c05f45e4c809df50476040d28a5840c48709e014e291c5b0a00478ae004e28359804dd5c89c061a2350c
private def patch12 := 0x4da245620346bdb8d02f8309d382692eb86405a5eee280a8c18e28059918c4081d246524c0902639240b1e0a91505873165902b7a152f80eca2b9b218050c401041a4b1880245bc613c148514bfc07d8b62f721c19a21585e3c4b1bc55f0b4226142f1ee1f02ea8d8e98e81b250d42dd91c6bc0b1e0e8a301884b7d680ffcc72801081e4bcc147efbada057837e3c81304a755c12b978c5a24972e8b6045c7ca05026d994a4805be1d54602f31e63e004e9151681014c60d015b0fa92a13572ed5b22f28f4c28167accd801458554ae168adf2e20a80904e484a54d11fc34a95d1ba100721e2c10960fdeb00544a97381309ba0ac00b63a7d40ab188d1b00259caf1012b9ac2fa0a969742e0cd456d0505dbc0b730160c2c8e806751ad2303ba78126026db205403235d018259d6c94c7104b92afb00b5406b3807d9fed8a11033340002ee90e6801cac3559825d2274dc0ada5f8ae03fd7f4ae86408dab980121906d406d65a36e057801e2c863db507640eca13a7212f66c3b512279564c808f265e6c11b9cd2762914106d80c0280a518135bb7b802c1cb9f0603772d87500ce97c6b05f63dd6d8046de06000886f40aa1bd88306482b395404c2d9203c0007f0ffcf90b09373bc00fec4891835b4578e80a808011203b23af9c812545284800da5e8a800f2dab370d37484488113bb6b940b6c76f1c092cce19f0a466b78e8102074ec0102d335c402992d44d051a04f058696a4e2c80d3d5d63e15ad1dcd10020101df82023f505c10b9da2ce0a748886d026e0cdd001600f3e3c351ca02ae1784f25f401c89309f02b10630942b0a0e45805971a13c022292e5a09bec3338c1580238de0aba118a5113c9582a066789b9bc0299ac6660a5c6e56404e65d22e048146583c1061a24760a1c9d8f81340127b5006ec5f86820e9f2d9411b32ac910bcb17d99004244e8ec0eca0b8320aac3a40302096ed8182818968440f65dd3a2069b051b405062c4f8028b9047683534a58ea0a9e410bd03c48140c010123bdf430cd81c9e06151687e028d882ef00092f8d602ff431e2a3944bfd90012053fb9029d9b5230124948c500598a5b4003255598f0210a51af015140b23e081ef407802698ec7d827b8c684c271191e64196e10277042d48b5a029d1643d812f111c3c02e91f9810180389ca0a12b7f68c0b550eeac06930ccd8025d6bb7b069e9631501484b5ad406c0b12f40d3a1aa8c81f730d9cc34f86c9cc01dd0b64f03901a19d05fa3d71400884aff1401eb258a704a43b9260214207af4144cfb23409de551f30d083e0ae0006050e98248617c82130ce2eed12348ea6e805cc8f3a82be62501006ec8671709eb8d4b0024ead663c0dd6052180832b066e00156e98081a2315b1c133d3cae8014922103015f914120220af68482d7e062560a3409d7b0cd81210e0136c545140ace2523200051b19902928bc14013d40b85c5468e60d406f103018032e6d54504c3be3a2c2cadf839a00a90ee1602898b64c0257abf54809241170005343877003f04e956019b321af0067a3d19604551b00f04dc28af8867227a03c0a9a251ee0a5248028045d0015400ccc743e827fa31a5606eefd91d032034d9e00a5935e3028fa321080a4c244cb03437750580d04770cc13a08fb9a0738fb05c03233bb9700c5a80d4853cc2537842d70e5ea045a69e178201b3a7bc00de24ba8000d1f0b60bb27a86802869b404428061fb4809b891511039a655330e2085eac40244feee805930c11208718f80d82908a801814800a13e0322e1eca0c8d5c6928547c027a827ed29e9818d2c6d01042d20b5a013c4472e44e099c4c00986605e402ef820ac00eab60b6031a5938120634b9ace047660c7500f32bfca0139d0d900096e6a9e502781e7b0820c34462c2312388080a243f00f0d052b666818940f390056223b221692fc11f033780e100222b490f014088322809cc729270a478962f826d99d5f034201e20401391a0da0bfe197660c18239d6c54402809e073e79ae20396756bc01f039f17c0589a95c207546fae200ba093c0007c3f29281324603b0038cb871304f61f29980b2c5e2780da5ea24212c6daecb09647ef190d4a08bd4c2529fec521444fc60901df8a01501b9b877800adcdde64022d158e204f60f085828105a05813706f2f804f50c05502938504702690db6640fe9b1a2609e244cea02b67f2c3827e0cc17c21e58fdf203c11242603d971a3a01fe36e154122d4ba24163eaeebf14db2e88e867484c4a80001dacfc02551093a048e308fc84eaa90c7c0ec9cb9f201564136d00a788c978005c532c80fecdfd2428e08c5d803103e9818226b0a1b00b3e0586400630d17a04ed1c23602689c424c031a053d607d8d611b03407b43e02081f09a40e59d500e176ab6e3d033a267838065c286380aa1e839600fa8574603750297a819eb9f6a009321096417bcdbc57031b1898a82101eb948127d052a2134c4075801835b57e08c243e05c09061200408c4a0977046f4e8b101088b8d3044e8ca6a00714e7cbc0a5d0d9a0845e43b32802be1d90009247896b0c8e4b02000fe382990035e1c10c53ce3734714cd1d66985c538d34453307b98c08f29d8b70465514860462434108029212a5615b0f94020134850718551ae8aa012b85c2d2095278c4a00318547b8132a01c301198c6bc20792012a700df85a0e05a4ba03f401cddd46608c2a5024016857978023323e5700ec8cfd3208be7e9ac033a75661813d3f330c10493fba209823c01200c582c9f82042bb66807d20889a003c0f34e014960765022a29235071953f86c0718686ab00665358080523a590c0bf1dca1e0022ea63e023a80228064c1e609805e912e3028f80b1c60bf84610f018b9dfb480ff507c5000ded529301031a3a209211f4c20005e022e8082a62a370bdb6447682168608e00b61d5ad20510a5ac30afa3db6a80ae4132f810495030a1254f2dee01098343e86082e82a82cf4bbd9a05b4c5e4f04584c66c80f2c031681218c4a78043aacec80c0f536bf81ac884b30110d0fb24195600ccf19c45c75e00dd3c075c0f018b282194a4a86e080d7c0dc81fa2cc58411389c3c209461acf203185c327006a341a34266a0290809521d893047342c3081ff28e678052dcc44803baf914712c1746b100bfc003480be599c1400290443502267da30824c95807001f9e53b20692c8dd801f40fd92021f1ba70c0d9d08d08022efa97410828048880dd3fb12c0bc0905c60496f510c0b380a167005e3d969c2495df3b408b644db208ba81227812d1ccbcc0e99929fa18948b51101aa2a58d80ad3a77bc22746be5a11d500463138768e4501d59b298011cca8a6c08c83258d03d95ca8201d4b281d00ee18222e02c8f6565099b7e40580a1a15bf8107d4b0820922140a2048518c7e80003a0808042549db016b6c4daf032e6e27680c7bd457c2589fa85617b034a5424214f474064788d22005293ddb810cefec970aea660f801d92638042e5801d1210b6fec7b039a4252101f7acb2c8207dfd81e166cd9ce902d572c7780d99dabf005f146d9a33f8d5a2b00375c1580171884b680a69d9116283e1edf9126d5b739057a8f3b341184e015411b8fc47c00e27ce7e80acb2a9b020dde9ad608b443d6703fa4a0c48047bf10d891c452a3408de5dc2008cd7c68282260a165c1200361200722ad5c404602889680040e3c740ecd463800044e2e0500023a58200673648d40231e42fa1792ba000028872c9d81fda8744810d51a1121560e6cbc02a450d43020329217810d03d38408920d596017504b8a005b996c280418eadfa1278ee58c04423ec6e02091637644e917525e06cece89310307d62e80b23de290315c65abe080ea3000002308d8d818fb2a654117451a9008965f53c0afc6ec518001954c3c0da1971a01214f215403b44b0ed0430983c24281c705f810d8f986a04730265900e13c93a009f169cbc179c965b00a247687e00debd02002859694f4062289a750c6a2343c807dbe0088287dd129a0568bb62b03d225f1201f71cd74c2569ec0840762b113b041f05ae7015eab89380b3990bba089857521034e4192b0565b831fc08f5b23960604572a7044c3740d0084bda1940561e3a22068e7426a022176a3b019db4602c0ef93cb1a00c2f6c7801ab794248141b982900e2536bcc05b6dd89d0a1d4176282338b10d82b8195b58030091ac700b01418580113cf3b409c13fd040304f2858000778e9002209744343130b617005dcc6db00c3e196ad843939d69c2fb91b2b206b0c983a08c73177b82201ab10c2bc5a920a1326eecd304450ea9a01efa8f08010849230418487e82f030d41b3201e628e3d42cac21d1e03021aef802c86dc0b009bb9c5e00051ceb16046cafa5e0bc343ed605bcab75e421a9e4844071c9e5a90b633512400a03c019c505c80b1c08068e82f098e7607202288931e009b1be9f2185a6bc9d03962391b006637c71002942a5fa0550dacd511804615d819131b49411383e8d608724e8e1044224e4a82128a05a80e01719560054f08650bdf3b6cb81d4a8f4e02abdb60840138cfa1b01217743c8006bbb320705cb629808165b96e038a59a6c02211120280dd17683e1180ef06d012575a7b019b9619900df56c17c081e78cc0042818e9e86228321e82b888ad2e06d2b49280c352a22c061c8fa2d85108590560692ba92f00fc6dedf050138e37c02181d5e8179e8895d033a6263381d99e47100f00234060414e486f0a77646dd8145b445940c811fc4607ba69d9a03894f0bf06190a93c410d096886087e1a84d003560b23017e27885c234dd989e0464e1844007a7389c84a2b636f403f94b51400a8ecc56141f2368c860d0555442d59790d208682e0a900115e129049f3706740de152278075ea2c800ad653d04021512e0e00231d6852049ed51530c252982a81e794e6f8078059da405eacb09e0b8f0bd1105ea24b1080a9518cbc03e8746ad084f2776f892c3700440b29a1838067cbd89a04300683981971fe89024cd8dc26079e799620a5b6b686013035745c6ab461538074c761b7141f1807484f3a23a4c2d4553ac8029ce609d03e5210ca01fb8b95d008996c42e01ac226df02921015080ee3386dc0a259ba70003294e9803445b06c804039b27c24a9a9b5c05da18e7a02e64d10481dd1387002f28bdb1c178c17dc501d52216001ff1a408430448099000da252da027e67c830564b2e0482965a3a32155ecc0d40bc827cce8169b222a00ff0ce0480732239f60374550098583a1386c2c48514bc0164c2e1103b54627601d7a194d00ff007a7c00c0e541e03e23269280403931cc2ff85ea5002c873aac0189708098126b414b00d356294c2092e38ae08157242082030bd3c4103c0e978163c7be1301fe6d24a020508e3680439acb0834a2d448101217065c00001c6acc0e54cb36e02bae0068028f3d52e8194ad72a82638bc56006d830e0e0a294cf24808cb850d80e6d2699c002cb9a2809b76c68180d1a8195829d1989e815ae48e6304090283508c3992aa00770e951c17728682002c22e72e80b437706826f9a12c207c069c470867676d780453820942f58e18d401a2816960bf41b27205f219407c6590e5d380740779560401060390098b047b00a199687202d0d017a03264c8cb81922037980f682628e130cd5d1503724e43888edb542e40b697799e253e4ce6903c838e2281a22894142e590f9c2144a70e7400116cc868d7f2935f02f9407200008e692a4028c1d939803ab740044644715540588bf85d08095831401db9d429c0445a22be235c22aa701726b66081972ad0cc01b1b6914073a7c0f00bdc2861c0423a0ca0c0cb51d328075e229810375284e00804065ae0403d843ac07683416e01e1574fc8063204a0829cd8e85007c423cbd03192190f008a95aa840e091b84a07ba44012035c4928581f18b00e82de520062008ccb58900d66aa7c805730971001c07255a06cc7657c03e010c0608dab471dc0948e2ca001eed701e01a000f4d81e30fb3a02c9533a6a05424425001206a64900552ec76c004435d54042a47e7a0bb70aa9c016c9528a00cd8f8b38020c016a50bd50e20c01af24913426741352c009ad5094034d45a8b083596fa44021572ba8061062ded015c67c4b816c2c00640c1905b5006467dd9210a44352e81b51f040402b56bbb401702129b02d74d0be0540aec1d44e2c9529821c4a621002f05404f8141a6b70003dd5e3dc01dcc357b03a22f234009bb3d0b82781473d416728c50811c53f12305da87b2f404a5822ee0400c40b10a875c40a0054b393300815888d80088cf854099d5a4d2014e0e98cc0cf51e888042e286641966580e201c09963080b854c09c03607864601b21a53a01d78110104e549b97e06e40217002cc542478081a398d003f4e54be037ec584a038432623015e16a8000d1c2cb4c00e8cb48f00eb54ef00409b2339c22c449d081200be56001ba2373185bb126474267d79264170c500b402485c03081b416743408c02849a03cabdcba1b6c35604808332103c06c528bf8069a70cfa097d6242c85cb0b71840dacc618024be1123b00bc5dab681411158800d70e487607004c0b5008a6440480042f755409b944ab210ac5fe6403473d24305cb0200940d24752ee069c78040002b28b3604ef096964031456cecc6b06fc5e0b6b0f89a806a26680000518e886071e1f42e19226280e05759f25cc0cb8ec21a271a12c7200696285c858701270c24bc5bcd805d07199500ce0153a01b317c258030542bc80416b6cc002bf3a8d90114a716700dd09415e02a4c1896081e5ee998472a677d446917c0d6108ac4c74188a4850801c302401c0b91229b60246c282402d8306dc81949ff0a827c96c9922126c0cea0b3c134ba04eca0c80400b98517400808122d029e242fc817a22f35805b90d41e069c2754c01992b522805e2f544421917626c02d2ba8f702895007c049d300160024c514d0061278920006c51ae504e42e605822dd56344130c29e5502a34c48400edadd1f008a95e16216f01384201042c52704c9adb3ec2b312e08005ae8e8e302a24ec570d7e82c6d028e83ac52130abb8420a8f4c68d8539a9b03002f5493700498aa0aa1266306f9001b2d3560052d682700462ae844015b5e61905249a27cc2d988005a006eb8130134c2d24d0499ac057c097ca5c0002b0082550b5b176718077af62740425749d804748e5a001205ec1289a81581e0052578064033051a390af043c4181b40ab1140d74321b602aa87dfa09f235505015ca5422808a4acc1804ee8a975032e162a6817d88d6700c30f781c05e28506100185ea3b016d22f17c424c8c49c03e444a251aa933ed30145a5441c0c80df8b606c21403001fc1991380ae0089280d289e092030e30e4003261c8a181798df64806a9611ca0152ba8a700d6353158c102946682c48e908c16b60cc6718054f0dc84639cb87c0d5c5701c02c84623901bd534a08168a1b2e00cd81224406324b53403142c48f048e18b8a8264d68012049c3b9fe08934b8e5014e2522380a48a039206a625c1202913a8c48132a145e8282d11b4e01a6b251401c457256804c9848bc0ccc821da05848bc3509bf57e3604ab27764445616a05c269a0c0850a8a434a080ac2c734429d93586203d205a2200bf5769901a20ce230002d7082c03fa09e1a034a0f81080b01648840acd1980004089d53202424f46000f6a9c3182b210792814444d5f701c537cf701a20511a44d10308b80432a28bc009a5b407055f8e368c222d6995e04f88ad1e1b1724281813802b7880a7ce32c6020ca356903202be09844b9238cc03b1688560662134d408245ac05019a8212f803eceabfc040a629e30224364e300f19f270003b966886118eaecf700024ecc704882c91080918463dc0284b007d0b2c09267000f2a94d00be0a722c052a4f5a4096357629819b86b000068157846059c26589003c11d1c80a02c011c0c4c8c1c80314ac822017a2c70600b9a167040a491901405424bd9802bd11acb01072713944c905e96a10f8a7d380a6d004e980942a341441d961920029899575
private def patch20 := 0x11a0506443280dbf6004ac10b7781e6c4f40040126e2780120987be005193d1302ce0d219805ea25d480ab62c9f805654a859027d33c3ec0550ad7b00b381a02701882f7e989fab4bae4145505c642846e02620d9522008826538601836389999a014b27a16024398c450477c6e9c803112e7720af80b97f054b5323f00e4231ed804608b7b412eb2ed9f048e5494b8204c1a4bc06c6679e005fe86f8a1d6e42e32050e446a0815881fb9e02c727df80012998b101724a20980796235161844f7db803fc85c1b8818a7eeb800a8b1fa807cb0e83700e37cd8282882577e874f80143604f4fbec9080d9ae6382bd15742409ea384060a4ea8d4a08b784563805817ff340a320e5160a6615224025492ace811e4618d428064ab900ada6a8f40505349250dc2bbca040d6e351be077d0e50b0111189e882ab19d60c07cc62f880026af7940249169dd80be4ae63010042de8416d6f4a7401250d9e8018e282d700ec1e04aa03bcf5af00d7d23c1804774c64140fed96d4c04012ec010d68164b181054b725021d2668ac07b70297c096d98c0f027031c4c01165e90000a5e791c20c3e09f8c813903cec433789b5060afa23c4003e5223a200869f6ed412c5b99200a52a903a00fa8c7288262b561a814615522c3590ad75a0021988708463c778a4062dd9e140926a526a056f2881606972871b433fd5b2d800d13182c2b1a8ec1b826090da7808f0c6f4e001106eb309bc9686784440a8f2013b05f4da03ab229c100ae98821062bbc61900f3e0a2721049310630185367d9049dcb741002b87ef881053308540547008d9056c3a8b2810ed55558058b181b00a88685920156379be80fed46dcc0a20a1955054a0a6ce820882ac906d362c15607f0a82db04ea4410882a29485f814e9111c6093059aaf05114b4bb8066300d980b6963e82159d0125c03366098502999d75a835849107206eca371f0bb64459081bb40972409a5ffd0404ef23c380a478f6c0802e3eeb300eb1965620844f29100d104f48004194757d014b91891807c1000a1154338e510467c8d6801210355801ab23c82203c703f9c06a60544dc04711c72204812402214ca5dca280784a736829524418c04af220b60bbe0c19d00e449d1b810c8695ee0484cf31d0b018c02b820e87ec1803e55a6de2009215a20c7b6e610812434bc3c1530049f409529e61605520f84500c34944480f4d4eda80444f829c023390c5482a404b3fc08f224bd223a6e0afa0d5008e2a068924b32054b8ef16c0a066e5be0cdb5b608829a1a930808ee352de19daa9cb70065273d301df844cb0134115bda0a6c588f801499322b020ab099500a057365609c0b048e19e99160f022d032b2806a23b2f409b4b0cc402518e2830129be79e012a8e84981804f342505083b4be00afbb6b4830b9d09b00790fcc3303164bb97816d43f5842f31ea2a6095ec402205352746985b34221e8137d3b2b607faf2841048169232053bc6b20409322eac415bf1481d0339655620437b20cd01488c8a2007d6bde78048865689827606c81013100cc8e00c9230ef0bb47bc9f015a39da64039d4b6c405b912c9604685610d05353e198405c47272a04791457d142c2cb64820fb884d80f21b9c160a66030980c5d1af55817f4392fc0769f14fe091e61263139c71b0881dc044c642a6966e361a622883904b95848401bc944ca80a4227a0a083484aad02b06dd5b02551b28b4130c9d4421174e66d905212cc4781c23fe24c0151d3d9c062b0a8d410f707dcb027f2181f0221a420cc09d039ddb10e8892ef00a347e198063d396b00a444b082052200a7c01d83d345492e0afc40025f07a2e05221c04e021fb6a04c2d5a049200876c49c800d36d577812c319bd81339440a81a10608f91bf27368504f3c535441165573fc187086a7810268f21f0221ae9778036e332744600c62bf02a787076000845463413d4f900005861d75603308126700534516441078e4d3e09b286d220c3a6b41f8158c362041369209100a185282a04de0cae080eac0a84403c5efce00566f461c03ab69d0b0231aea5cc105401d802798ae277050904c7581cc2f09e433b4cba3e1746f1c990c8f5a84b021b3394840f656e49c37005ef00048528d1d8139984d3c0c220713003931350c04325a4f382639f657c0b0a01afe100ce2ebb085c8ba7f02810eb25c03fe0243e0267069ed03547ca5d02442cb1ec13152200a1074fba4308848ac81023707c9580544eaeb8053f0984d0aee81c1001f7b7636c13a0a3a26173aedca30175868c1002dbdb9600d1052e320322fbe2203083378d827913021004062b8c407241daf6044663c0b027a10e0d00d7110dba09f213c10038a53f4a025ba2d3d013111108c096a7217e03f75970c00b3385a7c060e23194063efc00003b071c9006511917081045a701c01d6e9684083d89e5d8087199d70277e1e0d609da06084034450d5c043f44b18452a1179d4092a9510b04774acc100a942e528134cbc97c5648efd67005c87a89826d0c43f8432a228f003eb0a8d40af56673584c73c28fc06312fe4c0028aa31908e8844c281c1ba917810a555388064edaa0c00125378e01be955b78322484be0045a8272603502f7768510c1c3d4294e0d822095c6c54b03e05171c81a9bad4980dddd581409bc2344502fd7c8408575b8781003421f05c078487a8203642b970815f3f137002321c97a00c2d5eb0017677d1b00343ff74c32e8dc11418f67dd99018d6f53f811540c4540bd5c43d814e2f29c6022f80899015bbf4050113d6019414f21273014804a07a80f241c324115d4ea28093a84c920ccf07e5482638e4370334047016098656805092d7befb81fe1219e81275028fc178ed5ca921506935182648b8210028e11a3002010a8ac039b2e15902640142b0309d79822098c260b1005483c9980fac161280be8c95ea06b4616d008d48582c01bb38d29c01c51fe4408ea99c20022680a6d813a19cc541300820c6198c1105404c00d466016b3da06c032069e9608ae5b5f40292720fe81d236926c2d882ddb022468a31e03d52a941812b016ca029615659600c21134a0471348ce84d196ecc808d1ef2e611bcc0ec90bb1600de01e5097a540eb58ab3c0884ac035041628d21022d27f184290ca263c03d01df33013679af580bf208c640711fc27e172cd80b704a230e2d81d4a039c001503e6880796cdc6a0476268d18620aa202406884066e0730d805f1c105ae7801320bdc680321e9bb605c87a6d70c085dc0d001c1ceca032708ca080367010ab03766e23682072ba4f40c35d60ac047475f04044c4909b80824054640abdc23961064d3684016e796e4007741114c2df1b38a01344fbd3e000781e5c0542b727fc0d4cfb53611862e7380ca01bc5e80f73a27c00549535bc154e64ef110598203d8184253a7c0d816345217fc4f64003ae5eaca00bc4041440ea043526086e6c1d2049e20829024d132090109d352a6040492ee7024a1c18884d2a0bc0c20f99fd08369add4b50372684a28a3582867812608c86c18ea78c03049221e5e0143876c0c29c1e90c807141929e01db2678c0197876b2c12584e96e089e5f1a0018b5ed5185dbaf258402b6020a808006d20d02bd0bf7902040438c80e143553a301cf798503e052ed084c315bc6c0f3cca4920670a8a4a02dd748550107261b4c6c00b8d920714d08530ba165829824404e3e02ee5792780396f88e0045c196cb01bb869a780289fe890025471f0d048808673824403339c0a91db08c039ce85cc00ee762eb88e5be61bc12208985e06a069e95189c217918e0a2704bc03ddf521e069abd5de00127d68e051abcb33c26ddf1962074cc210b0b7068e3a057938d2a84ec58887c18ee5c851017e18b8c818532f71407ddbb3f618369c0e704880a62b80ee3dd19c0e659202a08d23a5440481006680188b763640df8c04f016dac0197102471b0585d614398001d1f894e08b81717c026378005009b3e638006d5f08ac03882d71101e751f5c0223a0435c120c0211608908487000803e17f813c220afc891cfb5ac282c2b1f803e35981c006639e7841158ed8a002eef882003e43c8f80026bed0b810513a13003aedd1f50a9d5933000d21eebb41164e203204bae198f022478a0081cd1b29281100b82de178caad5f0479142230466be719c0c8db306a075a5da450806796ad85f72ac0e00351c53e408bc510eb030a6dc0805abb294600f895795e01c81f314198a7a64806152272980185ed1ce152ae6c770a911876e060ba0c5284921644e002d8f30f50c522ba820449bb76100a69c79c80480ecc0a031c37d4501c32847743198799240022b9a8f09b4794038108bb03600c899fa261092bc28102d14b93705b73191a004fd3a574075eb686501ad7880e84d135d7e80b09bd8a608be210830308634c700783cb2e80a05c880c08ba2a86d03e251e0381b697a95c109c2d32a01caa86a40c4b05e8c822b8f50900b1db90b001ba726e6010378e3c057233658c0e748547208a63503102a26b8a4845dbc038403e1135980178e85750aa96b89d013f884b2c08f9cc83e15bad7c2b041e3d23d818d33a1c01070f40e60148ed509030c68205011ab8446804cddd1220714ac945011077c14018f3331e00c798d24a17be5bdc908f3712cc01ff9066a811005f9b20876211070baa56a2601e227a3e030cc7b218206ecea1c08c67763781a6b0627c0d60fa446188a12c2303d44ca5a8a001bd4f810cc3c218088426c4b03a251a94055f33f4e403b5ca2be06e0b907304410ec15017803ba540b19aa0b60466d915c02274ed3981de0a87fc0e912b2e008682b4d102646f009018d27c7ec01398049012f8e9807010463b1284213b217809c9b615606de5523102810335b013ab6c2402a0d95b22069abd835005b0137601d7a5a4d40989b791e273610a1a0c151d69b82021de0700b919c0ee126a3e6e0106a6f6c600cfb9a1342e888740800f6ea82c0252604f281fb1655700d2473ca0006ce4534111e71698002b3a614810480127401a4e6cdc04101a69680233a12c40be99101e06e8ac4df09fe3275884c32839dc0d852bb60058ace89700656ecbe852fb534440680a05920226d999503d0314c605f11fe33c09353d49e18060fd5904280ce2381d8132768252dcb8b203dae004004211884504c7b52674261dc789207cc7f84600db49d4b06118381600b0169b8227da798250070505400051b44748089064d6e05c66ee5800bb7340e805a388468501088a2806927d5fc02236be7c01653292a00bb98c8780110dd95a039b4f21f0469b8a3b80a899e0ea07a28580d10e1636fd0a0b0801680828e3d28140adac2b08972c16281603270e46b1d83a4c07c074c490bf72e04981d793a6c402adc21ae0600915f603824a699820802f11408a1ab9640252cd1bf03e4372090039b882100989a389e07866d13d03a648a3180f0b5a40c2ed4f1a6616d099d3e00fb0816509c019272c0b7d8315405a8bb13f033c45ce185db17b5f00d741243207fa3e8af03745101e80e1b6a1bc01687158e075a7b13013de2489a81dd98c5780c297195a272895c0602036b62500c9b7000006ddb5046153e71a5602c26262b818aad431c04116f4380148da52b00e5656e00129afd65004a87b5780644a017f036b50c1485d795b6040b418387436e08c55a09054d13401df9e72a80180a35721626b5c7902b5584cc000534b5f425f19334607a84852f01eb6aa4b01b2a850780f84ba046016697e6a00f069ead00f2b560e40209b99461128dd4741bf10785e8014b266ec4bf96e0dc0564bc52001b16b44b817988b92827eda01c8113ada8c613724bc45019591c8580815a20f403506528f021f628ac81b59ad6982ebc45b0207687646203dd1f0630545b150400cfd4b0c40416d043c01bf608d380b9b086d80eb4bfa6403d467e7d08bc68aa705bc1366d80e98f291e073c351890b7f4347309a42800c42610e64fc166e11e0900a20835808d02918800bcd6215804e05de5a03bc2628681d31c92b42e74eb996074e1c17202f457862055f2e71642e94df95807726243602326404781d78e14f021a9aa9640360cf0b002536224e01241c392c0cdd3d0d2232acd8f303d10721b00a73481f429795036a1254a421e00e36689a01960997d40d38ccb381590a6d4c03254949c803cb146080078d25040406b618e02e85600d01a72431a007c9910c206fc7c41c017460eb701aaa1141002bc5dd300660215e600bf5aaeb00d12c770c43d43d52c10b213a9a03622bcc1058d9507702d78603541324cc41f106e50b0f0542aac588078580a6845a29399203533da9301cf1542e407519007c0024d084d030d4fe00016fa963880741881de134ec352001652d53a01d68783180d800cb3c076a15c2003412cccb800f33b0e047358b8f2172c4a8d603ac14c3b01b51e70740e58951a20500b5842092855cee816aa952f803a0ed4b816cc64129033c45c398429aca7200dd0d895e2030c9ced02e85181000052c37340d686930a06ce5853c03a80421b018803678801b566b7811d07565800166526081003000a40a0d648d806aa6bd2002a656a160095b054d82e1ca891007363600e08e4588db85b217446800799507e00bcca40f08105beca000b3290042e74138a600c01f28011f92ed210045ada6542d20fb0cc36e04f909016b5c4b001b114c49c23b16b3220460b40f70b0528cdf04203221ec29f9392e2055a9a94502e44ea1c816714d7a42040b4cd002f248e62008c4ab0980ee2fa0880d3c74ad814d4b049100b924d3780bcaf6444049d224240282bd12f00f16303a019d8b16380e3c53854064487c7b0afa4a43301742650f804c0cb4a405b68ad4a03790348181a496b4c00d70c119c03ba72a24035f338080575a532900be91e98001a453262013c1953405aa9b302c09dd39ab015f4924310add4ce058da91394b00df85097802126065401940032f81372b11bc24f97b9f212bcb9d2403801a608815293b7c82275403be05fc8d48102f912ce2814997f7a82b94ddb180048c40160b6221a7a014a1207f829f914b3002debe859000160e5800ffad5190036d5b32403446be2b03721963e01bc02617c0b5d24958038e0ce4a037610417011e0f888406217592600eeb157602f33a2a7002eb041146a8c273ee0080c103302e644a6980d2aad5700d587a1d604d80461102055389f05b70651800c58f413e26c63988703123ea2400a8aaf5c020b51e3f40116be869009b57eb5018b0bd5ec0bbcf522e04ea96d32131128eae818c9ca2f409d91030003982723b114701928008dad34600a71289ea02b49adb9027d48ea000212f226c2cccba9a0143a4021b0b5c1cc1185a88423b40d245a9f8034467e1b02f4310ad04c9ac340409252b2b406345f11303500c07089af04a1b449c019bfe0408ae012082b4e6e081a41361d40bc8dd25c0254b41070a3139aec00f8ab82580cb44d27816127707a1a675024501958085104b790b12a02be811f702f930ea1015080a77406f1640440694370a701131592401900f34e40d542a0e40490701cb00f15948a81851d30b4018401ca016304f129028a4848600cc0e68cc27255d15c067651c6a023e4f08180e6a376c80d382c93801b2869f3000b5ca3b01242832ac0b1cea28201a8af531022352a5201881a42bc2bf4ec88015ae7dcc9034a0d424044b25a6f80a646e3901050b091908e75b21c092b2613b024d1363300146116440af7160b6012ca444a80895133044252b387f019429b0c842aa5b6dc4c581d26a022aae8ff00c2504c204e4a625a84ad88cb3806123893802f53745380149c58382bc0da1a032c8b0867028449a26899214d04c0c7470204167e0304a00075827e05771d008c25bd5f8121562858a600702ed11017514c4f40a0d1d18204a69a80f02734a81080582cf0b40ce80b83234589d8a901542d909809418f83c4ccc6008411cca893503251a2620539a4926002885146a01f4afca9033302814818404b4ac07e094bec16323c0d101e851e45809b1228782c504b1fe060e5d03a00a64f2ba85761aa1f40cb80100c15de69c49
private def patch28 := 0x534ca6880eb2292b802d138c6a059f0da3f06b9a2234406a666aac03632f5a4012d9ca1202c313d5140edd53664060b2454e01140d1f101ebaacc800a724c34609b686a83006588d5880634e032007626a07a13922afd5059322a17027315aa740f64e569e194c732ca053559052064caf395407a267822126c23fda0552042fc01ab4526e0072dda63e077d1445d14f164c9e01dac551901624a88182a38a69a202b293e9a0263b6f40825aa5d3220ace8908500496ebaa001acdd01812e1c592a0b1e1145c04ce6a2a20030316df434e14e1e40b1c104240916647ba011f02df0c15910f09a1b1808c58056b07ec800b7a78e900f7e0534a09a85e69a022197e1d026cb5604c2d4205c7c08e095ebf09a58774881434aa248349936310268f0fdd501c435bdd82a4a640fc55a4a9a7e226b3052603506e76b828481f9684e76221f205a07f388086499a360622a6bb44017a60a5a04e502a9804547ac1f029f22d50c0a7a4e8e61aa4838cc04ec63a2d02b890a34c54cd4189a0a8097008039888e3a825db4b488081e590a003bb289600bb4105ac0689ab43f861b07d78c0ad8324eb04df34d2f8279a3881006e1686e6070d0e92402468732601964653440ddd5ce2c004629fc20cb2183520aac1004dc29f5f553c085a5eb0100948d91082922791a415487c290179d0509e108f83f4a800ecb60ac06b2548560aba4502400e57b76c0166c4274013751740c2870f0c7f02aa8fe25813fc6467414d10713e004a203b81438764890234a889d01071d0b4607762d73c01c690cbc02ac0282d8333c794c4232cfa6b40a760a7ca86a29a213015640785001ef2a08c018b7996805e3a50bf4016c89f6016c308169026090c1e01b6b7ca1850745be040338b6b5808c89407302521de9940dfd9a5640a96340da08cd94654824f343040552c900321324a876905362ac9900fc11fe683540118980148df70f0bdf6413d81d33a985c0f51c8c120802f053e05302de998457a26e3010a9db8560310caf3100d4265d3019dc314980b0991e02194c16e840350816cd812e36cbac60551f70a0540a4f4203757452001f034a9180b392ae8e1a3885035032388243026a2d50c800c64528e05c626f7014640f15e02558519d005347f73c051ae56b6052e2fe6005b541f1f83490c4a2c171104448032913fad0a789f767c09b2153e41414cb71503d5409778566bf08b00d520aa64180cef486003b037d1026f29d35c08d0af7020804e9d44044242f4c851546a48c1131bc9361a44569120072920160165c236c007a223ba218bad88b2009d90889069a0da170121580adc0a6607cc211ab86904829406647411ed9f82019aea8480007e4a7b80272282070061a4087817f2ead140ce34969e0a582eb184042e4310405a11240603c87b63080f947510014609ba6a02246ff850d1b2d877898cbd284005803a7260a345390805291346881984065cc14742da7000444ff91186e8192e029084b4680a4e15b440a16728dd04ae18b2384fd46c2f833d91a90c0832c421200b260f96806b4811fc2ab8a4ec002a8bdb2e0a578bc2901bcac0b20444e3f8ca01790c61302a18925e0c7c87ee44065a1abda03caf9a6502598b60402819435880f89dd8f20906c680c02855698e81e3baa5a424fc1371805590f0f40aba840bc09da884c2404ca0cc5008b0d0cad0b6a239920e2fb135780c0483e9000e0a534f00443f3b882390fb9d403da3a8280383099e904b10c714027114a6a0038e3423c01c51acf909368a6bd0147c0774009921f24217fa1ead610d68e044028a8d40904745bb58a34a01b76a03b97882e0648a5c71c0c58ff63801d4b6f2c04951fd1f0508b83ab411459e84819de0518e024127bb20033c5c538119d13456070adaa1703eb672f200dd2a0ccc0e99e4936040514cb109648cc078141b5dab0427a2ea6c0a0a1d0fa012761b86018b3489f401362fa1423b8deab313d651f40011e87ad9011998692a087a09a9503744b168823aadb4600b120f18a03a0f4e4f01f6423a3818125ebe809f542624089e5226e042f668878268a0e318032e30024115312d5502d18343489ce3697740f4d4e4dc131d1503e00318b26e02648c56d029a21980804728f33004f323465867b9260f813d47f17c02cb1500102867f4d501f6b545a404121cb0206f4ed93608158ae620121c264c82e65d81b809ec178cc04e72f658012b16dd24026e2c82c09a47d85c0c775a44d815540750c09b952dfe115515c380426556fc05c43bd20002f1e44ca064afa8bb013864b730212b390f80ff52bcb015370683e03a46d0d381a3a3cb600634fe68c09d43fc770cf00aa0c0141c1a2ac127d350221366f0a45029d8281088d5bf47c41330e60761670f645a04ca07cb909b1bc02680b38d8e32096a23daa04e80be2882549396b80f2879d7e09a022d430cd12e65a024627e0fc2bf5d2ba01910a10780b9f46f4e02560a96cc2c7dd036e0942291cb022373527864f87a73810cd7d9e00294f223803f86806280114400a409460b00603890b4030bd5545158943c032f40d411dd760406c3ec20cd810e0a099634a874129479b30066ae856e08007d8fb859b24faf4110d532b6188206648044c4f2c181cbb4a67411188246e02b08df25013885e2d01d336943c12dcd38a007d6cf09e01bc3bf9701473f82d00d69d09c01434943060494332b68023aa1c180e94df53c19900f0ab04cb09c17023e9fe5782f0da9186002d0614b112c850038984bc80f84d887a5b0131b07c81080585832808184ad3401fe0d26e0404c5ea901992599f02489d84782eb1943280650ed0a5096c8420e025897a1940a41f19f6063079ad10074810b5824f0d55700588f164e08b2619da10c88440c80ee31da841089013f8092e6c4e603cc4fd0d816a19cbcc07c5ff9f4040d0107b0b3d5e71c81e71549fc12cc8206209306bcba04ae1e453089d3a88887065669de14e8fa01c01946a33c81c82c684c0a65ee0c02086f0a0013ac2094c055fbce0a000c600a98093a5d43600c876f0481bd25699830acdb3ec04e2393120367373520179bb606472849e8e4058ec7a4603d4634610150aec9f810f535a5407da61a4a090082210062a03a79c306942ada04d61071404194eac301da8aca3829cde2a9000fb0151601800ed98824f9231c004905666a03d0c0e99036908d5d01fb2dd41008f9bc422032cd865704362a2f982381b74dc0b49db15c08cc89431011a810140594b7e4683044de404293a080bb01f37e21a054e832c041158ac35808665e5e4047e35061889cafaab00b29db8580456f887803f85be1682488473e811c4dd1e8060ee68230c9816c1705f52786cc068dbdc4408b23d9a202e574440013b3c430805b41364a06a2c91a30100569658201a69610612d1edf4167a5daac0423149028623a450200a1992c7208bc7d0bf02996ccec86458ec22c2f5917bf400e4f49910b6150f1a89102d6a4c23655dd8a07682227204402ccd6050b25bb344044fbe0e056ed21ee0bbd0193501b9b4a03411151c8180088fc4ed02e568ce5057d38e150071de6a7c0484ef11b01df2c38300fa3089cc11310c82e18d23494a04861203801852db89c10391d2f6185a82d5900b079ebd86311c223805f9ef1e8182a78db1014571efc00f8a06b942da599a280726c9832246c2d26b0147ba1450021538db80472f20060bd0568a702341553d80ca8f3d18048262aeb01de792888035067c7c70340cc0a067ac619c14563a4380446beb0100f515aa4600a0fac1b03604a11d00a633994c11f01880e0704c0149036c66063004cbe62a80d999d0b206b8d04231c790323080cb032c38047de8a4c078a1da47000d7ba7a0d2eb885ec10d90e8d218ee0e030047406a4902121b2610024de32c405bac69e501b9724dc02140a77041180ba0a608e8038530b7a1f93b02380b61d046e510dac086c245a30bcd49cd800813a26cc11180a2f2079cb107509d06f2e90181824ad426cda942604e2ac66c01286af1084bb3c1460041cabe04136aef10701134736b01ff2643741091130cc01d8da20d046122c1f815382fb40518c6d0c80354f1c0c04264342a84573976ec24e52dd8a069e982200a5274a1d82300f40bc0c7c3054003c2ef01602926210180d50bcbe826fdb03d82436eac9d002b7986b00bbac4a2410dce194410381df080bbe04d1781f9a720c00bf834d5200eec525c01f91e97501de2a84040f7c5c40808567948e04521e45a08d43bd078113c9212808026459e035959acb047b3af5344150fedba03b4e9cfc045713a360508ac799401acb4dec0684c90ae0c393245501f21bf6d80591de946082685c4204491826f008b3627c02d258f83a06feba4c40a026530501e329f0e02159ccb1016fe8420503795b48c810c2f78d42e716515816026028503ad4aec500d2120b986bb56c3c21428b8e40081076e76017d3422941094642ac017c7e6d114370068e81583642c408f529510061a9de18110c17b7901fd0aa6d80c699612e0264ec4b80a5250b3389d01f776810f03e1c2019422ef304033d4788041a1fb080d791ebe618664f8700269640e5006ea98a3806c590c180406382d2026f01b5f0083bb00a807ec735a403eae502903044fd0501f40f26e04c5085cf018221c96d13d3244e801bb86c90001994053004c4dc8aa03106484881f72053cc0e914e92606b85b63900cc71cac80ab234aa80c8d6b2fa04e664aa000eb57738021283d4180fd50305212c8e8012000a716ab820f0a9444418d6ecac179a52db9083174e228567017a4848b12f4da06ceaad3001fb6b4b601efa0a39408c1bb846023ce749b13af3b4d202158a600c4e9415c04066a9c5ce08d55613602140a31a42dc96082203d4bc215007a4f94480433a20004fecd999a25164ce9a0836740308087b9a1ec0548ae5960062a2a7f0b0a60a6500c138c20405ad7d43800c2e291b03b033ed5820714728027557841e062abb9060290626bd853b187a340b55940cc083e1d81113325d80e0048b97220075574428058490231140d15c7c020812b13c09f1a607805cc136750bb5026e8820a8bb06007e1ab26606f6a587a0285644a0003a3098340dc52dab406621ea4500957184c01852a364c24c5b627207ee5d47c100a7183501da05e70410009a10e019ae1c9809f26d22a85e31df424242d0153a002cdd52d00977142a82040df1a80369ae2da0586bdd420a722494501173540480335bd1c21392b2e1501245791d81a22b91c40949a115e07049c06b014e6aaab81e21f22100ff41517e00989ca6c097e5a10d00c03167142f38c5a1806e8765a5028711f4101aa22466007c5ab8f404d4ccc6c13e72c00501f70a539c04fdb51a2055cc504f02906442d0071b760040d114c1aa0556c501c01de68c8800cc94da90091901cb0027ada4be084b2855a81ea0a150408b5a1854035612aad02d7594a68538b27214016dba0a41606b5c5c135650c4981779149082fcc3a03c27682d58100986c67e89dc1d423009a949bd807d4374480ae65c83e011d9e59700f749e8cc020c516a9006f6c86e80f3888a704c096199c274e7dc75028662a40883d3286880f2c1427c06043ba32023c64a7680dc3530940b2d5e2bc05f6add1000804553b05af98a70007dc70524166c9894201a8688798d35b162d828d95a3ac03b8cf4d1022d56ceb809e02caac4f7c231341068c51b200856c60c01261f091808396ab7607be26c3000cd63ecc04f93313640cfc9b3d4047ec90140989604d1840db444d80d4cdeb3c03a8c6d46016c69458097eab72080ec8b39da07a04100d023e31b2f80f03303280e84cb1f6029cd384c003b66ca48107b2622c23cda90e616ea68963013968276058d0d38204bc55c88c01dcc956703a835003054faec17c663031d2a05e079ddf03bd1a8748117b1a13c2f0c8a09c343cbed3e0b81308a701c70485ec009da31c405406162e007668a6e849cb40294092033cd226e862d5803b425a51053529969c0544c4cf806d880cbe00d1590f3007eb412700ed0309d411a4d143709546743780c432f2640e646b26437781c8690a7a4f6d70159abc3780c11212b806868fc9002e621307817690782821ecf84c8038c5e667026b5de08059424142003291dc8621ce2f290035c26ac68cbe2e266c0565990d015a262dfd08f35b8dd01191679340e2810aa00714325400104582ea805132f39026f9869f006b451d7c0b7d3840e01cc03347400a9763440644519c402c455a3900b9b261bc25b193830072a57c2a024d5d63c01ad89f6400c652c8f806fe6941c00686662c81c19763040dace80b404e8a297800906601d0075b2b1c04e34749ec073c1d0af02162b923084e3252fc0d788eabe02e6c6086029a4a8c7014426861820743e50611a852e7202304b4e7004625986c0b594503e11fc3b67800ba003400482b201d00df87620c05a2a280703650d2af00eb0749840b90f0b3a0298bf525026b58a4e0523ada0780b6d3b14201a20de7a035f3780c014aa5a5d40da07ba62006cc805803722647681c012028c262d7624606aa0516a00815a8c6819a9e43700dec7b19406c207d480aba5141781741467240e2c200e00714294181ac64fe1301ba08841c0d30e609616980696d038a06e360090b0a2bc4180e848e06d034d1900966146f808226d7bc09e0a84160114c505e103162829802b96497406e17988a043ab4c7801b55e62505c00ac1b003317726a10ae9b1f2091c530df01990466184ca0f894c01ce90a0801b55c27700c514693004e8f645606f83482c02ff09adf016711575c0da8639ce053e299ff02aa4fe1589ab0174c80d4011a7e146aa9d0902ac4ce6f01a79433c045356da4416ec15833024c5584e0165a581d001414db6611263d25e01490af2d01b08553d00dd02c84a058897c16025849ebd00468949844cd8aa23e064471cd1036d05e4c01ac8a63c40ca40cadc0448ae4691ae14624a81142b51d802456d262063c6750c01cd56297011e2ad14424697890e15dc7dd0703142ea9f80d69f47f406a56c8dc34b4a10ec006b580b104728eb9440c48f280034a29f50f01a00c121810eaab2e02d9034848026265a2f08a650cd881a481143008e15301413acac90502f43d67300478599580035552fe06287208f0b1938e0681891944180ba499b1006701cd2501d75880480902e607c212527bba04d49e0c003173367100d32446ec236d729101670295120885456f8807e2de2dc0098b947016ae14c3c00cc5c64f04fd05d8902374b646a00c0b989b00675d41081a80cb10c007d6f9a0169c30c670af63a66a00caaca1706bcc1d314068c2e4af01fe4dea8011791a7fc05d4c5c30049a9fc9810f110922817306a6480cbcae0900238885e30b4a1381b01639c25200948b8bb0068c2208909045b033010b9737c002e02a48a2378ae41d0a7647e86803616e8b40cd05f1b401282ba42000d5ae4c013aa572a80b50ce28603bc9a15b002632910810629904c0b68b02be04086fdd602553f4c2005817f88c04954ea8c00e6b5c1008db496de00a7943888089cfb342026462e1403082b678812325a3d44cb0381b005787f0d100ef06d1c819306a3b0255d5b18802c8af433032211e7891478cc6f4042d5a1de166c1403f021b26cf481541c250827394998e16542f49500de0831a00272ba3ac68cd37128060262803007158e3d093225117c0391618ac01985122008250c11a805d9878400b08f80c616144f8b7
private def patch36 := 0xc2739940b3c3042f050f5e6bd06783096e00c2e508bc0b067740401a89a49000a0ce212016684b928080d0c48d01b895ee3812c4c60ec057668290106cdff57018c53dd281b2c4f7082556632dc0b165384604b02b96802a4a9403c14994eaee08589baf7027888f2d8129c17aa050f8ea61e005b291ed0d8d15408024a26da7402c9807060ac88781b1ccd69aa282463b518813c9014a2041700ec809664ffd102c402523861ea533ae04b2d074402859448c0445249ec40271fa5e017151743700c7695af85d3bb29d004ce5a3140a207a61e08724fbd28295aba0500ebe17ad00ae41314f0c0c7371802c10e20a41309813ba10873015504c767ead01efbca86c0f4e1a82810bd3441e035d888d085561f4e4c36004111e0a98934320c86740798037acae3003588af9607b24174c00ad72d96860cbd665815e07b1280af03bc9b05414887d0a562ca8ac00be6408c0ae6390b702268fae9852247a7340361ffda401ad239ec0399589868173b56c1c0962509ac082cabace017297e1b80b34b840434f9288fc06a9174ba0a2a95434816ec841a82e64b86a80892b6686014b8b5248251831af814795200e007887ba903b63899e821ca7fb0023725d1a60744efe3c025790cb6824a1a8ab412dcc8d1806c70a99c02f282f1782b390a1b042580b784048d1e1a402e38f42680b41ffe884e0e200ae09e472620228290c89023ab8941027257feae01612dc7100f26c59a01174716f01191d28aa10772d88e0d6110666026faed45802c63f3cc08d2c9e00053246e39815d27ed6800c1f7d9405a11d8af0abd8ec7b023939026434b8c7b222842ed97205272f0d7050c49b0f81235b69580a647fd030307894b782458d6adc13814eb2c011325979025e9145181de3a588c13498194e07562db420aec8d21200d5898eb014910c21e09a8b415604ff5464400174a82d42ce8be6b82a9048cf402b3379bb0a113bf398065a4f04807d6a46cc053e3621180bb49e1d80ef09c65a15cd170e81170611a404b146d74401be5301404831a97d046128d618224ba018813d01c43e069ec92d204fd4cc998107379bdc08418fe5414f51e41a10ee92698021eaf390812e8df49003587878d115392e69027c1367f40a722aae6062ce568f03027b922816845d31829a51e6ca0189270a5045070c74815246c05c25f236b5c0a800ecfa010f9341880b80d7e84077e4491c10545b79f04c45e209845daabd943400e733601091c5b200259342381d1bfb4200cc61d086104f11620006092e1d028d8f5618120595a8007d4f5c2404f44fa0680233d9ac40bdd955b8073ca92d708a7539b182941962342e8cd9e2a04bf1b42400e58631a06429d699813ece730c04301038b05163b6600d9b42c1dc34cc151900910c80ff017a90a1000ba43e7fc14cc4f93417f6e715f00d60abcd8026c804880c520cad62784f8096047265c9400b518ae2012d96e9380a3042d4b04855b0d302930464400896351481a4037d14052e1282501e4b946fc138d3909001ef1e8fd05261fa3d82739fa5b403811deda08c2d00f202266a573004e483118204a3e9da1644e6e4e03856773804e1c730542f71d5a801a306001e01d38410500af4168c80ecde326a09da569a3031981ea0027b0416a41290cf44600fefde680cbe3dae804249e7ddc514d1b4aa07beb2a73024d8968802778e468c49262899c032b0d1d709ff5a19189eda30ae8339c75b6a29e04958e09678dc5100cfc058d01400bba3a19f27bc2308798ee318048c6c4580f4dd3a50193e33a40048b1d92c00a029bd141414cd14e08e84d66a04fe15eb40270a3a21c0665e550206ce2b724050922c848157c0e698005a3a86601b51893c03547fc3380a646d1ac076e20310166d01cb70c5867209046b46d33813550d26e02f40578008a28e20382829830c0144089894183c11abd08b08de2b00114700e47328233d604690f93b03075357886868e92403234fb40806b01532304f618aab820db276a02c82058cc150d0ec2215022805a09f5924b4411a57aa5804bcf6e280cfb324148234280788140ca2038078c8eeb003fb616fd00a74554840c49f92ae06a0f6946036d7ba6604fcc501c412a54e0b024c10c90f04c61b2e88052118ddc2af997d5a031ad76cc04fd2522b01c239968810f8fe4ac06eef44be02b884051027d90a2b07281083500a0014c6503567bc5b02492b3030719d48b5a09fe1643c03967745585c8b0b93c00de2528e063cfc4ec012f7a52c01b5137c0431fd033cc095e95cda03fb36f4d023196891051840b4b814190d8f902e47c2c780580a7dc433c8469ba03c09d72602534eb8a00e0ab7c48015c516e009d80550204dc102a885fb36714c31ed5f8da0326d42c000c770951016599ac840fac44568000067f5a04e6200380075c1173003061ca6800ecb970303522a77b81e2b5d5780526218a409389881c038b694f18108bff680058e1d16a18faa6470042b3e71d040c38ca2c337c161321694f0c90082b7413882330c9884037c656b608e096d5904cc25866818b3d521c13544c1281244b2afb14bb0b6ab8066287c580ec121cf20764202bf039a70e32861d10c9180bf83961c0060f2e2a0cb5378308a471b36080c50fadc206f0502d2038d3e953801042f39412c4d41b8169c22aee037f7264400224254b40e68d9d5a074c7f69304b038c2c821c1f88180adc50e3c059ce21f90c454d4cb00c2c271080521d548822e90a05310e585c1b0080c2537809d9f524a05066c310047249e7b817537c79c32f89284002da35b45027846f79823fa450984a35f39da0414a8ae302d307d8704c1c1d1c00c505cdee198610005044f54c2080b4c1d27001c83be98019cefa1e01945737382370087900bddad408051cb6aa504a73343209269f2c200021775b00884ac842048b002cf064d97b45031b12d0f60460ffc31043b1a91285bfb7b15412d43b1a2041b0101904624d82900dc4073bc2e29af2281742d7011017e82245863e1d64c408c1185ee281c51a4203ef5d69d02132b839032a05119209047b04f08b78049980f1a64bac0315aa4f800cea9ee80ca023c4c8198b8a384257a0400024fef4cb20b5b6ee3680e2271b8c2f05918de241ca0ed000fd50975019d1bfab430a505b5819140fd3600a476cf80147bcb120022a040e00212fe11400585a9638430b4a9d812582419e1518eb54c02247c2358072c030c0125422172161ce50360392638a480424030382bd88adb006985f2a702db74e0d01f82ad5184ff90c3ac047ef44be00a72699200ea398788274de62ba0436f58d7021b6ad1581103a469c11b8dc95808a85a980028b6e8e481928b8b1010653028408b01e99e12e46f4ad81adb4b420107d11af42784c104811027d87c898baab92c094de412807de1ee3a0373630b602430c02c030d072bac0794b0d6108d47ec21819b36c1d80b2dd00b0029efb098015d16b8e014d3af2500fc15b1ce06306e6a609180f1900635950430321c280be18be09d74012a74ee88210a7503011fc6b156163e68ea50aa87466700e3bd73682f55691d604f8e8136041a386da00d8b219900539f406a2848545ca08e37d83885d1ae355400e00be3e078e2324e00837aaa301063b64e00de5980d00552d89a8043546827823d0d204400cd325b608368b13e02c85c51c01503a306811b85a1f408721e9b30044754e1020095b7c806b5ba3f6170ebf142128c0a17308023d54c80259f21541042fa0280ad17163781b785aa100da19800208461d1c9002d788b08101bb5418116045a6e1398f285d0bed5383d021894661c04ddeb14605069269c02d57002101c4a7679451a46a062077270e1204572e0380101a43ae8118c8d81008687a4d3046909e40052cba70cc0e888949600fef686903bd2c912805a3d13882965cba160772b506c0bea2dcf6013db953180831d69ce07d44a5f800c1219830403baf5f41150a611e002e89eda08d946f698095bbf468275dd89f0045cea86b141f360aa8418bd31ec10dc932a208b436896087d7a41600a5acba200d84554ea077c2222d007477a9680c53737440a78cc56605dad6cc200986771981ce24e72c4f090a38002d2f04840352457158d5e3663fc10dc362b002b0d2e0f01ba7665a812139c0f40820015d001c03cefd04541bc21022b0ba09c2bad88358083c70517044c2541500aeb8a6741048d5aae177061206086d5a1428c7c3c03200b91ae8420446d21d403de27af2018db02600111435202283c4a96d092c77c4b04c2b1e8c82259d826a0556d98f902e74f71d00cb209b1409f1be984081a860260c3a2e62008feb9b3540de8c646a187417d200bed4b0000110b834c810ecb200618741b51c0c2437a5201d8a964280105e08ac1492c0a1100c7702d6018732e3982f9d00ab011e6e09a3029f60eed01ce9ea7a40751caa140712819ef042b2ac71861c8703d40885424e808880b871040a36c8f022188d0580239dc80e1764a7c3e00d476a48822182117800a9da96007782160701083296e0071b7f6680ebd4d12213f6e092302b952b160d900059f01028f607a0764a3cab032b594cb815523099c09c128cdc1534146b1004b7680082151263500d058382407da858da125b6f03304b7823b942105d9058155097a4f019427b6a821105c47403e5d21920822690a103705a81c812faff7a00f34ed2fe26c656e321bda3e2a30126b2d6b00f2d2b12620ac3a2e60abf6767a803abaa1106b619c93828123695404271945d816024e9000ce0efc4e17e274cf311dd7120702009c609c0d416f9320268e48ee004574802820e1312242e08cf3ee07580f1f7030151ef00131a0b9e80485a439808026e4260b1958ebd80c9aa997010203ba84274c8a55c042118e30015f144a080b1862512015e32adb08317364b85e696065c0a09a907e01cae0d3003412b11b04eeb792c00cf06fc8c176e349d101266e6a800383427400961ae030000e52acf10403fb5700feb712180449c598e18301c8970c181760601a19dd8100cb1740d6050c38695039c4c265013bb3a41400b0e8d6a05087367104042b009819f1348c401c4cad7c08281842208d86f48c01892f21bc0ee0d72dc0734339e002ae64c5d01ba28932c4799b21ae07209bc2a0b961c6ef81688799d000ad25d103470d547a03c7094cf8997a4072c0ae16db24024ce102a0c042281a012f9f79a008b1ab11c0058e240100ee37b568026b6655c0ce16391e07984057a031f53eb400f3a3f9a0088d254a602f4d753003d2286a605748b797c2d1126b2c04febd18900716f273017920085c4fc0901ae05243ae7f00c85a11685f88d03e40bdd5a2e2067019e2f03ef2ac3781e48945fc01cc5d58a22f8da8c7091c1ed5e803636e44c2f38d11ee0400b9ddd013830d55804fb644dc2275b0286106adf84208ac48b3e00a6361454014941cbe14d4c8515038e4548901fd8cd058223991b94174863d7a00d334f54051831f5584fa8452002274dc46203d52688f818b0d68e003404257e10f2ddc830a0a5fad5843c8efaec0f8cab04610609da5e004a678c78d3bafc55c02fd1ecec038cd606d0b9f4225c0087aca86c4509b48d007e226c0003385009185ada7b01443e49fd5400429526701c26a41d813906e9e80e1cea2aa0530b516b08306d42c015b0d696008c13bc2205fea3d5a124314141004bb651d00a010d44805a02ee4a03e30fe0d080bb6323c09758e1100036d904b099969e25817aa9a50c2ee08da58001ab85f408ae501208da0a8114c0b616d88e05aa4e236029d5e85d85ec8bf14c2eec95a0a17b22bc33037644a55806bb580f80f58108a24238d4c2403a60c2ae84d0b421040151a71c21030d587600836ac2585ac1486e005f1a28860596abd2803cd16e180112b1e018298d7d1c00464b1d9b096250b0e812f2fa39408191b454102accd3c039e3681c805e085a7c0dd852b3606da86c1008725aaf08431b285404bc1548e00438a01e600966787701a1a5010029057d9c6062e8dd5a0a79440fe0180a9513023719d1be0090d148e014e4b31781d98ff2680ce859baa01049423d02ff18d0281d78773a00ec06599207780c45103a31688500f2b1c0a00dc0ba29a0606719ba0b942f444813d2bb4d40e98549c206fc6fc6802d253c6100b0aa479007bd722a603b09e9ec01a463261010baca5ac0e5001248048437a52024c2492409073050f009bc95c740718564d10344450088186a6d0b007c8194d602a817a82081166c2305b39375740a0c70470009ccd46409935eea6852f9a38940e846b92402d8c789a00d93813009362ca37c0df87a25410c2cac9b031747e6d01351f27e40bbcd637c16fe5cca50b4626ec1059ea0e2a00de4c68f807383382f08616466381a99cc3a003153841405fe960be099925f318038b29018056069ce604b211e400b792fe3581c314e0b823a986a1e45523fa1103743122d85c88b328c06958293801a8c749501686262105b98af4b4099141adc12ee9260808ea3232e84f4a6f7302e440593e038ebe4ae03004508b005f31139c0d68e100605084d6150ab252a3881a30cd5ec0ad92ca8a03c6bd03902f4268e405292c82240cd4fa95c04f0a094a00da5b8bb818c9656300151772aa171624c550260520a185a81be2040c04f4aa801ea35a6d038c0121c8991a102444e24300ea163488c200b630e89b0126abf2c02b59358ce00743be6d0af94785a81969a24e00594e247222cab912c01342912c808130d0e0011d31bf426f044c1102b94c2820469a008b400bd6b2e6005c5265f09885ee47000a2d55c4083c6b47622e6bec3f010456aca8493ae04e40c4cd22a4013ac2c5009653e31004c12f12b00da0701be0220aa99e01dc19322855191d7c00dd80294e03287e2130aa1176fd85a489f51c079d32364012806a680ace2ecdb80fc2d61040d507722a04484622702324bec5817a1fd46805417b8d406b6364fc13441f09a015da6418c2dc44108806184958201674190400bf04d94420c920bf821b2be884116030d1b80d81ed81800d57620006b4248f102eb1acd90545a8212c2b611f0de06467582711f60b91b019c14f41c03b57b0d401dab98f201bb34f0d0043afa0d003e80f4b006703bd2f02b8376c901192a72ac0c88d51ac0520289f20288152fb0064aea3504b39200a006b43f02203343184985948dc5240d783292a06241c97b023b2950180ad29062c0365719c05268ba048035f0ee2d00dd1028c80a8453bc006a010ce100982c71f84e11018bc4d18a204410e0b253803033a862850c27b4f807cd5a928164a6806300e25c061802827b6c40a253508a04503d60e084e5d41f019512840005b56a0b80002929d901bf38cfd00b90ef8dc27315a97805bc64958010e540b405a78a00840c34ad24615848b80902fe3aa4280eeab612800696e18615985f17802fb094bd81900d64b0080c17c3403724521f005c490e785739cc3b402916e862043a531f60af9014b800182dc04023886f476006e07644023248ea581a203106c08a5450b243140322e02b30cada0037ace31828651dad82290b187d0ada2e0a701949351780b744cb08045a57de2015a56e6a807996488c008d6b02e021e3163400365a80904fb29911806015021402c6ae8a511805741f0517a7e0a00c647a9d8058a7b0c602f201eaf801fab44440c9c3a1b205e46dc5702124b4940042a217500a207e370051e8cc0801fe474b2813216e6c449550fa7416583004208913d6f7858711339087c94709c14526fdaf008c452e484b72a730403c153a14036290180
private def patch44 := 0x139dae780b26570b81a4399c1286c193f56c2dc240840293aefc9704687d66d02c607c54405c5c9690220f39814051c4fcf382703465ac13d984b3e04151826c08139ce0182b88976e023fa17d981b2e17ccc00be7a39082bd1275bc4c159866a00fb1b2780592236308d01b55d540e8e054320970a8e6900e789d4f02183f458c0c3d4b6d418964fb20020b96ab6026e28d8f40ca855f38063f24078027a90eeb8204c232e055b50096c017c387d903038c8e88174c2a96c20de67a6e014ab8b900d3847ad002c08804a809ea4face1a7e5f9f200203b7e384e64c53d000ecc379e086b008400bba78b2c80a30baf50000e523d201bf1ae60033c27dc581bec660c42e2dfbc6603932fd1801db0c9e502352fc9c44e35d6520059e427a60576128a501a4c780b0161082856146f2b52800389a634814dca03c00ac5b2638043b2e87d00eb94ee0018fadccf81072040b213e72fc2b0d710e0a582a99ea51408be52a9811772fd4b04703c16d86bd02f3f80891dadfe26940bf860d105a486017d4626b42a5e5100a000f271de00e09961d82be88a05c14b4cabcc2af035c9c14cd2a14880ce4bc31415311611804612b85801144abd10220187c0c0b6a3da86021f3140c037276540887840bb14025e63800115f2bd6f19c5583bd056c4537584262628501564ea2db04646c2f0825029b93c50f587cde04eaa676e034f7135a0239257a8413a1880b61a4c25a0311c94edc50973c7b34411d4ddd906840cd663017096c5205c403cd88030dff58c14be05fa704067cc9c0170c26874055cd076016e66ff53009896e6c8a66b2732c0f360d1320a9c69105054b3588806862685d815245730c11fc9c79005690e02901a145043030f893df6043cf52c70b7e75f2f86093e9228342802c4a04411c9c015631e007910fc9e1944612570ba2a34a243805601c6538616bd317421f24d30a079b028ff01816839e055d46f4e000fe314501956bc1c50bdf74f03859c02ddc8120d324e205768536f039b0d1a7029d9f925014a4c3b3013b627fab05054f29e00444ae25803fe4a2ee08dce288d01942fdd208f6c7e61805d24ba6c03b49537e02948fc2081361dde043119d29c0043505a6403fe2898680ac4a30c4139d26b78072d00178044e5433a84dbc4f83c0e808267a0888e90b80d044d48a021abb41440b7625ad004f91d4ea0a386d97d004649e3b06d561623a0864ed04600468a3118180386aac33c95684604dc0778f053231e88858445311811001bdc605ef089c812bd02fbf80ce816e8c0249c660201b2e46fc03c475cf10096c9927014ace916006e9084bd0bcd7ce8a801c3d7b040f7c4563203ff18da000c79306201e03b67340e0dde4101772fe8900d2739859806ac9437404e629bf01662e1a84034985471919c020d604c08abebc029d1e571052716aaf01d7bfb18012a9839781866d1dcb0a058ee768a09bb3244222e3bb0604631d87205042c2d501604571cc2bf9e04a42a320998b0cfc102ee025aaf31e832858020829c60460e04656b46200b23d1aa44b5615b1609b2aac2a0434630fe826529c4f414c4171cc140af428f0ca95f849821bb83348095a16bba03d010f8d04e145ebc062229494c131d382f404f4dc2c5019887ef50255ac750011ed998c005b6a1b1f09408fc4f8a879ce14008162fa500968a894c02036e36b00fa291d1408263414c19f215db13b6647980824119c96c0bf2149be0409194b203516e92a800bc7d23807816066403aab332e01a38e01d027aa141b40560adf0209cc3b5c400978f43f88f6c642c420e4b9f081694ffd0804e04a035005a4790a8008e1bbe4261cae2ee05062a88a8233028a240112391cc0928bb86c051719a5e0501a96cd833910c9e81804dd553051b10c2b8017c7619408622d82209b490ccc0cb818f0b00634732200088c5efa084479a9609db60f858421b47bec07cd42674020d1b4b100438de6000ccc6137025119161015770c88f009a5579f8943c373e407862e0ec046b13c6801926457f81b2bbf6680d588263e0872d3c580cef102b801593e77902dd1a8474101887b5e0381774b204f8c424f00149f1cc21a180985104af436c9025a24e5080808cbeba04770e51404ba344dd067d16a05c33acd11a80662f419010bc8c24a004a2dac8028dc596be06fcb9e8004120a7588134c360ec258e2b9261988259c9050009e4b82429a68442d5d8c4e012545a36a03950677d026203971401cd37e800295150ae0199860c00e4da2c63007b622828026876759049752e590105bfa79c116c034c6070239afa03eb6f42581f020aa58255e2790e05dc1df3003cd27f640607a5f91c447985df02846cfc2a01453abaa00cb4394ac25d5c5d2a11a66df5b08ee7214d0148c0a4f00e25db0fe09dc1d0c30cc9114c7108c868da432095606c100e72b5604b93e886827311a02413b04407404d10787e01f6725370069b2ab7409c9c34ac01983e3620bd56e41289d9aa09741334d30b20638bda86030e7c806817f3e531c11e905b5819b44a4130c9147891811c3ce7d830219322c03470d41e083883ac9023c9f56d802990ae7a0914441e504ae2d0b78009c3c33868e20e0d801b90718101c5828ae8011267c9402b82aeb808d29f53404d9100050862c3b07c05b5e444c09546ed1c00988667082561e130c0f7cacd280624f488d11bb84e4485f5b0762c0390a769e11cb0ad0503e56940585ea0fba8832ac6baf609287355b04cd1d83c0619299644119cf837418f882d6a03d435b418065a76c54052d94578090e8253403fd6465402402502280c99d2286363a8f6bf049d1eebd00e7c1905030d133356133f05cdf02c533580813f3f60e80e0c4b59209081b9c2049d3aa5302580d447004c9f13a6082c3d25503a060ce90165bcc4180e3976bfe0936650fb0055846040463157cf405944168017c0ca472137904962897f9d2b680ea5ab83006d8e008e0c9f01ea3853e3e62680b5c63e000884a8c15011a82e3606598a00f0246e0b108178ec3d4703826d61a8198b93360093db94400384c6298021537187024b15538401f1de3fa04b6f904100a26634c01ce09ba7801f9fcaa80207010fa01eb790cf01f8ada49422b205186189c98c62030a5413b8a398c06440e75a19500610e015d00ba8163602222414a843b188d4807c0bc8f2040955497863b9b03d031fc4e2a2139afc834047e18aa5822a9f94b800aa0116a09042713b018011393024694408803b0d6e320400c7a7012557809900e5bee0380c5dc494c04f4e9d67148d2482c821e24a3c02ef807ce40298b96ad0c6040a0c01f505592023386964e17ac71e2a02db66ef90e168527d010c5368cc091443808041f50a5f00c139c7ac206455e52060ae3c1a089104f9481e89439280e559692c17a4b651901b824589009fbe74000de85152806a0d093a02f871c2b01fb2bc2982d3d97ade07fa2f62410907ec2e0179b3c720090082dfc024af5957142c2e2e084a13ef0980e400b50a05aa01add0c870ce33824402305450d51a1b806bcd24a502336cef915c48b5a0408b1764e60018fc432046f00690058a37604411a80e26a052ace5fc01930a98901bf9bb98091a014a6616b6cbd230c2d48e2a82248b663c10493d8c208c0698420a111d57f00fc236b3c2101f494008987c45302c53735e0052248b8c04301b62c018cf2d4801db742c201e928b5900919654e607bc98d80041235ed4821aa141b46a29c426c0322f448e03e342cdc859b017a8410493004a15fcdb07001b05714b006bbd63442041bdbf808cc4045f044a2909400a4b3690c49ec6b5b818a84810000e33f97405daa3b7540aa109d3a031a7e6dc035465e0b05dd8f78cc0f30a742a0566e144c00ee4b36482139695d02934f9d7a17d697d2b0314592fc8140b7653c2888275d805eec51b3144432c580113890ba801c42de14001873eee0c62110018803bd40440a95c20f810ea04b09043605aba8027b6d7f00895d50b8182a449aa00af6b30a01ee27c3f40781d3a241698ca45c037a538d880623c63980c799526a1116f3c3b0c3e2be7d8469baf54c094569c9414dccd9d10ba1534b000e9240ac40a60d55580596da81504372e86e08e9ba73242100c5dd80340ecc4b14461ec5684ca3a740808c8f7d6202b4dadcb00d25075200ad05bbcc11301a8ca087e48ca000837707300e4aab9e0305892ae017d47e95a0c0c40831006437b6d430d023a4428445f8fb089811f7b0dacac55bc03784cde803fc1a2dc033b62c2c8dea26f13007d1cc13a06d6bb46e028d00f5d045e3935a84b19ab0f204e0dbce214233105b04e2afd8c02829c90bc033c78ec013f04465a8085a84a5406ddcf90007a88b52b03d0148f2811ab812b048b50853207fa1e19c04251828f01cd2b00140361c32f2085c49892021f33d5b00d71ddaec0fe43f33c272aa4d17011c6f0c780cf1ddaf0447909d7011c43cee6041e2a26c8012285a48103cbd20e4192ce202238c4a2c8002f3028f808d07a58006bcb848100f765506860c187210245441dca0134dcd9b00b07542b05632798a00f512094a01b0cae0a034e5d42889d62782e8047dc328607bc8a80501d56fa820129afa79c0edc1d3d8145298e69035b16f200059a38a982f850b90808384e477002b748150163afa6300b6971b3e0510d580303565a85084abb9709c020977c7a082847cd601a071c0c0c9e979b240bbd8a1e4180639d3b00a25373a01eaa1a29001599d3c81694b54b402b162aab06020214d821c9c89ba1084de95201696e69c0128a089d806e17fc0217be7e83e025f0f55381d39976c8306c3f89611b8e449c1348476e58128b5c0c009ccbd51807f403d470a1d6be7280f43731b402613750017be79c6f03e23c02881d1a294d02c5923bd4028ae1c2803204ecda019682491c09d99c9d80510bc1a2039643aaa01a52bc2c40e9cabb64049a6068c00ea4f138046f37349c04918e3c60546c5127040d0ee1d00848fcb182d3c83c3e081a0d004025e4033201f79801c822bdc380e0320b5a1a0c030ae5d8107948a7810185400210f2c8dd908f765edf802138220c04acc355e266086dd501ec2c14f010db364f40fd8679b01542aadd10b6a4d6870197a6863822e5bf01417b46a82b09ee64ebe05002c77f80574dd53a0604ad94e037d190f305b90617d425f9b48cc06fa7bd7a034c13d09010f01aa700ec8cd28c07ec2a81b00aa658d781f48b639c0ef4922c601168868402945bcbe8110b46144097c0551247b04550d03684e44d0014b663f408459d1e270b8b5618032956c338012b6f2a02e750f84a0508c60b909830655781c71ed4fc0708fa4ec02b4d68ee02a06202505749b7884013553c7400a4dc06f02a35e49005353251b40ef09ea7a06b69e83b019469a7980893475240aa1830a805c622a4908196b6848028aba8900d1022c0e011ac29cc0091686ac19b92442dc80cd4c47402e441ea103e310c3b8421b6714c0cf09e3e805fe61a13034536ce105ba0d6714243117cd0074469d1403684a62688e13461f82c055f030157229e51033717f0005e990f18c2785603c214b2c4cb909b751f0b8150af03000489992a806e262d8a02a35a49801b1a4a1900411ab030069a9944601406a02884ef1559f84eccc98a207a431430014a5baec00452319802f4c4383610905ca94098f63ea60054096a8c04e1a31720088d44a102f03c0f184fcb2b0240261a9882068871597038a3c45484f7a408b00e4456ae807482a5450363034de09ac21d3f82679959de020473e74003f28d4900af966a08032c3a53802de62a7902da0571580baac87500ac1621e2024cc6959097a6740505d513535062b14ac2c0566b14cc02705cc6d902a8d6a584cc0f130406d0041a301eb5e2ab00b3b341f040d59f180041c0667102872df19045c3353c0073585a34039cbad70005f0e34b00cf2139004d750b8641416c3c730b8a34a4a842eafd64008fcbcc8c04760ce60083d6764e85702724dc0aec5245204cab70e6081464c8d80db98b9800dc8c3a4812e8bd16f031f394c884c031c3840888e146e0212b81a801dd6281a8082826a280a7d5f96407581b087012065e2901d702a0040d6c3532a047ebb0b000062b33e009cb005600decc91a005845d9fc01965dcaa00972a477406d07f4d4139234e6900061394304621b498801c42ed0c173a23ca5120e0732e01712215e00e843a0280378bb92d036730e8001b29c91380bcd388ac073826472099961e48809230649802b98c1e8073402c970334378a580ceb063142df8ab93e0492b10ff03960584705c591f0cc0d4ca8294067433998017b5da9e01b503a53809916588c008ec58e903543b20501b995c2f80ca451b5404d0939a602f3432a3055429e0e40d10a4aba1470b10fe02d64de5c00a2acb6200c012413c06fa4e06e02ae408d4804d31b0fc0e2866870048aaecfa094c00d36892ea0f75c06e93fb8636c068417020c5aa7281c607111c07696da1814aeb0884020c5ba5489c604905005f074cbe0154c582600bf42d1481a99b613400bd433c6125cc20a80b7127c4500be26977c06914bb4c264483c4c014360e39019d1df1ac08a1619b416ec45c4a032340c0581a28e455c0189811d8039277e180b0943e52019d1d70cc04dd70a6c16ec3a43e00da4390c81bc0602680ba510210010867a49006d6141b80dfa147ec0cecc31fe26ca48c9b0b790802485262b41840d18c299a467e6cc7613154004905a513f42023fc54cc0068666ca003423046d80b0af51580530b748806ea190370b542886481aa16f058001552b4c063c730e600526063084163011f828901ec5c01dcbf423024951c8b014aa810b00da473034156a675b0033a31e6181981235080b35270cc242a04e2f02743dcd905a31800680cc4aea2836d80cc3101b60912200e9ad022806094e2f6040aab0fe1b681260804ef2bd3b808bd5884826b0198e700d15ec2f819c01a5180be01a34a04d20de0a01cc458e985b307b0f40b600db8205689641909071f92681970fd4dc08506644205f480831035112864850d2ae0140d743702c11d6b3d1b00605e00d0021063950092d3c20c014a949d812575046108661d586c2c58dc13c04b27e9a11272138fa006224a76001116127c127cb5cab0262120fd8151a442f466f16187a0590049b8092a556a709302514a00b00eba9605fa3897002c6024dc015a23d05c00e8a3c76029856a2a0984596300d9c8f731828894c8ca01b4b782209ea54e5700ac2cb2840a0cafb8022a28d9ca00ee5b21480a22d00780a55250be044ca20b5030a30c6e0025ac44340cf07a85416783c838001f5b81f0099ad006046d5312f40538878fc0ad440618019e8132a023ad4faa605f44754800c719b1e04e2a725544a5d1a16805a24218411f653441816699a5104cb48b8e414bc6adab0b361364c81698126402cb87094c33d68c58b09b10811080328c08e80aa90d13c13d8a38c603200367f80f7a9423c0894353f812de61e0702d11e8bd10b59bb7d8031959a1002b4a8d07030e20c8100462cd0c4223d660a6024ca29530add2fe9280082a64c80bd8d501805e46c027029445c1f859609623c08713f09e15ae7409103012f046042129552c0a4c40b6c054c7b0fe
private def patch52 := 0xb4014002058d35223014f379cbc15cd0f19c0b3e1641e03d888691057191fec41618e288e0aa88c57b017281d7401679a3ea80f05fc4480ac68d1140ba08b69209bdc3d7780594227ba0b16550d902b8681a102c795c0580b3dee5a01024387df050b4d30600a5cdc2580cc6253fa10532f1b909149bc3f0153caa43c2f4dc7d22002696fb8045728f8c02c59441dc1065cec7c05e72452e04427beb98649bb03ac1355344b80aba9447602fc67b9580c9a2aedc460ce0f8c098c8868908dd319e7823736d810135195b1c0b1c1cc0803d87d90008accc157802926c8560092f471404348023b80ab439a9015213f84e1635169c3040d18d9f82af8aa6bc4f5da1574065c18793107598ca0811e4b82041608489a009d86c66a056d3884a8680aed4e00a78ecf3607111115d057e12870869f27b2a810e1bb45204f7298c50ba24fb9681784873d411cd9047409eebf52604d20e15084934cb00c10c9fa07c07780075d04c86ae5900321eeee893a995036017d2a5ab05583a691029c8d97d810b5c54222a107d6160a618473e01b536bb3432e1b701218caeb14209ca978370443cbf490154c0cb5809b8ca4f903fb81e6504bacbf2dc55cc531ce12c12e11804e819d3c05248acec8469a5b1d60a7887543122572387055397be6413e166abc01ad235eb04ff05b2a02778449ac0c7ded4fa0640fc25f0c106fd1688ce4ab4b805725e0580ad84a41500b015fe282723160d832c820d58064d00a38134a85cda82a104c6cc32758f384288ef206e00a7978300045aa0e20152847b1a086e0bf0a0d3543e87859f935dc000523ebf206f081344053e292c7809b9d3ea812f59f94018f0dcd5c04281e186826a97a97c3001095fa272a70341030a6817a810b3cdb304ea9e641817f097aeb02dd8d88b02b00eb2442184977700a7c62557044b702ce01dd273c107540c49541a6c4499f02f431dba84b6caa1000e44b668c124716228081f9600b84a5ca33e42c1a2f9961a8e6c0670b727a31384b1c239e433298a9180a4c121cf043d2f1730e8a26f3281514b1a2417b6d8a57036187e0800d84169ec1318714dc29e010636254b2e22585b2b7ca3425c1c76060a5e0a9a304c36300e01ecbd3640130d8b8b010389378c04fd2e8fe0aa11683c810a11dd860a804752602da8c660858f4236c413793536403e0c932f051c3d0a9015ca6bd4053716a1b404a8fc67b042b776150458c3c9280e35cb494166af3243019a159d28aa40e433805224a21e033d2311e04407367480c3b6cc38113178c6200a5278c00d451f85e89c541c1e40a858be200028247ab04cb53cc70021c448c80d7e0a2c8049687370009b922970078c0aa140f19355ca092e39a8d016f6799306852224b8125d7335a057b11977052723ab300e747f4a0149ce29ac00d32392e027a7b73c828a8c76c85380ab4280a863104b02b4890b6827ba5947807663ca6c022b24ca00529092b2011947a1b80a1633184033a90f7200cf8691a8154bf48dc0ef1e92cc045f1dc1809108fca6856841a740125900c8a29de925360b6d2179d80413d7abc03b8c0f2664a9191061ceb1f0fa852946d024225e478c218b04aeae04d316d1181934244840dc9e13da3030d5b10053501046001ec814903299810d20a1a4998203bd7cc3102931751ac0e90bee2a36f5018bf0498626310209ba619404222e3700a641c0190a688c41a826a25e57c0ab61d2be04e30a1cc029c89a75826d9977601264bdca0199e5edf90cfc41a7601cb3dc53801fa409b809e26d9890a6a263b885463ea8d41129b582821251a18209ac8f033029609c01c1081c29ec27185cf1804285b5170229b1a65014104431413ccf1a8c02a184ec8026604e84814a02301609e0890d704814990b02709fd5b0055a2537a0178fe66904bd54a7601b90e5ca00a262786000b30da0104f9338a702860795542039e9d2800791f02c02fe42b9484ffa9bce4211cfe6e626925d32905142b82e8201b9432826ca2531e07f60dadf0c4621350022734e15010ddb307a0910bbcf304c442cc8028010a53812dd5507e1372fb25204585e0d0814a82bd800ae61a9380606f29fc03228263181304404442c38cee6001691c09609ea6df63022a32c3ec34584804a05b2bd2db0cee266ba010b36ab040b3217078027d1ac3800ae151c200a5075e000e01f181223ad174160373788b90a63a622a853b09c2c601a51ac3c08403e3b40541c363300f8dadb5402f7170d60a6e259ac0046178dd40a198cdaa017f19c8a14c910ced01b5be607401fdf6ca807eee04dc14f40d4aa825ea7418805460d3ee0a1614c7809a66c766167493f5580a461a04e03ef02dea0d071262201bfaaaa9c0c659e4fc13d3011f6042769e4c01aa3e81a813241638c296a9391014a6450c302820270787360fd93c0194a033d008384aeb05fd33568810ada3894062e3032a025a86c0f014d9f8cb0321d1838603cf11c9804d440627018c13bc882a561383e0648bee9e032e5036b82670006a0287415ebe0706f1879031c7ec4f052aa44c980c4defab0045278340020e854a1004f196d8802de093d005c6d4270006a405a901c73aa4080ad1f2b4a19b86983314506062d801137babc0f887dd76068ca96af04ae49a2c8116262c7029060b2a807c0dc0cf11b97f0f70078241cf80ffd9d2880026eaa7b04662ab158562aa7b6c328d2b0dc0100dfea1047854c69005c4463080ea9bf2742390f4e2101e07ece980824285d40d1164d1e097474cf90c1a2d1398466444174068e1b11e09c033c6a0aef6a724800442f50c2118e869405070307e1c9b0e0e702222477780af1c642211c40f75a044e5a40f086e4380880b11f715a16da70ec704d31322f000dbba9101168d3bf209149388000d3810d204704244a027715addc0956740b003dd0cb4f06670761f04b619eca0072c87e90045c5088c006d02ed48130c9887807becbd18042c04b29022da665343318738640602c6a53048048655024c9415d012c08e2400890851cb0231768f985aab6f61c12dca491802b2a8af80ad23917a00c540f4742f196bbbe1606e61880c4d25b04025902e42810f9551c60330a9aeb096977507025a8333482ce5aeb700662ea00c04ba05e18824d9ba11032b4869900650ea85404b705445864e1aa0a442dc5fe8408c88654700745c36b89be9b7a840f4d960dc06aade917018c7d0c106302522b429fdf103e03ecff46f03e95cca5805cc094580f88b1cbe149afac5b0bf22912a01520ccc1c109d5997008a297cd00252782c0020fab637c2919f394e15a6a4a9d0caa0cc280601a8f64409cde12a0019103c6f04a203667813d861c384889f60ea072e6c28004a50f00a0111a61b702fb56ba5849145dcb8017505596814c80bc0808f1bebfe024047f2a0bb544f1b85373837680a0dd031005b8eb80f00665b162009185ecb804e59650c192606ce900ea66542823e19d2fc11e8df848090a47cf2029c1137c824a0d114c0c15c992417dab74a80c821d48980d5ad0ac011111e9b4109c4ef25014a6e31c023718a44c0281c24562864331ed040a10d13020f8a782811b0b6262159606ee9043d47083087cbe84d8113092b56351aef49100ff3858800f0bd44881194f2002048af3c7201487dc67001232e9f40649e92a613026830b133924d5882410fe2c811088bb660616e141609bd68525063d14d01c29a5555201876795500b9264e2400ee3d82b42cf1b208a035cf840302166f2f2007b3c36400e399116c1906124780c7b22e2880eebd42fc0679f087807a89d5a50c3c21ad60113195bbc42e0be620185a62da303ea09b180469bdb4a423f1295c001c4fac4b04081c10101c8b1a1dc0930b0dd4010071f0100bc7d01d82391100f410a91d14c03fef208400147b08f888d3bc5e43100d726618e025cc6085563d38018d97ea78094500d8c07889f1950c1540eaf810b8bbbe00cfc7353410d4f0d66023b76e2c08e00f6c042b5dbd9b202f051b0203223ad42023312921405882de1816ccbd9740c28262d1017db6736001109c61603a6f203604612921b0077bdc1400ef15ca5201f6f311800356ed0281f0aaa0100f606044405ccc55d30c512408985da95f8bc0a55c2a1807ae93d8a12a859b20016e833b000435eb05208942e14802fb6c851022085a5b00229565541484eac18017f728d20187032aa00d4d3043405647ee9c04581407380291e2ba82591d32da009290ed001db76a6201e593485010cc39af018a84606c03b1584640011153bec0735db82404b0cc1ea119f4c956821214c58c00b9e29aa00ae86ad409d568efb8053bc90f82b3d6642218723812f0c252b4a405d21e67d4050d0bd9437d22a1e504271e0b001b72fe1380c45a088c075caec680421040c001953310602ae96642c169abf12503fd2bed0057f167a2810d8be906014ce8561008c722c881af2f839c0ba5a882821aceeca804451ee20000bb4d818307cbe22e164ec0d4413324c305005fb7d69807c8495b605f494a3502882f95405cc19e80c100d038b0076ca38ae128c5ceff060f1584380ed47a40415c2ca93012706e44901183861502279b9362057e6d684041e2b2798425bb21c40c5874cf204f000aba20c0762058092a16ae40739bea88076a1be00036f3850800d7980b280bad9a14a25cccacf803b3506350053840ba82fdc3d32c04465aeb80c3012e4a0cf5a21a640f781d382284a4ec4100d67501581203664340689c99460846110f701c34e73c05d58e27cc011978c821140e88830b0d626478210898350309c0014204f2d291403ab188f980dc1e0aac03b12ad2e0190dc18504241bc01018fb051900aa8f1cda068c915db026b6b45e805e39d22c0b6995922162abad2c040407ca60137b5c0400e8d38978033ae209e0a823d13a81303533840c5d80114019c9928b091a1fb6981b92b3070107c1310a05d8bb1610c1226637001e9baafc26199bb8614e4d4c48100970c8e8138030a8830309511a061663646026f00d5085832d05840364bcd8805007127704092900e01b42b011400d0b658e068cb44310bfd2e64980aa362590024da237e265221e4d025461ad081e90d9640014119d2a068cb149303c835ea381ae2914740ff428a0807ee21d1803b445c148086b456782e9cfe27617b057135029765c2301f88544880255a5b2404d6cf4740404170058057b595b0217919d140174206c80bdf35c0009562098ec0d791cb0610d2e081503e326c83845aafe80045a5b220618040e40b0ad208134081233d68c2f94bf806009eb023809426aaa5004b3752f00fe85587203b4bd5d001b56a0850134af36080d50a73ea13d41faa50b6a4f03d047293facc01cdb025016d4984ea03e52901601d60626702fc8520a403b420ea400236e04908f0874a842eeceb8620532c3ca200c860eeb81eb16d03c0dd91e9de07d62d4440b514e86f0119b1d4980e850486c07d02588a0b4b007020497b6218c055cbfd30071e4919c03b50d4b28120b1a3ec08e59683c05924ee42092a53d148098b1169802492e4aa0626a7cd8095f08f5201319049b007980a5240446cb4140bdc0ca2e003ea5f94802f18c33a06b69683d008f0c75505ce9a340c2d20393d807a6200980bb53004180fa25d8842220815421236202a1016f690220dc30db6380cb91aaba04400d27d0b4147c9101c91dc2148d50ffa9e01a4cc144039c0fcb080d133b0fc0ed81f22c10b85829200a34f5188027309670085c3dcf006766b1a800c769a0a015f26468805399e952070077cc1099f2d73c81ac9ff4880ea4bc008122a13a9803c203848843834233c026da40ec07664d84f1b5246e3c0156a836002320bf50602a4cf00110546901981dc8d52380ce8a1384171e219560393088a780d02f05fc0d60f723c06aa1e9b702f326cff80ee2cd67c0df0bd2600044d0c33014808946800a2fa6680ee82d88803889b605034a3fc8d04493373200c989d398067c8d8b20a09594c00078af0660a1e59b17c134027a7d01215b0da08bc1049f001f4ba4f802986166f01500eb4301d98290f80ca0ef2ec0284a020702565da2f819103b77c0c5102ada0362c689700225270180c7ad4664031998150053251e22004a1054601aa9eb38046ad553880238cb407014c572e28536ad918004c1523be0496b987d02ef4f45084c930d3a4266914c4810dacc005126e09f2001b21cc2ac09217380e06f266c5013862885601a99ef128260d8a8e002e6c604e09653452a81b61634180708144d000d6c985500824611685ac1c32f06d542d2f0072c0e08401a10893481a29e43040dd8b49220460b80210b950982b81c88a020007797c89603bc76627010c59cc90174a5a34c0cb0253540220c5c7d03583446c00a00079c420498e9021618051cb011e6244700ebaf604801a85bcea0310c180c02275907b0063adb5e008592539a061a8c48400183db1f0155293034026977a9207101886802c249e9581c108028c210d6b2f8165a285900b0d386ab80d01239440c69091280044b8d5b0aae4ea7000ee2e91640db48d98001766425012d2338d600ec91390800d586040017cc241f037b0e81e806b2e94a4000d6b2c404c85ddfe0a255647d85b312b0fc26756f1c404c6a984500356005905b4117078010962af002f6bb494036604272051e83d8a02dd40e890125aaed7308926024601969d60a82da81899402986623900465e280812680a8840a180440e00e4c0805037207008014028e0582dc025868101069e3e088526f2981970885940d6c960dc01e6bd0ad03671704605b681315c02517b16c038261224018a440f881b50870d4072506bd806d60a43e035326c4381910e358c08d441c4011c262e3c0aa81a2f101439507880931471d6057a9500c089d3271d8121a4e5d806d951aa025f44198e023c2430681a216d014294d00362061a6a915008b0ff2c016022f3c429b12b27204d29214e009001b2b01780a367423dd6128406103dd7303540a86400041f784c02dd5a2ca16b814c6202bb3a8b485ae0361240d501395c06b41501601095be58018795a4d002653a36e041c2961d0b131fea890a6aa85480c58cc1aa14949f8dd08f6464f100a82d70680900b1bd4063a3ad3201435a25701312633bc0ce8019f22194981bc105c510ca01a58741f4068d62018056865980026004cfa00edaaa26c029d6e0a004908bd5f115a524ab802d92a8dc02113e328268205c8500f052cb18d769055940c642d25e35ec5b91d085253cad88aa0ce8bc023d5b23e04e097040012d52aa6009c2c12980a7036b7e03a6a848e032c1d252818598815800352a36454de5e5af01cc4b8b1816a98f4c802014f2900280ac0e3015a5468080b32715a4207d5822e341a6b9c9014e3b4f5042c2c32f02b683faec054e7e0ec031e0226e01779aa0bc0c94648e8053483cc4
private def patch60 := 0x14d4a8c78296ae80e3198d9390985a10d8e742cb441f48079115c8105614c855803b4859541251e28b60818fb9da0d6d324c28166cae1980d557ee680b1a4bcea00dd3e7e500514a282c0e161bbb010db16e910184259ea8a6d36e1081618c3130005f022ee025f517c809aa285d6416388511218e0cfa430ac79520800b4cc458813709ad4a07d309546043080c6902392c0a740ca8f170a05541dbb4044271f08803a4b56cc113c46e3c05f8a6367055f3de980023cd53381169c83ca051b2852e0cd305957865c0dfb180dba331c40a8c9f08604dc662a58656a22a6c16282600e19ecaadda053c5301584e5c9f6f035b083ad4052b2a83f056a39a6406bb1970942c1646092091cea87402438893081e1bc690815f49593006711e84604c76cc03800ec50a080c564116012ee457c80b8e8ac00820b40a0b00c783572201c933064047c6830181a1472064013a6518216271f8b0048046d5882859f38400a0640b3c22dd3102b056f2ee310124c945d4027248be4046114e3b150436517055dc9227c2e29bcd56028ea938d04547985286bc85816015e00f90a088cf58a20095930e7010f4ae0f814c93d83a0a8e3fdb00883978848148986e682f6937e1001b8ddb3602c08c0dd859d45e40c05c189ebe08c2ee46e0d1d43cd40048cc00200ebc38ea8046f2902d095f8972e02a41be4e035508daa404f720162008d505c801c1330b4c03d25b19c16c40b76c143b6feed00414807c451e49bd9e123cc9b530d45234c000d7965eb80df10e67a0aca22cb800be5b5b9027d02c90c071a529c218a8ed46c05333e6a10278a4177813b4bd4721545210aa035e6a56301d142241c14ecfa1e402e12acab089d91cd80850c6388c0a9a33af0090286a9102f47d13100e7c5885015747581403ed195e50a737536800f1c8262029f8d17121a26709bd132562d7d042abaabf81005eb26e023d1b5f700f66f38e01251ffe0c0f160789442382cbb3050c28af881c83869ac233a558d809a6bfc2204e9548a58672ace3880f493c5d0045f2346c0331313ae00f697ae6411f8b5554072cf29ff00ee5e3ac80834259c40e56032c20a225adc80d492b00c0213bad4b003f226c54136704a73048054b17028d95f6880cc22311e019aed6e401ed287cc06662e73600845256de02f912a12015f2e9cd8106c8427c4a414968a0478c871b04f74ec74805747c6380f0482644054d169250aaf83afc0633206a24149cdb1c2030b215160a8c0f5c0803234cc840e6031e6a09e88657d108692c0a801ac8d41831c1ae83426f105c1f03b00979385ed29aae40f780062027e092ec90d014a418808ac8f26032a804cd6054114d220c4f6f830825c2ef2540341326e20a68138f30d1736090826e2a81840d41f3b9619bc9ed22016366b8e01f234c8900a044def41a3c7083500087df48848348c0e02a2e17b780a505dc6a03f202d7f026f29815414c0798f604e4b731f00eb33bc600e147c1c80c4a1a12c0970b7c15051f2e46801a633ca7433d8f32c203dce1ad20cb659e6a80a4c784382f95c1b72043a5077c030155784048944779809b4826e60a5a1647e14f82c4cd048ac821885135b30d60928c14bb0c2a6f67f04683c1ac00c29d3c9e177cf58b5088d025ca8032c467a406719661e07f8eb46a04d919efd027a1d553c0b6017eba0976ae4b60d023269b02520ae92c2b493be400914a3dcf05083646c015536eaa02979136980481160c601ea8c66f828b8fc37810edb214a0788eb15500998e8708c97327c3804254fe9007f4d81a702f0447938a1c3365d013cce423809305a236011c0e3c3826826f14c0b95625e6173ee81ac046465a3d8097384b3401ae31a8405ea4ab4304385f0e7017d9eaca412f94217218c8c980f083e8e2000173a66c3c07d1e44d603322537a01538cc39027e8994f831619688411a50d5cf04a43e2ed01700b4d1c4c6a070ae314d115a002cc7face85614282c8302d5bc7807d8d49ae047e5e24a8024b08c50130c053da07c456ed1044467e3b044946a074125ce040421990a1e7141d6ce310020c690381348f9a6a0722f28bb03bb00178026d15260c137cf31c606eeea59603d86eead0186b2ca380aacf365e070ed7a0602be7192b020ab4d4500c1541dd42870cdc9b14fb0026f012d21ecc807262595021a316c9302ab7cce38217af467c7275449aa0428ab31104fd0de150252274380095a1894e00fe1877404253b1370070c346442ac9d2c5e19aa7ac59145a5fe4a006e43c5a405862320a19b86bc9a09126137d002640c7dc0bedfe13c059ae2a3c03e146d4100d2c452900d49e1a6a188ac4c1900e978d2e814e4084b40e2d12d7819d4240d609228944a8643280484049962624196888cc001b983cbf01b6b3a8840598dce9e298e3dd6d002481eeb02131b098033983517c015d0e93314d31949f008d955d704315d04fe00a6fda0900c56896602730d70e00dc92156e056ef2dc2026f83053027406001426195de12094c9083004c43b21c8121bbe85822485d6c603e6eb24604d12e84c864fa303c4538c338b407a2d94e60bc2335558163b868882ce5c03a808fc8a58103f54692a0a6d10c0b4201a1f17047e4d3406036b6cce18148be45ec0c01a847409842914e017e8429e850a4174000ad1bac6e0918441d6008280ee080fb3e176c02a61d13a093e305b414d714c18826713b0804cb9e09b80924209cf00dd731370590bcc16813385519a05decc258009b846a10149bf92d80cc9bf374069ee94fc13706dac301b539341c06e41a6920329094a701e5759140072c2a37c0b39e2ace06b201ae504040f33c80059acd00106568abc04a30107c04af3580005c13832d80a5d7254a18f4469ca008a8369600e68b9cf804f411e940304eca240ca120ab0022a9b677c01d8bee82095e4cd0202ae5c94c80152cfbb00e09c10c4041efe136132e75e4c008a4240e010393cba8084ab848e04544d894820130d00045bcb766c096c334c4048a300b199cbb6c174867012e7c2009084920a9a73ce6056bbd00141270cf1a4164aeb84004873b487807d8e3d080c713154801e30412029ea7b0d2013eb299b00e01704261534f844f130077632822da6f2882d3141cf008f24c59e018a501798002b39a780b2d61d20106c6ef2d042b24f1106481943f803d4c3662196403c00086d7e0c988fbbbe7200d0dc98201674c161a02d67860400594160300fc56ea88269e792a701e67f2660502bea478098d4ed7c06a6ce5b60a2b7e20005a13892e411493600207a6c112a101b7eead05833a70c431e868afe01bf0346c04a30de51024c89b3a047cdf222607a6c34ac0bf4482f200ff3ef0c009d857e1012c50041d09168045782320c169402ba029581410de21804342eaef82329f43b40e20e24f604d6d6a1703c962812824a05134411f8be9b60626d758c015656965020d9977c00f80b84820632e306e013c7ec6b05413797440ec8594f418ee0ad5c03521275a80143948643208951d20258fad1e005b7b2c20192105b0825c9eea84070679a670420498a8024609f27826bdf50e0071cc156b00fa7e4610046b5e9384d21a72500218e2a101434402ae05c3a9280c0fa8bcc400532ec0a2048415852811836380c1158fd09a040e3d307024574cb28224a0d2d82035e134418dc4c10502f23215d85051b5bc411809a28608dc624140a301898001f21be82410c093384054ec522202f36cca984d79debc831a8be8e80576db97e04024e2940463340964020df319e08f82840f00ca0af8d81d19ac918468de99ca01c8f117802692917300293ea1b81104b22e6113ab3ea9043f42811023c0a41bc31980ba541234922dd01421af8880cfb6a8240cc597ad000ce5a30c002433d8281e50e78ec079532578081c9cc2008f65bd4c060e08776846001be1a13c4f2875046e0aa6601e52bf3ec08b505d9403a6a7ea200761d188851d33585402f80ee2602eaf506a0217716c801223667180dc8a14de078e9e58403de51492818600eac40059ee8f240d0f68b101936b507820f1196c40ca43354215f0d096303ee3ead580d739963411905c1120634d09140341652870556b0f7e430a4a92f207ee9a8c90bdc35af205a13381a40321e99120776769fb03826005082179f40bc4da9712d6028ae81880bc65368c8895bce10010789432e062e9224e02e76ca57042735e84020dd085ba006cc6a59007f7927201953420c430a870b0408726cca8045522e050110b9d3d80435e5894085c750a7009d66f1c053c27e9d42d48f0c9414a8e191f023d708a1805093bbe8477cd9daa03d0ebc690a550f36c01023a902802159547e00c2f0cc80c401408f0092bb640c10a8a5a7e05b0b0a1200c6754a7850126ca502114315fe0370dbdb503121274a02190725340c284bd2e086834539029b6da760001b4a8500858e25840778a54ed09f25cb2585c8ad3294096c7a5960358d21f101647626684d6ba43b8c2754154818864186e00cc6ceef02081c743c21edde0540326d69cf0c233246789b4af30480225624f80620cb8ae00457686a822109f1c42cfd878f80370e412302fd6685e81541f3a040038ca5be06d0bac4108a36750700cc2e493003edcfa441502532ad01cc718898101a66a0c0fc1059e4053e9da490a063c9570536b7401808089859605a2d2c480aa85aefb0041bac3000c1583a940254e8cdb00a3722aa00e4b8a40c09e1b511c079088d4901ad49d4b01eea074a844cd714a027a294c77137d4e4c101bf0a78c00fe0ff80a01927d2c1019a5b92280d8b4a6fc2a5d93af8019ada5ac0c153004880d137b504044990422081c4cd200a8b644c482018075c00aa165be2229ee7c0d00f97482381d307980c0954e252e052011ea7041e1327882120ec1140d18dc446156cbed9a03e302ed105ee0616b0299dae13417145e1f309a54814485f28ab6240c296fa9e12c014ad30368217108050176b283004a71e426c4ad4ba004352f380124994a5406f135cdc079489c0b09f06e44381e69e346001489fd9a06c69d15f028b688108057ac0940505c0e8ec06d0a2d2100e15552e01f30765c8002dc794417da5bd04001f6aace05f39c51a00fe0c18da2816358ab041116c0106058a72f00e550a2c80596c290d1a874ed10004b38b220009197bac0272da53c02166c21601f21494a800c1c413c31b8c6dea0b10433000131876a640f2cf8154459ab398d018c6f009000f138b100b60e048a00bed995700d66bab480d0b7402403187e58c155eb9d7c04081022701b628e2640faca09e816fe141f503ed2a4540a000cf0682085c104607f4240cd007e3035a0561b120300b9096ca604b092e3a02f05e61381f88873a047dd81b6a11865e2b000cf674ce01328fca1807a17b398328edb88d1bcf1b2a901b5a7b0080f948b9b0061051e3103a429ac585c3a501506ac54b39000bcda4f903644dc6900d426a9300335b98300310bfdd101f32634a0072b5a4744a18a84d02644406200b744a65901a69bb72802d57c3d805c68b5ec00581f55a01c9226158045d314b0376e5114003832cccd8de81601f8466059d46024a832780a7155ede886fb6414c01a1b389201f69365e03bc24295819b08a82c2e20f125607b0470000add5b64081ea0e532c08717fadc0396d10810bcf2842e8041157a842b14fdc1217aa4401c028838d1c818ca8a41c22dcc952603d414e8f02b60ed2801851c779c0c392231a01d891a5802d75768800ce12ca3c07a5523e600fad6c0a00601b15301112e86004c8909b3826ce8b8d603a53881d81e982a2840e786f2cc07a23007a08546888e80593375140cdd182b007460e164030a400df80b733c3b804a1a5962049a985fc028d50adb01ac1566c844bda58f4179a3082208965750305c61ec1202f3834840048a0da6f0bba29022808bb4a1500f1c6504a0224c019d02a30092480f730e4780c492829802fe9f21800e65bce70120b0b02066ed951643284d0444138939c4c05152fa4440b6827450071e4f13803832c6a100052df73c2154f04da00e80c69902f4448cc00be28682003f87a51e034ac1152000a09d4c045c34217c082871cd806bc86461097665a5801da0b72980dd4622fe076044c33000a1ff4780e7aff4c0041964b9e158c1d22602634f0db00712b27a80d710883e13ecc4c1a1357432170108afa3b425957eac00524b1cbd03a81ec2d8530a52744004111490018ec295d00ef55ef1014826f63c0d7ceb9c405cc19a0800d966236002fb350380cecccaec06b273cfa01aa632100188a0d5582d50d725c072e1d0f201c76202d00be1359b4246d872500146af5cc09ad6243a857c80e7c82e8033938063c900b00292446e288539f7934404595926043eb90e5000d6580700881009dc0c2d08a8c0218af1bd03004c82a01ce8841c80b094b92200e6c352c0037566e801629aa76c09544a482018091e220399134420c991ea9100e64520de070844cd6018c57acd099722400820d1928d804ac821ed0306240e40c5faf5564023d8b9c400a8c1532026c3daf6819a1be4e826a834cce0204c6498038208e8081c603833c0795632b206fa5545602e708af70008b1b2e801a9899ce061a8f49400c86246d01c50f5160415d2243806302cdba00d560c850074b180f805f57a20a152a97d6111ed5c86a895292080c09353faf02230c20de036d1a68c01768f57582c102eb9813588e5fe0b34174c780340a69d00d148a2c205d47f165030c21cd881230438e00a45510e011cac4c39037f17e58005830b33c0e1062030070c238560b613140f00db1898f00e181307416c8528cd136f0807d00d11039440a2d421f206b45b4b8032a126c605700f974002ad7a23612f0b096701675c88a0580a2f0b42c809a2f005c0089d803513243c00e82ca4580b5d2b86002bebd0a700515e884811fab13182a44b93ca06aa554c408224a2fd01bb88109801a895cb612c4b6125035f2902700742f43942d60b083035ca8f84d03213c44800662ff1780c9ced098024cbc0c000a65f25984972f32300da059922115ebf83001635da3601b705413c2194f644a12503b65202894f65401518f478c0d985e00c1068bc4c401ea5667f81b18be0580d38799c0147aa40fc089d5e057819c1772d407416703004f69e0b60a8c4b67c0161a4803841012b3be16b6058b40ada45c2480c32dd0d0200d0ac1001f8bb8010b600d82b8174a0a2fc0d347418c05d0810cc023b5401000f82ba2302984efb681126bbc3c034f13a66001724878c4ccc919f41512399e4020e54a5f8072aaa5ac0b71029b4028eb7846228c4a86e016f8c46840ae47637c06a42dc2d01921231c01722090242ae05638205da3d98312e13b683853024e4b44cb8a4188052c8a91c02ed3ec35817515e58886602146c06143bd570afa3a25b80592b35340890e8b9a134cb143001b554e85006b0469200ab8cb31406764a456024f284f4003baa75880b24f422c069601049018556c7581930fe3f807fd508e806007200e022401b0580e926b59405ed619200330b041e01043d0ff818f14c3580a85149b8067a3a83f02024b6ac81a080026801f93535205228094002f01b6b584aa2c81b00d101906c1022aa94802a14347880be2ba26802855ba34067823865033a17c08019e8141a80c2cc9884063a4b0c80b0d20e8c81362552848bd0302ca050e9146e028d44e75051b0217e00c1cc511a0242af4c400304ecc6809b2c11ec09e4123a6020eb200e02b442a198925a573740c84451d80148ae0f9105a0d91c859902a2340a491988a11c20de34129618cd984dc1fc6f00cbc40044108ca8d2a008228f10806fa3f6c00cb80c00205201bdb7
private def patch68 := 0x1604f401c2b144153a02fb7637602aca850b02ace5b80a01109d3b70d971845581894943f80e65ea4ee0b2037ce101628d338067b3460dc0a293e71e11a1351360d931d83484f44cc37016502e1480b026d84d041184824807c286eb04cbc5ff3637e849b5100fa377e682a18a485c25344efb002bc853bd04c3702260138a50e6022048afb00b1a184c6158a0427902c88140ac14e9598681902f1c3b0c396d727820ab4ba400df6358c40aea74c8205006208781a43cda784e263116404f6adf7a00ae167ec0192c785102be246a10144a96f9c00dc2b5e801dbc4a2b06a2234c1617e29ff0f01b47998382c507c15c030a6b08c04e2feabb0c9e7400086a79657002dae36072076f1282c002e9aa38821040b0e8065952f26056d2840108f4966cc0a8f98c8801251d280209a4d5c93037369774021388ccb81189e911e169304e2f0389832f30268040aa41610268520988da0010a079648a80b29d6ee84719dde100878fb822057227c79029fa23568029e6686c1ad45850d047277635808e3e5bbc15f44d0460798fb9db03fc0799e01dbc126600121b368e07a707d080d295264f82b20235382cddf34c841ff30c3e0cdd47118000eca665c0d7a2d15418e2b067012fe8f45986373af164131da30da19e4a75ad09ac95e8102a2a2d078125174c3e0a6c199e2052c4d86a81e998acdc4c0177e5609a431e830187914e181413abb7000d651b040450c9b3f0552342780129873ea006b5b265a196e77e7500e9950a70243b7d3900f34356820a489d4750074972318574c761d0073e529a80916d6d5a051a127028252261948155042a820aac514db02343c9c804894956281019deb3e17310a4d2050c2c2fe8101c944500ec9d9c4605ccca709134788e7d848a4ae2182bea02c5e3a2a9a4f704b866052804d180eb4025e14cf8074a1d34704bd6543c82921d85bc2941b160e059f1c002047b1d95f0294a2c1d813cd52a281aac058a9015317dd70226118b74435e538060aa2090c40532166c1814b4665080b1236098035316df204313d167027f9ba73445f209cf0042f21cc80925179d482392bb8ac0d821887c15de81f55054609272029b9a61a8140d3c89c0a6448d430d450586f8698971440433248a4609fa4c1ea0cc153cd10c4f35cc7012b98c8d6045109a2701c98fa9e0206b7f7080a2a370a409f6939260a6e8e059029e93413c14c0392941a0e3c9cd05332cc58881ac6773447653fec20938a29f804b55f661090e4526b805fce67102a645884b03857b8d70656b08120005052f4207250187e0d222829982400e6a4414e45b08a0470f6a7c05361bc3b0580c0772c3405208600834752c602227535804f028ed4824e601cd6166caaefb025b8b49200024268f83440892e806389b31901d4561a30173a96c6c01ce4507e003f2285300d68c2d4864d2707a0112dafa100556b031a14255652d025faca1b01018ded9e1756ef590096634fc10883bc7aac43b24208409d697456081690c0f819d067d1421187272819ce93cd509518ee7381af3f55140411d0d8e056ce4689035281e1580a8c7915006f223b4c153700ded0426694c6817dbad91025a635a2611b31ec7f04a534110015e316b7833cd0597a04231216c14d54e8348284096568131d4b066179acaa360d1f0844b8231059a400fa05a5d604f869358042a6a6a880eaa30d602c01f9368198600e0d048923d2b025a96681c12317c0540a2c164d403ca7667c8222350298339c23b6a07c2b6a5c0d01090ac020e37a0c80d39f22c4134b180e303f06ecaf817e295bdc2aca12a4216cc40b1a039e09d830a890100b800056ae58036f16ca8008958799027e9752b82d85e82c2018507205049e394f981951f5c401260e2bfc0902a2da0012c8bc76804845f42809b61528831f6f8a5e0b030859d81c33b25c027762a0dc0a064b01803982ef798256a6e47812a54e07000622ab7d08226dd6881a9bed0d82ec5d918e0646fecda03070f99b00bf341b8c33fc918fa00daacf30020a88082012bc3c1400c5c9065409ca4a55604f42d45901e93626744da5ee84c094c9b91e040a6d822812e8f8d580fb1b6a662956a104500496397f0132365a68051e2525817aae502e0060892a706790a942c0b860320619ae760d8045062e2500fb916d7c12c5052d2085621a9503a455b4081e698ab1412694e06605c9034610cf62300b01e62b09782ea40ddd6196c4f9c00bba74214817b4041740892189ee033d1285f04e72f22e080bc3f56c24e5e5cae08e4b4c87036312982818cbef28001ba2a0420810262a604106945701ad3d21042e999c3ec08e660e1a0cf20703185cb37766c203cfeea029dc3587504e726e24024e8d67b41390a10e809a25a914098187e6181a4bca3a4295dee3be49943f15008d98846500944420e80e25cd9e4006b0b55e04e11a212025b9ff1200a7a0405a1174ee65504d22b42701a9bbd0581075812500118ef64b03c16e80102390db82c13681f8680356f12220cac18ac70485259c900b88d860817b65de94011f77f1d01b4b028e010cd7b810012b07d620083870370e35a843e004e5da48408b8a8ce6020f82e5d02690a70cc08b17e57e0872b70de017b115a7816dbe6084062a1507c097c09133039467cd9025d988218133c5603c00c109d1a00b07f6e080b242a0080e89404b809188f00c04141e1330129911cb0267869e8a02eb0315604154eaee0077019d3c12b0b91ec061aade9000ac7e4e20573bce3480dd86459e207460b410476294e2024622009800121317c092c4217f10227850d82169338c032a4c60862904475a200d05cd6d0100be460452ec40126026d054f7048642e380218a865ac024ca1680030c22b3d049a018b28216a596900671f730413ae2ef340bc76800682588fa26c215e03aa809083b18f0a347bca7025492c1c020488f6780382aeed2045c318da0e282782141189290e61354cf6830c0c550b6005e4151ac0c744ddc403b6fd4f4109b3cf8f843b37f94810695b9e828d8079b7032a668f3015621eb5425301ce6c03b2fd8dd118c32d9000a8889cd00b6849dea028a2873423a366c83021b2694d42cf1aa326109afb18302886cd0580b43bd77810502a470100c1c339000781467811d3c25dc11213216a048ef1162012b78ce680424073380fc96923810c2abedb007080869804c087ccc72607911c086c9d4d312332df83821828a1f0022c9a65402c4fd4e804423c0c38601ab74141161079ee00fefe90503bf6360d06009b283006a5f9864083ea58ab033c2995a081dc001fc1210b60060270fb50e089d4218281faad41700249f528009262044c00dd7e87604fa131c38115ce42680122fa93500b364b43020923763c30195b02201e4fd8a6019c7d83480dc33397c91610201415582d2eb025e7787b01aab5a24c0fb916b9a0166f912c031f5512204e33cb50811c825a662004fd43202456ccf981fc19380c0215f817001f0f793008ba70b0984da802c500af0375c401a400b210200736d6821b1386d40fa4dc40c089e06d9a0ba23832582408a12104aadc02d603d69c2c20918744ea82279285d811ec8605c0640d810903ef578080173019b44093d52526013ee91d312c97264c821a2361802fdcc7bea08ac7405804483e85381a32ee73011f02a82e0212e0e000c7a1300c80ffb896f04ba1c1124039cde1ec01f878c658526bae3e0032df30c2044c0b6fb033001f5504a2bd04540a2dd207e1752b4d3f0a991a56e021f1a04e00f5d12b8c0800279fe03b35889e0142af48ec2585eb12c074682a1302786251106378901cc116c949dc28448f01c0027748d98cc92ea9f00269e822605288f69a03a819928020310978426794156402541db0c04310aacf01c889b9805190708c8075cb749402037722709c1ad757c00b9ec86617e2a009b038b0153180e2281a9c261145556015aaf69e045c09a7101b8b150780635e196003287d6d903425d6ce04f3a10b1c0a491fd1e05bac69bf04102b4d30065896c1c0449e782e08c217038145c1dc0a01cfa247bc30c4e619606aec9047031d4173100fdb2488c089c245cc03c0e9911127b7200c816007baf42d7d5b35c1430e9c3e080f43f6a0117998b302f54d6bb0047ec5214025772c1181f185f7e80049bfb9808126fd6002cf50d2280dbbb12b026e99fc0c0456e193a022d7306300be158ba4001de29280668b31b702885ed0484993b834c10b0ae2380228ef85b03c02befd0195a897f00d41839a20402492d9034363424820420f28803c5dc168087253c20141e3745985e2288250309c9fa2a07ac9c40102315293380283bb0a42aac81558087c3e85503484530b01869489f00c58b8ce2173a28227015c7369300a1bb00888645d4016082475864040e3a65c05043626040059d2a3615bed08b709cd678f081eea0d4f823d9a1bf6083e39931138f56e5980ba224ac002ddd9090012ee058c03bc244f7016c34701c0ce16dab611d0ebc1c039a55c28059b2ee4a02ff4d8252085c4488803782171901c3abe1b80fcc6a33a181272c9b03c11f4f384b03a4078050dd1934181c70049027347d3701532aa864074119d3210eecb21104310904f01b72d40c42d6170960184255c5b0b490a72b8428228ac8069d923ee177a99c9c03f03ce7505453444a84a158337a06a4b3d0b0c2e0e63200b3b943502f2d2604a1712a311303145fa8681fb9395700a31663f21092e6ce303445d038811f3415bc053dcb10607f44195401e46d4980095a15a98303898196080c1613503096085681e0a2c35810245c228071c0e20701b65891d020116033041b980444083824431037c139098173b1b0681044321c2075087d4204011a28b018b2f909444c4205a20704a406d038252026812b3560600471c3180021096e8203d40d4c901a828b52400d5be2302290cf1b0012070c3681bf0e97f0073553476138a05ebc02e31b73408c137b0180f1507844080e134b6040701a5b020012407c0e84033a6046a16aa30066634f3813c32346c2aa58f95807ea314ee03eb2f20e01e69d72400611b617607ba6749e03724e46b89d39be5804e292d13007946c0fb018a6c67481ef9981300fb0a68fe0018df83909d74a52c81ce9fd4b02ec10a80406aa9754c03d624294819929c46426b41156200848269000514294581fc03320c064d04cf804eacac4202862713881e500659006055ec38039eb55f40b2b52e9280b93335fc0b594eb38005cdd46103ab4140601da1245c004f9504702558ae99a033a4c4b1045734b5840ee0f20520328436a5035c4ca758032b6636c0c25452c817c447827138346e5780efa3c9404d9487bba035c322a1018a6967c80aeb4d4300719344761302d1d0b09942994c04132ec7c8046c9ed482576346560b8726ad00140b0638c2de4edabe06ac9c820015b5ccf081eb0e531c0ed8c51c801f2d1932000f6b47201caa03208236862d580198d70bc02b35be8400342f2788262167bdc0506c34040bda08660007a0dcaa40d647b3ba075a698db033c2d0f101ee8930882a6950b4217b41a4940a825cc9c011f2f55740f0c8b1e404e8971f9131b478c4049420b9b807d55d3b8054eb253c03aa3544c01e982c2780f1c779901006d34f003d008c5505c39a44f802618fb06078a130f001215baee005d9f59d00d592906002f6d145400a86aa170032b3f4880cd8c8b88077654c2801de6620185c71df22800d9a51b20472c58511389016c4810931c2842e9482a5013f6a35f001ae66c30006bb4336805718fa8c03744ee7d00a369807018518f7842c893a93407640cd0302a754aaa0830093a6c0e84a21e8119e89e5402cf57848004789ba6809c8f743410cec398000b25c6e181ae12566c2c6c193ea17246a42c012725b42019d1636b424f18ca68007cc913303a92464001502835e80c7c1a3d40366c905308b86449681d98432680eb80f97007642c00501f14411101d212d1840e249fa240768010000b67120c5819a9fb5080afd501f017542a4a402515c66904fe2f54300b8d4518e14e2a3d7f1b19344d201b984b5a02bd9400580070ccc6f0a043352201d48890500cc116190075211c6003524004181ae1884ec0e6c7b8f400cea8de803951f05b01bf0db4a02d08dea720346c4c1a01cf514e580f42a069c0d0845b380292b598901866146681c98743040741818b224deb1c8b00b5638670126ab44c80969611d8166c66d5b13274582800763210540e680387a06608740602ee1d4f18103ab45a40a7cc03f405a6349f802f74a85e813c12b87c0a655293c271c228a503542969f05c29260b004c58b012438ca15c0230b3d4a901c800d21844cd8a0b606e84e4cb038a18244019992460c26258385806846f4f802463c8fd017587478405ed6d2a203a6a99890ae24ba5880d42fe058094d63810017cc050f01de0912a81971da3e803d490ccc0504ab03202fa322cc01bf8ff1200d10da9ba00a6c584310b96146700d285597002217b2540432929c400205a0c181ae1891f40958f0bd214046422602ce4cc5405970f95f823b4a94b600dabc53402ff3a6ad08d79bf8ac036c254d8128413a65036427864855d1e86700c80f01f2265e79c93011257ec381b116c09c498cf83aa12a630a5f01a4552c100b92fb16c2dbc8a10c03b8a956b000c4dcf581ae16526c0105858a405e074d61035230e3d818101c6d40de44b84003daa118a02ff12cd981ad1023bc0058044ce16e42d46901c13ed02884ab031d405e463ca405c4789590a173370685ad15512c0d486ba2605da8b0a012904f26804ee9918800dc81e0b416dc264780b3e2069a00012fc2c444403fcb81432ae0c001e3548a38d639ee59c02bd7e8c8055497cc901ce554a180951c78a468bc9642a04e004e0a00575e86089ab8443d00d20b310e15369b89009755cc06015e24c2b403097913803a49f98000515bc8b018e9cd0f80d18ae86e25560dddf0a3c18d09804e0d5948088cecbb836b82480b02f24063f80fcaba09c4cf02ea3a16b81304008a95d6398403aeb23403010340a1246b0927031935452815b1486bc0bb472b1c05b417dad0b0938e56017d9e72200ad0e6ada04dc9392403530984405a78932740d4c4b0be0134ac95a00135d21e019b80845003b94ab0206a421c13023850c69017804a6384824cbbe2062c195530927420f7802e2d93540a24a8b88248aa1c7d02be328bd00f4aa630801d95ca7a06485f0640b4a1342d804badb2a02c00e70a402fab10a902fa3b02c059f0f822024cd0bbca037ead0a9034a0f801844b2cf38c2618b0436060a658dd02d24143801961520180234b245a062464c6c08505b61b00c48e48a4030567980163e28119006759e64015f0586b02c7c39a3a067833827031405a9a858a98108001056a8bc052e309c00311232830037ace2980c3038a74153a74953011a1d11801110dc7e802256614006700ec7b020c17b0184ccab306c6645529ba00dc7d9f2087f4c4d1012a23848c28294687e067018c1700b25767781440e66fc06cd5507812a42262c0b042907a008c11489c46b955002005c865db19344e4ba811926b2dc02895e9b01150ad8f6094055a71013aa3c2e008614007e05c872025030c2666b01928c827028593f8260244af061032f0720701591fd2a02c6c1c1d0161458c36
private def patch76 := 0x4bab90d2c13cd952ea16c6eb6c80c627f00682c189b60013d996aba158d2b10a1d8c2708f02c7930420430083fc208c8fc49105415746482b2a591700d2e3334401ad2e1d3003a681bb824b2fd9744d7a0fc700aea7f4d60cb944553818944789002f6720764210227df0bda6676c050ea87e7414f162832084b0154605641b0e502c69263040895ea5fa024d3295f08359b86b8eb798259825926c88c0b0c261230ce76808981aec6457c0a95d7df4064121cff01176c9ac86769fb9940e69f7c7e07a6eea57041112da10408317df00bca25c22150d18e1a15840e67c044b803f5c43026b07813573090a0380017bd824b32d81452f50b514075d0959c033a357bf81fc3e37442eb053ed00828f61ba028894c6485e41b1d28286e2e4820aa29185903b4191b10201242c3c24b655b4a1aa68ec270466750b8810139fc5406cc317900049330d4034c894d0025122ba540c524085a05cf0da2500741b1e68086bafc682bfa409ac2832fe8ee0b976d75982b494845850a189d181ab66b12208fa97c8b829323166c6ea9bb53615b10964200b498a6106ad9e81a000a0b278604de81f920d771342702b615823c13559d0ba1a2eaccdf087496ea106b585b47c3049df39225487838e014c8315782b70913f415310b91c05b521c7b242c6014580fc4b11380aa8e871a0a9a3259c15035c624822c0bbbe4144012c5c0310ccf4d03c16555b8409b66cf005d232450068c6076b01ac523c181b99f5d3014804a40e13f51f1c604ee1892c8218801c3834e91c02e04ad1d9a00ac283d1c82b38d41cc25825a05c0388567ad05620a071828620871427a871f5c092c7a28d01fb8891a8233a03ac808aa363860888d2e060d591e06f80ad4975ac15708602e0998c704d00729640c829c8f663c157c338c01444f26c504e34e4e006a413b4986ddcbae9a121726d4c0c7d690c00066417a381448be39e03b68eb83029f8d2a301d9280be41051eb86c027cf8ec0013894c0680cf45086033d06dc44044506e5404b00c34304edc537ec0fe81b628078a3932c05510000506a787221c0dd89ce8e066311c1800e4767730203bd02a812ecfdc64054e2eb8303768501e86940266580e90c2e561a981d00101df91e0905adbb390c12e97d9fe10af2453002cc8ba588da619dd181099654de032f21d1201b55e1a10cbfc8e350001819f50086e8daa503bc6cb24827487286049318c63203e91e51100e683d2f00728c4e8854150a2662a287453204d5289110643b4303c0df428e7c1a4674c3b025179f450017471674043e4888809222a28602b18b24f008cc8f0a8144467b300926c3d20050d33caf023d16da200a61f947009722d24d01bc8fc5786918cb4fc3014e15ae2968bb82103303519f00e53acaec03ac9572a09aea90510c1a70aa485aec14298070d87e4016fceeddb04b65b62c02729986f80cae138400a56350170afe7871904a6326c64221df0d2017e2e4d6904d82a8f4869585908032f56180a0692873160b6b7550004e2c730d0342c49ae6015b2041e0c72598e201c5bf31001309580780358cc70705260624182221a4a6000ea3d9ae09e84e19901f788cc9818b3b58a40990bf6ca1537128360cc00b31001d40a6c442278a171211dc15b8d0ae38661d824a2c65400eb9e225408cccd45503ee71aa7852f33ab780519ff49c0a382f86300d76917f000b40991c14742b8d0088014eab04cd036fd027a0d86343410322b216b6fec9f01f136db38179bf8698061a30a18072ef701e02547bb1d806f3f89500dc9d93721884cfd060bb53177682898e40640a3dee43c03ab168d100b77495880a6c6438c0fb4555b802262838203f7694dc86780c16000da1f1a0a087a95a4700d08b4a600d9ae4c6410d952c3208de46264028b0a9ad8c1c86de080e09ed91a072c87ed802454a99a04ef4256f8004e3492815fd0547e09fe856cd824b2c90fc12316a150091c891dd0cbd3c0cc81903af7dc137828b420a103181a002b87ed005a4bb370414186a07a10b5194690aad840808242adc10001be320f21938abc18021b86c9a809cad8c7029e21a0c000911847e01b58829f0217346188076c90ec8101a40f750c6f177298261a054b02d79ccb8c07b6d19b2033062d4281833ed51031657c9f029dc594060cf90ee348135c2c0d812215989a1594bc6bf04b648a22000f33bb80487605348094c1d1e904795883602758463bc2d55c9b7a00e67f34e044561435822f2e22a007a927650040416b5602be81428809f353b000209fd40c067a6eaf504c636a7682472841a412b91413e250846f38229661f570d39bd87480d3c6060018624ca6403765334585c63a11f80c0105de421263e75e02c44917900dfc2e2380d753b54401c0ac30d045a3eef580413d28a80861e7be20884b5ce50aae21991013ab16a7c0f09ae1fe2648aa29d03453496f825b86d5700f5da61c017bc5fe8b04c129e650a6413f00c69cc9465416b8d91bc0a388241a822690a8b062ce1a83a164af183404b82a68082330d881c03359657c0212e6e58003a44795851ec003d00311d748404b0fdd0a2bb647d338197226b005240bdaf4337e9770a1cc60e4488111bf553007d5da41218ae9cd2f0c8f3d68600c0c2012013180a87a152c18b1f02f579a22024a0c9644111559950052ccd26504a03347709bd2d48c03208d52da07f402e7304734a23b013e3ef1f8073e08888010f0900104b520c4a80e9c0d238299d98ce02600c1e51023a4a378065991908004da06a3a24ea85ef309da772f780dc13bcc420aa0c1d6092e7185f03047449e02529711b00dddba97c03b8e9a0801e98083d820328a6c80751b5cac08e408dc10c4a0630380bac0a37c10e9472141482fcc3901057d4ce02580a80f80a55ec15801304cf39042857c24018eba40b010e4e03b001ae2c33a089431596801b081cf05290231b0085aa9ca8011e5117785478d0c2412808394e18ee7dcac012b81a0700de22ebf4300952ad60022ed9ff044c4c255862c24f0582f01463ee007ab62cc006776302040e053ce025160384a14347470201b976ce902330dd6a4527445986083e8d9a502936fee902021158dc2cbdc608606aad5d480b4c5152b807ca96b88119c87b240434ebdaf014c8022780b53aa7c031ecb1a46003ee2a3100cd695398a3810d5c04d79b50b602f65731e008d53d6f05d6324348317c07b5806b4d94b802995774504cf3e745c0ac1da156179a97ded20507f46f853ca22b3c0b38ceda6087c9701e04275120a0a4a01b02031d4d18ba0232f05ae01302fd8b003206cca4317cf90d617beb2d13003f64d4101dc30e0d852242295c0538ea4f700443ab8585d1b1b27c0ce989b8614a6e2daf0abf736798a450380200eb56b2ee18a02999e08de5bf55843ebee38810390036020eefc8aa004434388816e1cdae80c8ca5d6408c02e96c04870942c85de2f635c2cf59531c003e8eaef001774aef001eb9f7a00b7565c90101af0d9518237ba98863e0792f82bb1c406805c8216cf034750719011f33589c0c8da32ae128ce71d203200df5b80593eb1040bb42b59608d6550a302c04f73f823e09905c0f8867c5a043098eb901c778a8f0535bb302c119022a6e08608d08f01cb7a803822d9a921828a1df17408b44bd2b035f0ef4900b33dd1a42e08b0cd412d28fed900d76b11b01a028a8900ef07c4860086f70de094d2eb8005583048581160912240176e21ec03c30e520060c2521940f445b45e051c9e28409fb76e76022f8624204815a241a14ee92e9b0c5d1d66a8110bb31a810711496e08c62707e00de7a8290174b6a19c2405c53900022f543601ae7628e850c3ae1ec10f463ab401e2f443c045c0585e00b0b298f82538acdec15dcc819f000a4556b06190785e408b84d5c616cec4081032343f2905ab22f8902415e119e17bca1c3b00a7792430140841b380e6953aae00323aaff09a14376204e33b41100a3dbe97828566c0df09dd75068016c3630240659dc07e125ed2e0c0a5f0576988e6a50aa403c1de1b0082a8281f041f092c3008ab747280c017b35a0208ed4f308a4712d304d7b8c58c11304b0000030282fa01e56a0e902200cb37c28dd08548045adf536041b056c0060213f6482f88fa2e005e8a9208025f692ca017bb44094110c2815417a8964f6001d6ceed05f5a4324c255cb9dbe08744b83a124f6cea50dce24a67802508b5dc1392e2d3100fb7625b00cfb3380050b0bd0240700ac13503434d4f6803c29ca4002eddb84008307108304130b0bb08841dab3805046a5d224de86a8601b86370881b4a9262010643a2a808364bd200c052b0ac09679df9c40631c22a0014a692d700512257401a82f02240d0d7d9002450c6ddf041e2ca5380dd91fb482cad7d9de179e92c8c0bc6146ee8056b865742785bf9e2079884d2e018d72a2a05623244c4076db529a052ed501703575a8618929a569880a1d3b47a01e42dade030b6263908d4a2aa580ed50fa9007c08484204191e6650158af86784c798201635beaddce03435ce1000513923e400f0ebd7c082c4b886025d6ae6d00ac96eb18231dcd876041082a8c039b160fd010dae481007d194b7210f0ab2650b6757601804bb9809030781004408240cce90b97080fd857680c9d469eda68f200eccd5e1041501e6401cc0cf7c430580915a07349d81409ab6e67d81b7a4a6102f80982cc02caa925702c02273d853a147a400c597698a021adf110138651213019c20b7c404a139cea175293c9901e1698af055f1fb91c2e64c237c0640b3d17093b097660075aef8800e89291420450d64ae1c001a6770124090a8c0d1c01c6416569ed970b5e5009901d2249234701c7a85a01be5aabd02ff5e65906030b326810106414607b26a4ec04041ea01814c9e69540f6c6a2be03c0aa22e018b68cbb81a025466c02056746c03700deb90c031a6318195aca2e40ae98e01213e49a24f015737551816e3052280d5d520e201c0e005f02be6301201f019f22c0d55499d007a275436028a5ecbb008d2f88000e14d9b5010e63cec30344562448539813a30077daf82407ac2b5551b4755a0c815f0e49a82cad6191604b098e2a01946c26e856faa26740b0c5e4d007183d5cd03c837666805fb77248208d0e51200b4d555809636d61781712f2194223dae26202cecb58e037748c7d80e0b5b0a80c4d56a381492cace401646a29080043405f40131134fc111cdc44609c01095301eb03d4b421f9b803a1064dc0380a5e64e4d89312f9580264da81d217b6488bd01ad6a84a80bf34847c43d50bcf603a6cc13a00742635685718f390c084415526067055df909d565e9a813230e41c0a9d652d205e489dd90bd321c6c01ed04c3ac2f9c0f85806e8405c5015d65eb4013d1f38dc0f0482a480102252b111715371101cc0a66500f80400ce0534bccec000d686a400d1193a140d1d3b9240464bed6100786ba430054318678056d73ba402c0c5187028229f2a00242169bc022d8536206e08d04b01cc2e53e01383081380dc05f36c00cad605e02cd3b5020138b051900d7d238240568686250366394b1811e1259a4284d7130a17486b42e0101638b801e60401b80319a595035026263d0acb5866180d4a11938001da419807644acc1005867c7f05ce98f2f408318124c16ba8c05c01c165a430011b462dc09357d1ba16da0eda500be69015848ab225080ebc5d1f6077c2d43700486825f01121c590c0d184f39817624c831080d67e6681df0111e40e9868a0e177c03040029714d2105193002d842d140c3616fa671030ad9386f2013a2da38004719c06e00ecca912022460a31805db3a20c0c513515415d696d4c12040fd36057d26d41404ed990c00596aa494032b3c8b50007a548bc053984a82229ca7de803164927b89a28006c80d55009180110bd98200824c1108187a640e403f5968480522b107701a060e7b81bc1a617400b966b7610ecb999509de6084a00600f59f826b0b7cb4011400a850ba20f00685aa1f408c0b4d2a296073837c1e12c613b0701a99395980244f649c170e508a10b7e2b65d81439568640269938de00429122701d76080685c39392800a515b86c2314c24c8001c1793e8426b1241008cc8648004a4b2cc40b7c2007c04eaacf5540d70e482e0506ae474033d408310127ad402c2c08053b2259e43df101f6590a081612405742b5d19a9e05e643dd2032044e1381c88670604bfd2786210b2ab1c50b6f2be56009a30d2ac0dc45a228070419cd5038c13a10882f2d06402839681f403324f6540acb396d780c00a499048c1611f606148c0b1038c0c21b81aa87857005acea46e11dabb14a034e3921201998e26200e243b0de041830a4609d15e42c8583a3b0ec2805691ea24e066dfd0b0741689804030b36c22ed851ac16da400ed0283470ca050ea506fc2af50131805709d8bf030c318be007030f0ec0aa14196a1270c18761b203aa8a0513aca2c02131841a81118ad5a60b264041380dd2b35ac2b2cc9b760158a49cc03781ba4301660e178c0af0793d805949111600e26142f01bc8e01202dd87b0ae068e658d101961d529015b1087a44210c4c9e26bc1c51c014b3ef10019617d4e40a794290615c80add2093f516dd80c3aa06400854b344206f609011036724845094f82e80003410b4340396b90390b064363e84e42dc2fc0c24fa1ea05b461da301fd3ad01814c0148046131830b206b429d0c020a59a0c01252b20880a9d1da8006de29071015d2772401b29011f80b98bab2a017ec001200b348cfb80d92ae5480105789dc05da5a58e0a6b424d101b38792d0098d2faa406cc068c100724d8ed006e8189782375771c405e8878851168536c58062afc0c049c08dbfa05923adca0887522d800942e73340ae501ab0025030a5202fb31aae005802096c45d96b1ca15ea8407701425cc5205021e47a40ce859a66063e35d6009555cc2b006ea577682d2c791be0278b88b401b35a80b844a2ed2b00c8c632a602bab290b02e84006d00772ed00c0d1810a0e14daa087b02ef174cd80112e33940621659ba05982d5bd03421288301ae06910c0cb8c889a06761951e0a01564489054aec1bc2cacc512c24dea000109db2e70980d2ab742002d54d312267458853022454a1b85ab87217c06a96393802327ae0a03431547281ab83208002f56b1e40300a2d7200055c856006426f6d40ba056b2c045e9a13c0267104fc01a80a61b00860f5b9212c6b4c73119656a7e005f29560c26fcf93c6022eb48d013113405d856c1dd44807f9550aa05f06112b0a9d4982d007d29b5ac0388a84660316b109400311552380a12cb2f40d08760541194b742a02f23be3c8131273154282c49c26068636c0000110db23002328164c26853eac00070a497a09533c8fb017a0ae5bc0cac9c128166601cec00805b61d80f02963a40d044789404f6555be017455c7b816e1f50a80cd05b17c05dc690fa0299058e4019802b38807e46cc18046aa040c03350b860005a2c735808353a21202f8749ee00743e4fb00cb2b50a40c84a305423a4a88710b3616610819d02b0bc264d5596e102680deb032c1225d80a001b8bc049d608c82314ac82d007554899808e9d67c805cd2332e04de9248600b918d1880ffa8a14404d1569be135aa48e9183032b0881691a64180bd8cd06815387612e
private def patch84 := 0x32e7e34f81b18cee58157006402017c3e3e3036d6f57584d7a4cee42fe9775e6088aef1ee126d94cce82b11c768c043a46c8834f0cd35a033d92232106b4e520020c26631a10752f1cc0bee04db088acc869141620222a82a46bb8fe0be688a1c02481a6ba829b1de6100b26460ae01a29b42701c1c73128140981ade129c11bdd14088545f08e94c4538410a7109818f652f010b198acfa01f81f1cf83419948000491300c704e76ae3c025139f41c1321a33260a867a9cc033a4cfb4864f2aa9f834398b00e04e9259a603678a2ce017f4990bc0bf99ce5605f9260750306918830e7b8d5a1c12119b44c10112521801f39827e06be89f4fc34b8a843e04f12894a004080973809c284e901355af8c00858e3a2704b1716080043cd424455603db8a085ee1a2a000d5c9c5001bc5c9d87154a6e121124057d4031689cee0251077b5c0d9cabef00974dd88c03f88403d844345f9b02669bae781aba5c96c08a8299e5827687aa0c13d946bc61a14bd808013392af2058443e7fc07865b9e0013afeee000fb9960502550fcb080fb86c6862a4029a2b00b8369df82728c6a0c406d4873419b4786650855926f782a79945e403ae5631c058b12a0903ec74b1984b84c311815f0060880a123c24a0565368210089cc51d815bc5321a215ad3b5002644e7bf021bb9c7400cf200c740a48a24fb0bea82a5580c609ef0432e1af81c04ea7bf920af80f1c801313d7b0c350d198c800f0c5b6514e23c123014bb5ac500a5e4227e062046b840b8f87c6501a7c5933001a825f8a044a353af107b9727b02b48e73082b34cef100abc5e871049514d6104044bd06833e9303800ac44fc7b08c6904f500c64b11a84ec9785b807a010b4001d5775758041cb91f810816854419bc0126c08808095c02a41ab42c155cba128059d105df03414a7a10192bf88d01290b453407902eb3e153a3f8788147c68650844a453720a668c09202d38c4b00640b821e82cd21e2ec210d1edea00699680b8a7cac230009890070603a492b8604e80bf2781f70c2c980e01b3d322a089756b0d532665881af25dcb41548a98b808c68c69c03038090f825ea7a7fc0f1dfd25203fafda95047f4094602a70d23e0134d7c17c0aac044a502358d4ce8592c5302c05408b75600261abb318b98732b810c46070c15185d23622ed0fe3a032484ecf01b043625c12893bc3e0aa41604000b58094d006532bcf4346d1e0860a94040cb05243dc7a066ba517201160f055619386867400e302fd502a110c26c8eb1a44ec01124efa20b0a7912902a28231c807de4305235d00c76f01a98ecb0828b9ea3cc092e32a6c03ef105ee1292882cc0e898716a809ca360de078ae45f60c576ee1c8095050e7c090e3a06a04c4c031b03b453767028722109c128c96ccc07ecc225c05371145e010d177e04000daf61c18b0d5d2e0d2e2765a8cb79ece0414350a01e029cb874305163b455824eb131482808c9efc190cc4d3b0cf334ed48216a4aa4421424221016280b3580c235673201b14161d80fb5df1cc19da9c05504733b938027fa302802f9d894aa06bb050b30c123bd61861a9f9a800b0dbbd540a6000ca5004263995053f45d1000c561711c477af6cb609958a2d80045a28dd0245a4100a01671ed0a04fa378ad866aa9305c53a01dbc809d2948c0051e2646c02808f464c31eccbcd2146af4e6f01b18d29201ddbd827029063012614cee16b0049161037015e39e9e804023a20a058b0e8db0bca73ec300669cddf03200774e4091066e4f10ad8ee7480a83fb96807ed6965011651b9310bde7666c826da5f2e034884901c084c76ea0036145580828e0eb2580595e1530176ae4db7093a0d5c48085b14c64132107b24129e7b36d02ce85a7480be46d1ac0af5edc2408b400291030b7eacb0228033a680cc5ea384091092def010f8e04001c03ce540b0ecd051c08ba47e80002286eef8e1bb116a452fd1a2d809da8004003dd44f5909e539c528031e351ae0a122a0fe006d8d46a85c82dca3c46a61bb4a16ccf3d5f008a079c1006a0c1dfc09f21e0d801a70023812b185c28006bc4f5a813f4b5924099a8c0da01b16437a02562980240db13859c083cd884601f12bfb10c194574a800ee3286c1834d8475050519600061bb3c31c09bcfb676055488f250ad283a22007d2d3c84261d7162409c81f175044e61a8c827386a59c0f78d557619f848000049d1fb0701b6bcd3f031541f4e40922acc8204516146e8593853c9011e8efc08061a1eb2b045d5d08e023f2cd1f428d54f620068ee3dea04ea0ae9681232ffb800d2544d88159b01d0c03c90fd6b001d2e3c44114166aec093e35df81ceb0bc820401a31d20306d83b120658f61210ae280a1c8082b32b8026ac6dec2062cf4966027a7beec82738f53901338452fe09e40005c18468a41b82182ae75812fd0a1120020f524d03224ff67825b0f16d004595f62c014481f4c0aed49979823cab52b80575f4438105cf1e5a00f688a6e0e07afa680231a258a6007712c8a0402672900430c3258813789f11816feeacd104c53a84f827190409c292e11098098c0d5730a4384433867280221031bd33af205090210904e40183f8083c2957809e9fdaa2089eb74c609bd83ea381acbb63a413687a96001d31040601567692904522b6c3c097e069e8072ae587112c67f20f024323553007b2109d418e48799f00597f6f10984372824034df53fe09b40306a00734939610de4272b410b5652c2021cceabd085c76b27091f23dc302036181fa296038d6f1c31470fb8073c361481314b5068030d094ec00ef830b70047c2c42013384d17207fe1ba86049c43c0d0016c3616801f516e5c195654d5104cf0de3c00b44165242e118242627d6cf81604c60f07681fe8cfa000659becde079000aaa03ea5a0e601e9150a501030db49c12fd0981d0c1f4050e0c743b58e821ca0c2ae18ea9ac5b148d184d80131152c8809e1a84ba079a12ea00a677b2bc006842434c32a0d90f6177694e5100a684a55866002b2900f514ac1a06a6c022a148144c6501b638e1ac0cf542d18096e4e821039132154012dbf62c811fcf328a042b0201e00286495c880dc085b812c408a2804470103204ba1ae2485f032c1d00f459d8840480fd8c70be5325310541bd74a42e69b28840832b0d2203c86760d897d3bc12412d4100040180d827a080d36196824a06155c0a81e995408ea0e9af08742279d009c2efb08068a038fe0750d304003506f483025404634827cc4fe52045ef9cf80b386bec7005fc130280e09b18ae15c4ee42703946947005fd02b958234908e2608b69342601ff6b32601743178c831bc85b2216fc78e81081579ae401a499dab00bedd20c4212efd14304733be55002ca3fc080e19a51880750c9cf203f429d1d0192ae08c00359cec1e053cea14503f4558a7858db217a012541711c07bc15e5802fa24569854fbbc08c0f31820d01824a64e203e248eed80b73e841004c50b5fa07160ea910066790d600ed237b900650e2e0a081291d900aa9722b00003a9db502eed801d217c4a816e09273e18185473637741214820e80288f218a11f47a282024581f0a80f486a49c1298f6d3204851aa1f046db5f9100929c7b4a0296fa8a70a5a74ea80548ba73f00b85abb4407c83363a044b040d406390fd428083db1c140738c64aa116b7d20b023580451c2f1d7793210049fed803476ba23062b99f4640e84dac9c0790bac9b099f5ad4e023f0b926c0b31cc81a086690c5803b00a7328044aa6b0c2d799a22806ecbb59703bc2c3228023b199f810f8f523e0562e7c62046e2be1402029547cc0651a0c86074cc203f01ea79e4686331850f80f114e3021864285bf094d778bd02281dc10011e8300a8047e8e6be03fe5283c814daf78e00601984a4082e211e704113e8c38e2e16339c119c729ec0208f64ef0bed5465600a83b4610303c9fbb208da464461a7b712aa821b9c54d80f94f63ac05b8602b612e32495e8ddc27e68c1114d5a0008c82a0f5035360abb05bbb1e16800193559a017ef744603296a04d04f4bc01f02ef4a5c5806c6a99da02d54014905433962043174681a211304f30404054a46802248af5080b49ae27a14ca9029f03be472df818f298870097dcd17a1460476e204273c27e02040c774810f4d79640422eb4ac042c2d2ad00b9b607e80515e580007801da2b030241937811aba12902f9d4184818a44509a00f06671d01b42c763c0b3048d720318ef885039c5b64b022c84a1d00a0dbaa48083656975043f31236020321a4080839d409208ae13c78029c6fa4980c52aba344215db26408506012f002f4776502280c62b44f140b438039ee9cf8038d3dd0701b428773c11582403804342dee1023d72863821a14e45010c4d21680490e5864099475a7b020186a70c055c0fdf01148ecd2a031c678218909b7360806e905d8224f8c85db02486f699822104340c3110021ee268cad1ba006a7862a8032bb64140c008e5200272db5cc01510437a001d3b344445d99045400fcefc78044a1461a0043bb43f4053890dd613fae7091034462a1881981669a427b5cf8c6000cee8a703bb07508808cb557b83001009d0187e188d201d35c72506171820dc0fbcfca7c184c6983c03e2074ef01223724b02409854840760a8c0503a4334fd00ad0ebba404eda93d003aa11ee000b87685781ef2045480fd51401c0262e0d820b163ad2a80e6836b7408d547cc00538d74bf03585e81f86021f602c30a48f9b808780580e12ed6666881d20c58440b0025d4214f6db00d0b9e0590d01b5ad72a830880aa48031a376dc03145caba80aa2ba9a02285d60a61276e889b01806ecb782138ea34c308c46214049ab960c0c2d14e5d85e688f76c0a41af86a079002de3088974c5f00e03940a404259541217a4908a60bf62dcac021900d0e0080dc3032051cc6999031f6184f0937b504940e1079c3c069a885f603cd4923a061401f2f825a1c91b810a4dfd6e01d93215d0146983a482bed918220322612c403cf4745209e623831c0fb0db25006e62e22c00987443501e286175809b5af12c13f2df89002636be5500fbb7f1a82ec073bcc0098a727703d438aaa808db9a13425c58940e1634a69b70bd340084802d1e2aec0974ded1c05d2c903a02e41d33d816d876a0c0811b71ca03e4d5d5c0a9b2cf448065263a34094d00cf806bcb243f12de6367101f380462c07244d58e020ad51ab04190306305a11e981c06251252a18044d90001e86ee4b818118a9400ce8b9c6201ca862a409786f28805fb19035402ed18d38044c066b512c402543000f3970600029bd28c1624bd4c502fe6143101179baa44086d6442c17be589520bfe10a980178a747ac0a199aa0e08043091104130005501250b7a942ca9642363520cf40c0280644a0017ab071800ff477a000592c70a800e268ed5818bae63143044028d017be26d7103e9198a801e5a061a428b5ae052072e934f403ab4089b807eb7a3fc05f9ba9a207a85055f0bb83b89d0174b032c00bb51cc0c01ae79aa50c0218a6080a63792f403c9be1b22622bac2500d86ec84851cb1c5f410240d0d6069a7edd219dc67ab401c526c0a804a9b1284059ac481001ab6d459852a3432682b412141807f00c0f902a664a0600d1adb8280f006eb0c1298dd07c01436ec11819ea994500f485a2bc1192386c003155a84985e484d5e0008dbd9140478be5a100746e27581d80d066c2fe83f0d21430c398d0308420f8804b35a51c005978c0a067c0fa1e01d065eb2814eb1428c0ef8ef038022ea124f03c02ca9b01a4a9a1bc08b1a1018060a919c70a1a473250083806ae40f24da00e376a7b02f02a25e496009434754c08d09e5080354d152000a33974c01c2977680209db29e007126218e0ad95a48d85b3a672640a30db49c00d8daca60be505667819029f40405a01455c05ba70e2002956200c0caf33f5180471ae98e17467ec21025f6029e01da9c51b00aa16fa661098166b40be01b22504432e47d8081518c88011ac9199002f658c4003b2c185400d5aa9fc070a5558c02e64b0d881063115242dd9131b6060a5da0d02fe4eab88079884aac0cc50db20058634e4a08ed6ba0401b8a273880c891bb0e0166d50e4036e3a8b28588a9c39404316f3d426da7d14500136b64c016125372c0e682bb02079e41063017051d10018f29a0140ac54b31a15729c1b1025e35525816aad10d82f540606401468c26001564492d006505fa942b356892025022fe5d03ae1789b047d88ca8405c071d2a1354ce0b503b62c84681ae2293c42d3c4bbb20366b59c2037d326a905e288c31c06519e8e206ea6b94e00004532f04d53381540149982822464c4498198e608bc00f62009180375a6000169c441c308a35470880e807fa1407197aaf601c61929c02b2444f0808da119700050c3510502ece11703054f8840083806a6421a9a394c0322cd85101f664212800b17da1c05e59c82c04bcaf574097b2774085c798c3c401841253402dac8d12018815743806c2608c80ef01690e1344cb41a03224de1381ce03f4d84ec07795807723140e0079608c500669fa97c0ee0431040744408f103b11c44c04c62fa5b0023960bc60762118c202dc308fc00dd2df6244d145b37e059054a10035443c03803bb2647400299d91a14c23824c01f127f3101202f623c0a18b8c5213b220a7401d92b731017709b8200ba90e326175839c000aeb4ca98011cadd47805217d2d8043446e59012564e69059e9e74fc0b4d51080053c8a5c7033c45c4781919ec5a0aa8d561f806265a9c300285c4d409860e978c08bd759b003d482e250b4b156d20137aab52823595c3ac073646c8a03723843281d38a60b408f90f3f806bc6253702ed250f70532adb13c0e843394400f03da8100e51974009b41c11a00dd0ac1fe07401104b02265ca61813e2c80880b8940860273a2105700be2113c80cca857700e7024104272a0ecc902f44de1708eba1086809f56281807342c80a024a55ea2914e9de7742d8ce00c803d6bccca01c65ea7985ab0005f00d509aab404a85062f03971741880f902797001415bb8a27002490f02795686d80df30417c08d5642180662828bd004242b1c01a11f227c240916c4a005e57e6a002b62a7204d2a9070409a95223c26da6108b13592c49104fe2756f00c1cfc298044639644034808cc181a19e825007713eb7e05129298d03174620701b81740a40ad148886026cc445d011055eda85710197ac0b713703e03c8949dc03373f41481a11005b02db4b783606b85a8ea02f6274de04a3ab86600a854c06806787a052032c174c9015a245534288d6903403a4b4912134d166a885a18575a409ad4623c06684f15902f946e4100cf9f386001b18709e07000bc1912994ee7a815c27022803298380a06a62fd2a01eb530b705a6093500092141a8e05aa95c12035b1f47c8496a477cc0b2c183c006ec1342b00905d68d0174a382104c584d32215449cc9802895142281a70114b002e97d948054e9a8b700a75e07900cb8cb928a9555380c03aab5c6000cd2e12400702fb1240db442074042c02a2d01225c47a095c21252801781ecba22dab8c91080906f2e004e2a962808315a96600d8b21520349254648c56a5d7640904ad3fe065c6a8021ab8332cf80a82e32680d58830c406765d88309701672305239ee7000d18ac05202f47be0401105be6a80c98fa8e408c5312b002c46ca1b035b0f22604a98319202a0934976028063e2902045189600b82d031c0d381d19a14b8569e700d73ed058063ab45682d58000f804dc075f908031a5268047ad34280a152a1d615866f167095a5b22505249027f40428ed42006525d8a1021b476c500219678e009893b95604ee9a89f00b45bc5b814725a2440218ea42e114040e44034c1982e81a90600ec0d204896c04f8679b502ef3b66c014a23144806195524a01b2b806003491b01a018a19d28402f07cc82056c6b57302be386ac006a1c58540d203092c05703d9b1005c4f4d100fc91a83c04112eb6a12fa9919609481c91b015620e42c0c00e308211449e19b02fc3506b814209975c0cf07280404be974d4017a24511814180376000fcd34342596798f2002d3cd01005facb3280b70f71060340a7d010194450dc810787382806895795e03e2999470ade3da00059392228c0c9c021f60596810320016542a6895718b5c802389ac5a266437c4601e453834818c0104680460a944002acadcb000125a00a019b0391902cb85692c03d609a0d020551430888b28756828511e2ac1552810d601d94e691015f81c65806750437c065c2c43f0a3548095812f24b2e00c14bc0cc1250a3d3e0ad53b820813424e0780b00bfa9204a2970280b0d1ae7d80e22991cc4b40ef81e065624030
private def patch92 := 0x1ab4547741520a3c321b2e5502e0a330bde90cdac52a58106a158b8003d3a424059c1c22382b49dd5d80492065e203792d5ba117658bcf02b7a273085125fda0e00a4affa50aa4936c80216c1a114115cdfe2001db0d2c500d479193828b2138a00e41da5380a8ca64cc04f967a4206c90c42a01389863720aca8e891013690b1e81c74614040db062f1414901bbc703bc8a25982233e25802e922f8c4031b082c8050f4391402b32341d409be324680b2018cbf032c8053b04dbc06b70058d2df600661191a400129a494801ecdc15815d89da900a66b044608de9a08a823021eb984a51e55c409708fa88057c2bc6f845500bf6001de503e40399328100c067eccb89a247a2d412fc1a586095ce04f908c18c13881a7c7704000b15af3211547c3c004266a13802b8169498561c2b8ca05ff1c18a04757860c006fc41a5015d4ba1280aec52cc80bba882298275ad66b433ad1e462072f069cb04dd6687a81ba4197d415948d2ba1a505ca04052f4fe880231bc81f01048f3e2a077a51353028d66b9b0cd445f9180612610b828f29c29d05173aafe010e4886e8246225ce808faea84c0d790183d0620267b380ee0296b00af0088620a358d4ff01d24383843500ee2ca1390cf347012e689a688aa43e9dc11b9bcb2808caed08d09417977a02998bb788021c837840a2a5da070ac6545ab821b0f1c2c348876bf60a708f88e0237809488a850ca8a0055804f7807eafd90b05482e0a3802cc668a40f4a0912203f32691104c55c4d002253b830014291cb4017cafc14709f990ebe824627b97830ddb63de00cc8ff9805592943b8025a12e802ff1635740a38539dd0127934b38626ad89a008b645a540a942ad5701d07e75580fbc9d17814f8f681e078202b3b002295c400249b5b2c00dcdb2d3817e2eddb500d25e5ae816d80fe082e5e072900a667f45e029c7c33f818c40d7d8425004f641aa62807f0524232d4804349a4d0042a3e36a1583161580cb45f4ad851444c7c401d64233e176502cc60b468823706650cc97811c9a82c611e328c3d120484b228a8503a7c046257e69006bf0cc6201ed91e2c029a08b598038e4b22a23e52380a04fb45cbf0048ca01e0136d452ea0646d52bc0bec770bf054ec6240c6d1e1b04009281ea92001b8f4ce006fc9a17c08f208c8606088334903357e0f9055b156dcc0619dcd9806e305907004993056013dba6abc3055d326809bc1762b052732c828437b8dbe029123b8a018fed381a0ce10f70e82690c28c81450bb2dc19baac82100ad9283200ce2eccfc0b3a2a85610204539e050a4564605da304a54219a43a42047ebc72602f288c4a08c8c5f6ac1041d980e0990835e6044414964028a1be3e803aa4417029b2a8c1702a50e1b90670a900dc0f4565d342a4832927053316611041cc8b15093654c8f632e92083a0b6a81c4c847c399b680754e7ef00a1a728fc047567e3c04a09b2e140e85e1b3416846e33105242ba0f826929039c123562b48199c9ad4f04c65506e811a090df813f8e527a24b113d3b05251cc5d0a8f026484273a1dbae08c6d2c300cea0a8ec0261a4d6304a461e290083ce24b108038a6de053d41d72809dd8d5e60a2a5d89f04aa3650b80abbc5a7013d10c92a3a2c5588e014a8e4658413894e380c5a108160996a10b1028a854c004d7c6c1fc13c8f4a100a166687301b28d808868507a52806ce1f36c191ebec3c048f3bd1304db1fbd9400ed93626009f1dc9004b350ca1008e3a5ad40f29af3e0037513968043e6a07401a6bb678c018a163fa18a26de75030a836458d39096d94001a3818003906bf6a04ab57042067222a0042f6da93be01691ace601d0866d9808846e1a06615c956c0a1213d1a050e0ec74027a1e106402610beca09288f9d401aa6df6602680a376c13e4dc8f81776ef87000bd8dc130d34c2d56c05f228a9e09ec5752900fe5699b848346b02811399c10a432d1354804e8186c48265a4436407092be88153b0c4a810646538101b73e40842e4513daa092c721fd050521e1c01c73b552c13d8ac1c62458abb170ced2de88827f88b3c012e05fbda04941af5f04874d4d08004347ba40bbe051ea0716f288d0bae74e878a1b1ac9d8210998dea097091d0d14b24dc5e81da935b9001c547e74118318031040e666c001364351243398a027246b6f492412048827381ddba911029b5fdb8809ec4c49f0050876c786750af4f821ca0cbda18e68b9ea01c9195b38d8c97cc6c0719eec6a14dc1ef5208096058381a3395784077a209ba058b05c38139262f1f00f1c344dc0a7a0c9d20902b00a801358a82081794060d0053a242060562f99b104f61a20d8076089dbc0789eb45c05aaf21d6047957e6d013642914c05e0596d01577044a004f01fc2304d341d68001d62a002084ac7d2a04db0fea801f8b6c0f813cc040b807363c6e601d984ead00f50b7d6c13a08f94208e863a1304cc21cb5020d2a77f00dc5cc2fc08980666301648826e82249c08e80e399b410086e79e420ad67ccb2019ebd03c02e71914200826cfc8210318887e803dc3457c0149fdbfa13d50bcbe0b407a409862481c96c0ab87266208185f27d041f57ee100c5c3b18813401da7e019d0e90c04d02d6638245a2658c100960bd009a81791901477e4f80020c4306806d6198142992550fb00e95ad7f8015a79c9012b89c2fa03ed0949d044b4d4d881943946c412a477b3403c8f1a1604d918c22817abe50100590f467618982663e014386826024426204810bd771bc091494c6703465c53305294082ec12e0d501c063c586f4092676121815432f9c40f60f34e2118f0c0690106275a502162be54c0adc0a6380718be20f040d6087601e5a4c940269d2162a09605a4e604130e33302189178e82edcbed3002490982608da806c406620181184bd1daa8212dd00173019706fa1021d06c8cc050941604097049c2d03aa684a20182b916380769d0c4006d46feb304692a2e60021c1f3405225080940708d158204bc0da0502511a01d402d9f537809742801704b12523e00c43db70404120527408ae121fc0ac3778a080f540708c0ef99f18826ea59ab3035a1256781d811fa5c12b88c03202729e6fc01e67ee8c09bb35b50010396c9e831feeb61a02ec4795e802512ece82ac1aa43c091c2896800d2824588107bf805810b55517611ecf8da51453418b400c43f053c4c75b532c0704d8c8109e27bab60d34bde2d008e1994d0071c486a101ae61151821486488c1020924782532f2cd301457f68c01c735501c07a5aa4aa394a070630c822b48f8198b8c0b808e1f20ce0898565c3045b19adf01f1ae348805d1f0ad4164ee1cdc02974696584584080a80bf1ce97238d2431890a9263d24810f37484c114901258011700c700be55dc4002298e26e00015eeb0c09085f017048423c7d0536b109700891ee8fe083ca7407087273108801aa6fba8055d0d5f6012ee91fa12d674c1100e93907bc00a1f724c274288a3a048824e3480f536788c60c5ff0540776c0cf001b97d43e012bb9669411ecc502a091432cab04900c40400d23de454061d95ce0073a4ae7803414d72d01f62925b8104950032084e9c4b400253b386022b9515d00745924ce1756b6d7c006a7ee4180c8be53180c05c501e14faeec79004e7ce9000573cf6000041fb03408e04411901b86652d08893209f00468ffdf802541df1f010e1019000643ef2e40021405b20620dd8da01647d04d823208958402394ad9e06ccd240c03e94b8d001c623e8b02850ffdc0043e8cad0041d4e84680f6b9a6d4048df21da032840711011a3458485ed2c9370044d6455c021cf0d8003006fe2101e2a4678431c4a90b200eacfa5e03e354099047dbea0400fa4ddbf407a245e3a03d8446ed05f7a6c59c11847e26015c2d7177017c5eb428173aa694c1095022980202f98610b274073e00ff06ac0402a1db3360106f9c0202557683e80dd927c082b0d0e53a016af900200067c821000d3dc37401017b514054ee547c04064f01f80643af66442e5d9b1e1320af29a024675a5a09c4b0338c00e08be1a126adbe04028a6f8aa8422bc75100165e328a469ccd89e013a4396e81b30d89f0304cf62be16f8adda811456891880053db06c31441ba6a07ee3edf000114676d0141b9714011304ca7605789aa7001d277e3280e33ad4b40dc18220a08b00ccfd11f8720b880593d02cc11581d1fa015c4ff000aef6cc16022617901c266c2ddf8085a6a91b0c41120a600aa0d6bf80f9cbd3b807de8995f0c174067e020317969c0655aa40203fa5e6de014f75ea109640f9ad80151dc2740788ab08d0c2e3ae2605f2983744113c5c9ac2262c5e4b0457034458933996afc61d446e0400a625f0202d56cc3a816cb6224006e8385e2085e4d13b0bba2030d80763c518431046ca10078c6c1e003ee282e4848e3c10f80ed14ea040122ec13011822f1710a209450f800b4f35b4060ccf0c6009470cd301732e973c0f294580e00b64cef0033661684018ab2e2982208775e607c434dd9024412d670014bbb1e810c8b682000e8a6695036c5de2f021416a37808f1b42b2060ec712e042a2ee538c320dbbc805a15b4ee17fc7492f00ba6c4ec821f89a23c6d358288e08025997102565c30f8057bb704027698d414077c9e4c100457682689492349b80599d294205724a69c03c44e44201ff9e634870c48e84e0602ca0c40c350b85102120f63f806cdb92e0103ee4952020328363009200aba00d597319427ce65d7a0ad468a160146b017380789be256068ebec2208ac6eecc002e3a140c23003e5d215945a68702f3363330144ada7e40cad5535202029a29602f22a73a8111b396900fd8f49380838394f501770696d8a0f1411b004f9c99e00236e68c303f62d6a4020e1481740bc1938c60688bb43702f51433e02069653584fa49daee026626adb02a9634b205db1cb6500e28a4c0004d85a69b03465ba5a808fb952b80a45a70cc13e40a6c51b502b11601303106b4103caa0c40622c1c3a03824fe8c807ab980b80cf80d49814b6be1d0023d66cb9060f80e0e82ab5773401264e44490b8a2d2f5880a39817010643093c18342c44303645546c00e6b78278269c90d8007787b54103d93d06201fb99a19c0f98e215e0562c84fe011e6050705533302dc0b65722d605960d67c11a06f82100eab702000875b00d007d6614dc040820e15016c2637f424d1b6a5c17e2640030b355589a81612c76a40131c11c81002e287e0ad12c13089d21b46282f883aac4156ac888b012c3df4f05b6a970c402f16c45e167e8d1be00c07006101d7a2921002f0c8d6606f28d55403af2aec8004888fb2030103801404ea9da17024d42f2c09fc0e22d4287da88c0430413eba0bcf3a40784b9946ab80f2815aee01b0dec1a196f6b88c80cb36134c02f1bd0b407f624c2203e12c458090934f0f82ee43632201e2da4fc18fc6e45509dc9f02340bb1751400206d6d3002872ad368994ab23480dd4c53781302d1d450384100eb01f909a2400ac18707c071428dcc0ba2362a6819a15c81c0e08a3b721290d80d4027030d3381023490a8085598a1c06ec954a5036d4c05405a728b0fc04498bb6a074e1819201a46ae1b014e2458140f887f8a201acd84cf01ce69a2e01ca8866a4241452d6006909d8df02a2558ce81b424b36446f16cbba0104d9c59025064c2104272e27e80df11619607b22d4d401fd67e0504dab4e10807d40252607be1149c0be105234002f3612340209b012a06e46059803300290600e81c09cc2d413804c002e6669603a737e6100211b5a400ac5243cc3666a306c1217568ec81c797358800a5af834166249df500dc678a0807a8ada980bc10fb9601c4c2da90a855f652015a2257bc0e383c31a02d66d27b13b92b43701c28d46280add532b600bc8f657024d4b4fe81da1383680b9d531f60108ccd3602086440005572dc0a80771909b617187703003c900c0d0144ac45082249a608c06789803e0173600c1017a8a38600ce8e831a03b834a7e028f472f205110d89b4078578ad800fecf4ec0b564267a042626a8cc2da9088840194d0c8b025e5f2220560aa7450002991a8e07741dc9c0b703f82d00e3b2603c2d0904a6223c4c785b000a0074b81da8e00200eb49081c047a9d9d2032531ada00d53212c04c553988401bacd8b3039d2ba3a04d92cc698a23ce0cda01f66267603b4122250575a951a0030d9d07807563b81e01135c6d109c38ed4d8046583ab406ec429520ae619b030188a5f2e80ddc90a8c0568ad86802395e63d006a3312240c012b21a06fa614d600593333705c51750a4055d752e2054045a1d11b061e4c80b42ad71846f16aade0532aec3a0b5a39a6880f2a667940079939600508b183003244625d00ac31e0e005710746a036ca45cc010401b3f814e1bd7c4019d82294019a71e58021d0352a884e32526c2cd10c928057e1de1003841da7900171519c422793fbf8013ec98320aa941eda05731c66a40da8af9f6056ea3cc2036b1ea97002f8549f008f96c8a2070c0b8e6037d08886095c28b2dc0cc0cb2b20138a0dee00b561a7a0031b04484017d889cc06ca5d8d308c4576d800c52ea49825213dbc80482a655c00d44ab058c5bb0c3b00b946a3c20412b80aa0b690be9a08743160540d70d28ca01824ae6802c8308e78562a6b3842309849c804eaab4a601e31652801a69864040a794c89202e8b7542029319908014aa5b56009356284815448ed7008e061c3680e926771403318397c15249356202233430a00ab0f997021186bcd400e2c3c3a026354a670544a873b4226912c3410620ee6d097a44b0285bc8132942b0041bdc03ba951c9030841e64854729311c2dc81a98e0236bf4ac01a85dc13002fac46100a4d4780406f60881800c95c89b81582722800bb867b800090b516401d5556ac045630706006c8a647a16da05cd10b3638e3684c21758f00a98ea35431d41da62033833c6c01ac16602805016b26803cab14f6007411131812b0158744d988709c05888a52a036f1680f809b25877c21897b9a000b8be8ba001e5f06200b79049280c20b3ad205d48b85a01c72ab17010bab52f007ed5a1e626c41ecae0ae425ed105302981482b05280d80360b549e033e3083885282814402d9c33058061e3897809cb55298051c0eb850293d4a950038eb00e2021356839819c0734d40d10b080a036c1e63c03571ec250435aec2dc0d7c2208815966817f003e5ac8d000594191803ac4bca005841bdc9088f5d849819c08b49408614821e012e8520212994c60784512ed14c09214b0781340b388501fc56c0b097f1cb3a00a3409bd4165607940115e532b70113a913980c60dd8b401d89a5bb02bd40c9084b92ce2dc0b5cf02400108496420a9b2a0de81a1921050010d263ac02ba0c240123f52013819099411468513b262002cb849308f7564a101a781a04c0660d341215289501f190a546ad00fd21c6b40518fa3ea05d2730ee0117484e401a10d40580804d23ce0178b608702d83469e88742cf3082ba8f503e014eb589d105459a72819d8c028801b5582802046b2ced00d45aa39816d9105e82a5d2102a403e9b9a200b441cf585a008f0700c58a69b2061466c5b02ee2f491844a2d32000ae50d04204826a5bc027f49c17003b2d116c09586ebc205fc365410adf2c2a0018b1412bc032d6098c1188b207c006759638059889f0540ca0750d805b66c4e60a0c4ec6780792c21b00b24f58f404549d806006858e3080082c4254081c713f00246a11510b221fe0b057917936809885fba225e068074
private def patch100 := 0x2bb3691f00928197b823f1d5bd404ae6a2a804971e62e0ad095872897fc8b5dc02924c45e098ee405204ae6eacc81802ecd600c65f9d40073515d55053b1751a887ace303420a946f5e0aa6a143414d94813881c745951c23d2553d627fe0035209b7377e289b283be34062e681e4075670b6002db7d15b00c4cc4534219e53bda08e8f5038042822d9a06c804b15815f0d6844087aee1d60b561e5c58013bf4be411d1df24e0047358db03193f5c18517cc00542082075be0379096b2044b7d66402212d6ad008325430e06f3194cc11339a8218204baa8b411a19ec7c0208c237d039d868c902920e28d80e7d3267615bccb73004d256d0a0036cc94902df13fe800af412d25020a97a4000dfc748a435a8b6a5e05a0353a4051832d120233bc437050718c5380af43ccd5007198c8b80272d4e2814403b49e032330cb2002f99e0d00e7cc012012fd6d4080ad86a43104763296f815a46873412e96b4181a140a65102dd91a36049c44c9cc2f9610116018ed8f4815741ae6b01b63a1a68124d2c5180a307020301c31a1e0020c9b1c5845647378a019505abc095e9841b825c30074c3548d4a8e02b12cd37135a898a78097c6490c1145854c21aec0fc6f005a78583809b4c10a415d82380000cb3140e053e45a808ca3cbe224683e568b60a14afd0403417913f008f4ad56408fe4ca5c01d31963e08bd9787508614be2f410ccdcdf809ecbc4c105642fa0504ab4936dc8842529aa0a12a196f04404ed5e0aa582365c1580b394a0024d374800159688b88c0cb419413a4254c8052810f9e0bac6b54d828aaa318815a43c10c1a22aac6b042038d7e806b4b534c10a1bb4081a708c88f04126373d92652f06082ae49bf1e196cd1ca303fb47b7b01604208c404525993c22cf2991c022f12fd40002cb61a40bc61f38c07950583c02d38c8ab86632e5638281e413060ab2530061a0f81b3f8069095ee00b8e2d2b203589a7810bd349f7e813fc861682e9412e9009f05221e02ed53b9f0298220094129c7252e26dd0e4960b61880138673ad03bc0ca60dba40ab22a83d01138473d007b4a43a814912080600b726d4802cb6d96f02a7154044056a4f9ca01f32515f10a09505705714058b404dd9ee6c168c013641af76577b0138c811908fd975530082af3c9000cb70d86818812adb031b16546a0661120b600fc8b90602a90821a405da4a21e0a9e028ac04417249801dc9fbc48152c209bc19509b618053b2908a027b02a868341c9e3c426f8c7ebe0bb261d54803149c3d42b355ce600a48828b2046270442810e2a4d602b7a212f605f0b931104327487b028f22407c30e5cf9be03f506a50012b90ead00690f2e9c026189e860a765e85d00838caf30085c6477c4dc21300608d6d90ff03ea7c204069c1403b00b4df2496001f191e301b691e20098027bcbc086d43eb406fcf31ee0a6d8e24002818d676c01ba4a1a219b4b0439043a7187a820d354798406cdff2409cc635ec0d322427102999561dc149c402b402aec872c09fb8e4928582932d7009e5bd5980a5c0e52c036683a26005ec864880be4d9ea400eeeb6d601e3229c686741ac7304402233fe130f1fccd052929650027f1ca59c0325e157007f6b427202f287e058171a45cd0344439afe084ae501c02218d848029709422802fe430fa016121c010ab4081b50121c6419c4a352fe7a09b29d8e500b49061f013740981c442e400a40772f648601363c3bc85e3993bd42aa5f842813b103e2c0ce1086f5807747e1b05230244da0667050ed010c8f8278a928091b808b539e840742f8c720a2f880c285b540015809f070ed411e84538a044f6ac0d8978901d382f0076602183adcd1c030584c49812ac560681410e581c29d686cd308448ea63008dc69470098177e0a12242fb8704c72e0f105a8090cb806c6338c02888c558f09aa81d0e0c95c6d2dc511da31ae025ae86b401067b13e8272a2425032ad51a0a0774192fe016f8d6040634aff50c08862a11804df1186502328a02082878743103424a303c199a9707d01f73d9ac02870f906c101ca9d740778ee41500de7e9250113c4d058540ca01160092a5f4000428c8730262a6417427f9eb4982788de59a04f925e800559be77740ac8e167205464534d04ce332c6007f46400c13fca504617b47eab310932f7b9049239da902786259ce2261099d7044d4c50c007dc602a8024dd553815d62cb3d0a3b88622825f8f4764248555e5e1546f61f804685b6a10a45acb0ec2aec1c69005ced7676033a7c69280694583c08ffd9c32405ab0509c04923b2f000c5b04bf00a9e1085810c82d77404fc1341801ad07dc4013e867064197093891023a5bf7a012d94ad300259f547a312a77b5c081a820fc003043366810b0f74be02c2c76ee04ab440ac024f06d8100338df6bc093ca28030a807e0de067905e3700b65635a40922555fe0c545a2ae0828c3c58027cc686b603a4beeef03a374a3a06322167cc09361504217a6d8d4504d2096b38009bed8900f60b9d6405c0fd111049150e4901e137c42471a1649b601190b58321dc85e82018b827c680ec0875a00874a89bc03a667aeb8183a93b202176238f801aedfe9a084364f6e810ec174c00c59e8a3205ee88af00305760d501c1b8c52047ee129bc08b06c21504464c8e68032b4daf80d39c633c23687873a04d12c81c856b3d35bc320d4109e00d50fc9100618746d82162de55405b61b0c225f6f9049005b86885018c845c3004cce56860548fb1370a3f6395581dab7704011302747801eb0d809012c67f5b01b4b328002f4da81ce01350dc5504136361d04cac2b0f022c21986c16b0e3548030a2bf7c82668561940048666a401870b816027852f6b8430aa3c0c1250cd2b40748006bb026204d96046933dab48d617bc6c005c6e33b03bf6ac3581bc38b048006e150b82768d64c10bc75171281d49b9a501250fa962024e24f4804b11d48681cfb5e3f809e8e860e08342be5409b177701816b8bbc2011d07739a03870448c09b380a90110a4050380b9d2458c028cf29f40ae35d73a80cb1d5c8c06be0793402e505c4313846aaa581043e45b40f4979b18036304018094a83204847c26ec141258e402e28d88ecce0a727d41f89eb2e96300409e93be08d03d1cc02f07608582152b33a411ed0d082167e04ad904af0884e01fb9839200fe1781ea0786cd04108d27d0ce85f10119c8077078e5207a2c84960c8e0d8ad023f0c86140580ca64a102a1ef3c03f65f40186001718e00ac917d98078ac6ce204a411c3a80adbc871810e12e270065ae18e2010a71918862b23337c0cdd99b9006b69b25e03116f8a4006b4022f80015f0b0c2334fe07209867bcb002022456f43144adb5607b2c0484034b5fcf704500c4cb80ba5d281801f90042a02f273e3180fc38d7b80ad5da07e09281640f015d7ea2e021a2690fc11d0d587c046e3930700aa7f8218240164030456ccf620085a9d41c0967738f7810801cc4011311680e0564e09810b0970e4601abb4a43021c1fc8300156f517509db7be2e81bdac278032145e002090028cba03b13dd17020d91f7a010c8193a61814a04f400ad4ed6c8009bca60c22319b4d20038c727f089e7de2a01d91df8bc0a39754a6015aed9b10a746a8f509ec1378c40439ef9f005e82d2c80c7817656000abe63481010f8b6602241431901977b257013a16ab8011ec3c8f8113cf3d5402aa44754821a1e94dc4551ea2200288f8c0e0b8c4d90002349671001098d532201fcf69040c09100ff82259275a00cddad05210da383173b823b927019db5615c4cbda5a1e028ee59d201ab774aa89b2aa07e409e9d584a005ef9c1a04692724a0852bb96381030233ec2764bc85109097ae7d81623843c031d8178980778b9417012f06988805bbe20400171b543407caaac30045533023062995240404a99fc8203ea4d2f312c46ea89821c9fa0cc1100e81762498c861f11856272e813c8ceb780561e98ce01bef6859037862a4f00d73c914c0d5159bbc0040f6c0d032012151822c0b341c10a9059321176f588c041b45a520116b3b80825f1b6bdc1262f38aa02be3d94f008c3249440d48b94e4078e1ea2d1c36268af006391dc100001e3a340812111da02a14b740021a9e4174312cc582a034af0c70014f6791801b931021024259fc660246c9a4a0152794380040b2494405b1e117807e09c0920c47272740114b5c6f80ec8b3438151acf1b902e26b86d020223138c0375c23882058f289f03715e87e01f826b0a80a042359e01bef2817087f734cb01fd8577682e816915206febb0de023254f3780f03af1e809bcd1d740318eec7603b43e2f10020ba060806a5bb36a070abc0181a643076081f58617b00989a834a05627869601cf6e0d8019f1e29400598eedae008c4a6f90c182f2b0004aaa6a6c02d9df1cc15e4d544a005378c4281c2aeb0c010a849ad217d620de5044c1da2b856e35436c0fcc5d3a805060aec803096843c01c62cd3bc10382ab48089c1e42f011577a360067846be847e09bdb227d290cf103dc4e42a010c39b07c02d92257a07ea9104403392893681e1a960483084e580e13b2de97803d24e45d81a13170700fc4d9b0022887d6cb006a1cd7a01dd2823fc0745d202214d6dc8fa0ad9652b00183b3a1540711d287a253e12eb70281658d800d7a46a9426c4d1d9e054ac8da2028b6e404004baca9dc3038e020228462414a03ad3acea8505b873f40d198507415d6cecd403bc04b03815bb503c82665bfade286e44c5b043c0b853860811e57450b87a9dc005c216f102a75daf2011fb754180225c330e04ea7669603fa076d2810b34a6a40c0c3951018147943c0200716628021b836202bfd8e226151cd491a00d875a4705c888389c10787f238064859260090b7562a05adaea0b810b04c1b4076497d1f04073ac0b8508a9397c262c265ba00c2ea86504132428f015e854a704e884141807ee32d8803f502cca92158782dc6ab98caf40028dd59103351ad2e84c8b8c3cc04e41ddc002b2e50df03a74ac998159b4a05c07b9a234e044ad595a0bf23f40c811937705c06ad2551e07f059d4700385254101373484e40facbd2ba002ce550b12914af25057d2b56fc025886db82832480bd09da70a3d8112198a9c0df09942827ae7ad2704141be7f055733c34828789dd6806045b25f099871837846db824fc25acb958a11ee89aa408617364b814e2b57ec2ce957acc1334e286902ef594cf84b9b8c25408edb4008326ce487b028468a6e82089222a0305c820dc0536d14340beb226b2817fb0d2582991773ac1752201e700d672a3381ea1f937c3044421cc06242666003f431871860703f3e441f1bea741106db17103051973101a90738cc2529c503407bc0bd8804101fe0c8137b4d0580f19108a8026ee2026017c68acb80de37524801a9c595205d2c347c017c6ca9d817a2ce5a4023154cb20520cccc104042502889b42a11600fe8b186a01726deb203e1044b4009219eac807e19034407be3295f01147080009a3ac002c28c9a993c043e1d2a903f828e4781152ea7602fe8a188c04ca9e62401974ad35808f198abc20d0f2d480168e102003ca3e01b85749a68f02651b806406a0aac2110936b2b305d61d450802b9a4b18046085e6102dc568c801cf2342e40139b525607e251c60017e4e32d81f48f941806b08c55a253ec6cb7031b414f6096e2b860c26f5304ae1386d8c4502c039f1e89f40dd3d80fe02392e0464c3d7702c46100d01d82002840758b253207f021c37037d2ccdf819d9c67942edccba6801ccdd02b011c634e1056430207429b5812aa01fa462b4138706ee901ec17f048054d4a47a2218db84103b334c908572acf4702b991fbc40640a394003804a00d8490950aa40db13192c2480cacd300466b290819f29624806c56fbc01272d5cef00a35331e01f38542542300ce53617c21c8c30274634040065a139e80cb8f4b8e157056a480b8e3e6850083046ac08c314f23005f400a3702165a6e000e92db73c0425b002006e29187b02dd5b433847b34749c07c543c2404ac8d62313dc17c15801d050abc0e3c5fb340174b61f80afe48cd284c399ba14055533c8405569a5ce018c6963b056b2b34bc0ed8ca0d626f6319af03d90d40280f71449fc0b301f48814aa9f1ea02cb5b434807f3166480f3057196063ca641c024131b2e089635103c4f247d91402646ca7f02c053eae883ba3396c0229a9848000ed3ca8019b5c8d98093b4a06c4ee02ea0c00fed28bb01df63a7b00d030f55402b9a682807724b42e0a6b2172a80b632c4140aa85bc82278c1682401586764d80b2b3433c02e9a01a8078a0d8190a1f0393905d788b4140f044c0c817585681300d1618c001ce14e3dc20b9a406c14a21aa60014c51b0585be8ea5c00dcc2531e06c42b1a3139f2d848010e2ce5ec071984a52177a0483708be2134701d807b36408845e4d0064c591c5016a6585e89d094f28408493b3cc16ac77d2c030e4f40201102f4404260994878042a8521c0b8722096019d083714279127c100172c05760a9c28d11853a2aa54c02fd82acc0244cb0930a6108126011baf608805119589c0192cc88002bd416e111a40226b801d43b514058ca68cc08166680e01d20dd00402c9978fe03fcc0c4803742ca88815b2a52ec04855d38e074614c88027b3f0f705c70b43d06a50d7bfa00f235e8019590e93c046332031c034d583a0264a809200315268dd817823051c25657da580358a49c6038a1a86b00b92c764c094939336052aad032037805097006331d2b0079d7d81006707f8c008136463281c707d314039cf248e248c3523d03701a89480fa9429200a813e260362a7f92f032f42e0d01a58fe5b80d7cab2362146b519309516260381ba93436c0c1d2506607182e49108dc31b2e09910006d00e24760e005fe8a50e033533ea10162a1a5fc09fd5a08202280e672036e2ec0901bb0994140c184839003d8b74f2037e1a664055d80280c05fd8305a03183c25e0329206c9015b2315c40e008789a03fcb50fa030b47027043d3180900bb91d1f206e401d0c01aa564c0801c19f94c01217da4406b24c51600aa61464004d31023c25997d98425c895c800283342f6019c1e70ac056905c3a03fc0ce4809695fe4181738ad75804cd79a10025615a67092f60a3000b02a467c05e8664b412dcbec69091660646018ca0a1a42384c5c9804a2ad85523160dad0005faef4680a4939a0e06a6558df0b223b2710036295708075c6a48a0406b5054136b1266f81671fa5a803fd5732c0032c200c029b50a1a01b38d332005e0b248200dec181a036a0406a84d98329340d28b619a02807be1d00735d28e0003b0312006796a9e80208b4547019a5b8678123aa33200cf09624823b8aa93f02ac4d24500ba26e6f4024d5b304021e8e9f509845a87d00c5ac64940d788c06e16d61b051036b0022f01b580c0206a50ddb6a015083210031d1b8b405b30221a86bc89232406427108501321cf2604ab28367c2048614ac004e7d219008a0d32c01800a96382d70630a60286b985900c80212a8512aa72702cc8b519e16107ac2e02d938ca9054784f7b40d1ca203810ae9fdb4018940cf901a68413980218db45402f8b6435021b5561d01551207140cd48b1ea066e1b11e10cf4e2db01950fd48009cd2d20806024e95b005a5ce4a001aacb488091c1dc101152b9c1300265c84a8070a427600b490e0d20036b908300095cc01003b2e503c0bb4b4aac045a1560e014e56c90017c1e40c407d9509920452a44a40a3a06d04002a289648072d5a12206960185a02593b0d2019d85736804116c0660148b742123480722680301b3868005d6e0c006823183b08d24eacc85999052800914a5bc40246ad11100255729201528e96d800c169954125e04a390b400f2140136236460043c9fc5005328e066028a4785780892cb18c06794d21215926f12500d13faf700d01937f402b0f53f010728ddcc00a60bb1d81389407000c40b710c164e0f0e2012a45ce0007a8a68cc03ed6308a04f88790902a83c08f814385670c411c61c66009eaa12401cb2c8fb81741c000804d95918c00604b228003a58652818c0463bc2bc0ba9c432883ba20
private def patch108 := 0x23f3e10e473e0c4d1a041afd2f1015a8755f02ce8d20e01169fd91e08f6f70be05932b649049dcd05902b5a41b82036d3688d04965f1318440ce13a010653fe1400b91669b046f7aa96057d039ebc115dfd0ee09dc012a903628f4800acd84a17029465e246019138c55047b0798701bcbc7a600061037921a4659e4704f669004853e2bedf82f293de5c1a36bf0ad029295e7c824abb4304530dc20fe073a97f48056217ee28279859a5010f5e337a193ee5d23114099895022e1febcc15e49a26a026d22627055f102e204d2cd00ac15a4ee2200810c6eba056c230bf88684c657413f18625e13372420400cb513d3027f2f855011b1ad43003c2dab4303fb3af990a9e0af840354d2794e02353503e00da97cb906b60bf5e816088913203926c7bc03808ae8982742f76540411bc68a273d0d96f289999e5f0148c8e5d806a90975e1a9a63da5054744ea000fdcbe0980c744b7260a7e9f0280cb66e65c821b3e544408cd91ea419dab9d85198581b6180de42ea5435fc3d8d80afa3686103dc824ae023db756b02d06163ea05a31a9af057b112530257b067ac03b62a4da19a4a162202af9286982792e258c0ece0437c0aee210ba03368c89102672c37c08d9a0e3d215e3076400cae3eb47028d11387c0681786da16928c3570cf4528de026eb2429c303d33dd6088cc3a66014273d8c0230ba849825b25c93807230719605583981c02a41f23e804e65d13219e87b61e049d6ee1d022d3bb0bc00c23346e290ee10e3056c0d03080b58f6ee8061d30720081cfacf002a69143786173cf3f00a2c6273a1a3e5b1e20b158d60a02b286b32014c8183a60174e27200445756a404eb284df807c55fed404760c3a81c1041b7a00dbcaa0b405ba559a0045ab7756053544a5a02a01fb2480a7e4305e0a9014d750a5d9243200a74ad2bc04319f684006a8bf9a04e5478f800a5c3d9700afe3d1260898ed415134a6bb61068b02b8041550b10fc2a389a0b7040f732ea062cba423811b904d4808f65eab704ba421248226045bb412ada38001864eb54305263daa480f3c379001085dd2420a9c2d0f3150e4fa12029e8b65880e54066901a5284c99054f12861829f896524270a4c0c218a237ed904cf0bb2e06a903d0cc01251571e00491f9ad01148bcfe847c44c89021964e1d63a9c0b01c003c9424102589499b011ad9735c1a844e897049366e8000594408e40de611870078efe41404297642c06979c714c52fcf3c540a188453f00d391a9e05df3f635413fc643d81712f31e104ae4830689a6a2ac980f05b3c70193cc192c0c9b5fea6019a949d3813e0f7b1409b8a15390c636d40302961920b04d15db46a081ce8d3001e18351e802f4894540bf4526c600cb2250e04e74e881029a8cd290139cfdb4009f49483c02d2279b18279a6513013753f21c1a621c0cc123c888d501bf26abd4117d324a2091045e7d04e6414c3806343a85432d00e49c07a655f0001528fc75029908014404fe4098802ce34f921cf42e4d385fb130bac0269ddd7600bd1a5850ca55e6428212a739e81049d001a00651f10f01c88cc9c81a21a5cbc11499e2a60a3661014082a8ec9800b04546ac13654381409a6a504c0d2420049018216ad2053d11694805aac22e612b9804f401c7b2f9c811ed940f80746c827009a17455d80b9c7911813a0393b41a401f4e8025f499a302918f4008149c03076253513031007f8c2c20261aa91d004822b33209fe60544035e1b39681c033f98c0748efed21776f3c37011f8ec3a8a2fb3b2280dd1b447e103f1dcb3051b17a47002f3f19a414389c1b20864c21d004f43f03c813bc2a5f41001cb0542708ed9a014b654c1901dd31194013209a3c8179cd89d904f9158b7003abb2aa00b683de9e039279362025a87896820e35d4d4216e17bde05ccf220d0bf9724268cb2242d5429c2162ae0826c75ce0ccc280e40115c44434247d176b408eabf4c405002ec2a010d42b64c2c04d96540211190cc001a4b9a886462da21013cc1a2c40a1c03437095e6078602698ff6c808603bed204c50fc0503611d58b8935c2e4982e81a642412ecf4a65029c2cda406379f788c441612bbc16767330b04935547e856c8add002ff5bd08c161ae8e0d03992e976827e866384071004eda250d0bc6004090175c001ac5644c2df8f7dc619bc53d5204a20810681babd206052fd258140678fb83d04ff0483500a1c552780d99dfa90130d0ad950406223558215050a544789ecc64196c82d49039e75c67016041719c09da150f639f03642504eb09293016140f3743374a026806ae8dada04dc0f0b381f32949540fc04b57a1896c3caf04a3188fa0628b0b0c404b495ed013171300701ce4359f822130b3d4037e279801531074001c8e5325904bd4394dc0dd8b45da1954355d500558947580d74225f813b47003004ed070b602cf80c3586621f407083b8a46c009ae6582a094586e8e80a8226cec116157ab20846b699c014976d2d81c00a7bac1115263dc212af8e2302b264b48005c44401c1114a5c90069ce6983014271f3e8005c3f2c8034e1f90009a429d092958874048130c0449c10192c45639a25380f09ba7f8da024a24d25c0ce9e387e0850b4d6d04455b66400a1b869ec11ecb43b8054c28f2800968722600a74311f410099803819863c91204851feed01c03576ac0f71254a018c689d9f025f8123a01e233e56842061898c0532fe45e0c035bec786439ef56c0b558a4e80620ad29704515427e050bb8f8ec0b21f203e10b2d2aa804a22fe9a8d4faaab0805988468a085a0624c01154958d821e08c8dc0f9060d1419068c8ab0c8f3a88f013d170c540944ec61c05f8f1461081377f0b80d14131f4124c3d2fe12943873f002a8366e01f11ff9140858c663c191e79c8c04542ecef023fa0636c0a056a5480656b2e600b577047881423e500c31c11e8d4096039014025d7c87600ebbc47340a844d61a06b8ae6470c860a4c5025017303c46c60219231d3058780c4532eee8e481bf1f82d08a8d92002f040ea047a4163601043b47440868e86120956028890c09456f4824a12d42c121cc4218090a7583b081c47386009940d000068c8b65218963bde7049b1d46a0036a0ac4c0321515c41016fd94600bb8104605b9a7791c04cd02e18051e82ad9049f0f61004a440207c32048f2500798c24c2047f036a90a32a0c0000c59bb280184ea1ccb00615c35e024b823248116d0d92418fc5ecd200436f51f85eb93e9480fe16991237fcb3825008f8021b02371da0ec0271ff0be151e69ee309647de6900633ca69c0a30ce5ca08c47bc9403365fafa0547b926080b61cd1cc056ae514d034c6b47c015938c5a807b1ee1a808a6111ad040245eda05c33392a000a90160a07d28d9d702a37488c81d33210cc2a8dd90de037c6cb00038267423043f2a7b2c27a1c73b60064f596e047322c84812c280aa801010a5f603bcf64ad088e6314301c10d0a1c45ddbac2c178ebc085046832c51820197a7dc02d1f713e04e8aca8402b203971060201384809916f4d2281092d5b1c7a1245c000d84ec78304c373f41158f9cc803d75a83602318f54b00415f216618e2410be01e27a40202191e251c0509f188a0556802b223ec0211201c122f8b411849321a0100a5ac414503ae0a80d517fbf01100fb97e1542abe69026463f1300e13c34500c95a029004da93aa603866285680bfbd60042c09b515a047eed07c017974acb022088460c10113c80a11e2e89b20a9834561815e2dc8c40835bb384075cb68ef08512ef820558b8e08809993a52208887444a04154944981b4b260e82fb936a3c2050f7038145f25e1501cc28e6c00f91272d605ccd850f04651940601d72da29c0e015bb3606404ce97041a40a8c012c2b79a80afd4cca8252cd5995023f7521301650c1b0010a0d328803b8ba2651300664b50a2915e03c0df1632fc078aa194d002a732d80192930a40076dd81d0082a8c05001665cb3a81e18168a84e5d0240e08965c42408267a22c02151a24a80681e005e035cef4430be54fe4e8203a1d4384e504049c17f83d9d2039a5868f80851aeba86b9c08d5e057240eb8043536830822017f17c0e8d5427805be312ad0a1e6430801cb230780008155d3614e8e2c5002ef2175001a9a598180a98f053004a4e485501a576825021d14c31c2ef15381400e6eece0002132974820720724030cc979fe07f46fd6b00536f0e301972e85fc0201df896084c690b20b7e5849501533643480ac03a56606e4b05480bbd3a4e4852e86cb24041996c420026afe800b475f87e813b37a0043015011361284ec46a010428b7385ed1387300b886c53007646edd90377530bb01703442d424fdd783602c8456e30a6d3fb48021c0f817810f44b086065e1fe72038c2bb0c820f1713640b89a1066276638e0100af72ea000cc1d9af80851bb23c135a576d002466f44680303af1480db56d0220076ebc3202c216d4e020001461c70ac6c18e37ac749710bbd4d65a0165b383d00e515603a0516d292403a514d0505e825211c2035d58ba008eeac52137d57e4984a7176b440e9d12308081267cd803b8488978475ba70fc0065d502e00a6ea06e041630428000888db98211d9e3ea06e29d97f037f5703a02148b42540c849a4ba182c580940b8751e8601fa9a94384c309c4ca01f4e7c1309346ccc780448d9b780dc88ec40112cdbd8901446faa10086b6f5e8106c359c01010d39c701525bd1d0155a39918090db21420434c6dc302c95010504823804c80800885720258e50480beb220b491d31eb63005b5c60d027529905d0327494f2057d2d95ac0e3018c0606beaf0080161682d701e49c450c6c483b4b4077459196023968c8c81702c26602f3439334163eb9c73004671a3084ffb6708c0ff0879bc06bc3d61702245aafb805f38522c0ff8521d207fa054f4026f43729011fb4f1c8225dc309808043b450025366e80088313daf00d706b420041466690040410a2b81552e060c0a2598000043ad505a035e5028081f28594f00635624440242626ac09ef68696003608eb144921a10a204b8ce85800b56f41689301f296406944d56202c8ce18501302ed5501560019c803196544e07007dd6b08112a55a09eb9533c4008dbb10a0198dcc8e02d70552e89d401769c08190f4bc03f0d406218df5ecfb05a184785c0a6c654e200725d2ad002e6d07d81a4a9b0e00e910a88e059085a12007d4e32f007cb6636842517dbdc043053e890a0a68a1a81073412140428e152817b80150400a50255c011832e3602ad41e4c437846989710f06ce3e81140e0a280f887f80a0526c10d4022a42526001c36b0240f4cad8c000e8146b50ba13f438013fb141dc00d4fad0c04acc9419034f4fa0e00233661e021998837e15aeafd2b0ab05f018001d3474fc032c7e550079654c5209b768e398110b1b4280b0167a2e1112cb17d00214f52204093494844f14ad8d601a8d649100a665ab4913aaf93ac4d3c1d3c8063aa588300616b40a80222988a424cd97a8e313ed603202e558430047bb463b007700cd161054cf52901e16368c00b434613400c97e37604f0bec9901f64531b852e25a7d40df10603e129ccdd02022d6303f090994f9a80918e547e06da7bd08031d50c22858aa6b4500f200b8da067495cbf009e01d4f01c791b5480cad38110070e6e8ec12a25908501af1b15a4036da312406e41899f00802cf4581b90b966025699f02e077c0e4b5006543f2d0de100f2082e34e38280620a108103be1303480cc2c3728202d6b3ac01e0ad9f10145590ea01c81b10982250e5ce045a25b20b0b0b298f385a7a2f1ac0d750913017524c087082e3293e01702046f40e04e50b801d87d65d08365f4cb05a5a242d80600844fc025883e4e1bb610003010222986824859b05811a0cacfc0143598e00dd702e2e80d39128380176af5dc02f94ce850571a8f2bc082583062068c7d50501c044d1101352db0700a605a45a062e9587101d442b11004b30f4e006c57529617461dc3702c64e89480c416f9742889770b81718044fe005c0954100d4b0c1e00a04ee3e0019062e65002c602a58430a4689002f144be607181c4eb039c0460f006a26982404a58d128070a52847014a46f0e01c112f2b429dcbbc26133cc2c1b12c544cc104158ff9dc02558f934015c8223c11b40213305719d767c077d65aa406303d9b71a6858e1b01c90bc02c2da8ca8f424401124c00446421491c80b518c0384194f016ce67c030278354ff00a730d24c2bc12e8540016c701800ac3d91f85a61cf1a00774374ac01889b1f9016d4c8f601119fa7ec0814f9c1015ea9402302155ae4d018387f7000d48b81f60106c18e703860c408098e9bf4ec0d78c486a0368bb0bd02cf4d818049d2fb3600bbc8bb80227ec10570b6f25a340577a2e3a023f573a6a0062bb53400e511f34012ea914782db49780a06fc0a81d0197492f301ac96f2280d48ad9c2064473cf513222a0b209b610822c08f922b4603c0b58b90b731ae0b80e22e509c0860f83de05b448dc3001c3e51604092dd52c0bf11480623f66c2120268548218017b0616c0ac9311a60404b403703760920981991cc144082c3d46e06e41f460027e5280585ba02c000228d800fe029c1da581b622481a01891925140c7c10b0815ae2ddcb025f4baae09a99571e441b8ab49e05b68ec921b6d0dc19008f2f12640bb51406c0234bc873035200e8480112fb1340ce8c394e16ac088f3125f50875850fab222c45f872c88266627546080703f2d8099ab05a00d08b904a010ca998a03372de60054124150400c46eca800464764e0b2a090aa81740646b00ad8d432a045c2921a035320c2b80a3a9e5d80bf4fa10200a4bc027013e3f501892629505c0185719b0069a41c7a032e0f09c843815190005fd3b32a04fc8596a01980491e05a78e71ac0c4403ad425de011970b1137c45048c2c844008ec96bf8057a37dba10c05c44901a50922b00d20740ec0244b589e12da300b204921398d00c10e70a425ee794360273088f685a504525009dc453d20446831a600d25be2201801cc000282d4b96e061a4cd280a3651622018400f5742bc0f181c14f09787d09cb444da810716d7cc03596c84e1098b28f30b4608c02800a2c24380cbc7b18a0074a5d6f095259422812227a20022bd6b89606026e02c0b082e27500d684e8980b090980a14867f58800dd3090e01699944dc039126368023eae0e601e0500890421ac733c49f1268962276b102c08b754a9c0083a8659c0380ddc0e0232885ce007f3f8f709859801a40b88cca10037461df701c148cc0800e86f8e802ecf4be81192b247800e55528e05968a72500bf8cc0b2149e8256001d20c50905119ef65c003068c640132911b31b261b03d018394f3002bbcd705005d024d5a0b2608459813024b25c0c64950463320a60e2
private def patch116 := 0x55f10884613ed3351e0baa7c7300286001a2466f041fb6248d0aaac026e98a3a8640bd62d014558e91c080b0d81a0054311ed00b84e01842fd1c550e14e92a1840582084bc813003ff24275637cb6148730508037f8e070067fb175441650609a40a785a21b05892ae7802c115c4a853a5ae86c00f10c2ca022e2b9e30101c36a8c04f573f24057a8239e03700a9c684caba2cd435dc0fb2200952d9ce0d7c3885885be248d7028c233c8c1b144c4c403808a4bd008ccd92d810491063e15ba95b8414507e643842c477970036244c6c2af43f55802e56899681c5aaacdc129589c401a2e44e5904f45030b82a5a3658c080e639140a2e8061c00b09171682bb16a4a403c5c4e8805112c49602448f9028273969a3004d010fae266b20c9105841927b81a44546b00df2262f20a16c303e0c266a73986890d997016109c0d629ee02a86033d8f66002aea2429030494dddc13eb22dec0d25464e586c30b40f0004e2ece815ecd3718057c0888c06921a68340e416b62e18f0ee0d00ab78d4ec0107405af4927570c7a06589d75b056e2f47d026b3344cc48ca49352070d091c901c67b178826fb3b2a822823c47008e072ade057031a3b0119b49cf812798bbf0158a43f9f0aba8eec80191b85b5815b0b895224e893f8604b1654d4825132375c153d0b1840720fbe1a0be16d73e002f4c800402e53373e008d2e13d01746b3a10427b5bd2435c06119809b8cb437048a1a76a826a2a77b800963d42e0a8c8848401ee9488f848d4a163403be324780aac0b5730089207e1024ab7e01875b4470ca10b92759e15311baeb01e73fe5b823fd786d80a16afc18038f878300d2148c520138103c5429dcbd01c0552230a0020d3bf6101550bb1e014845ab9f098395a6000a8b97c400e490f66403452ac8303118b6910a9a21140403c6552321aca15c0f01d3329d20a1fbc40a4098409740179a50f331d1c34edf82b00202b415703e1c600cf2d03a0b7e8666c8186868df01059af44c056f0364601998fed8023a01eb3c07da4e86e14f50ba270545370530176c575483490e330215345f78703f0756ed029023443415084d2d00868f0846020290ea58076caa25015548a09e08d8e302503d97de9806392c88e82de6171b004ace26e903a48326782ab8a62140d2218aac185ccae34026b8f09600f449337c3138eb586024ee8ef80cdd33915013fc4477c1395621e80aa825405023e0ebcc86a70183600af226312080a1130d08947337e0150c6547000dd84e9826110ed64042e64913822238f47805a5f654c17b4fc454008237fcd821c2e693c11002bdc2063912828054a1163a82969d616414f824a261110d432404393c1600216a4ca986eb60094e0719044c1023346db582021c9b9c02e55bec413851e55305223e238009a2aad88101002e020221181d904a51d33a00193acb7c0f09f905804663ff8a00b39285200fdc724e014e45b1c207a8a46c300a59284386931bf14852e17916a07c0d5e29053c0d04d85b72c8b800bf9dc4be09f8031e1053624c0901f1836c2c13615a08e0a246f13110447556c85a61c9cd010c51353e1a3e405480bd85d94180d14238bc946ce406a0a5c42ca802bd89a670631ac382454507a2e0092cc58880247854f380758bfe600814a570207ae656f60d310a44d81791ced202c9a1419002c320c2200b062197858faa0c142e08c5e3c05910e92c04b85609881e63d5148055a3c9c804ef1681d1c1074020052fa2fd4404de4001417e66b2da01c777950006b18de1c14a02310e24f31580304955f466016bbfa7840f8dd0a9c04c71641e0cbe31702026e0ed79c0ba61a0a4000b1f48e04eb22adb027e10c6042f55d922604bd0e97105230be0c025b1da7ac1024f0d680768f4c6e04f5264c00174096d44147c1b06409d48bc05050d2ec4d0024a00dc007e62aa3809a43c1e100228d6898050a1cda00c15be4d0067eb8ac00300842070183b8796007de2e84c29b691009012a467ae82879260542f51734b205c86673b050e1b065804bc6f160073e24a98325042b7b11126617e026a801710258631108040098f3905060c87084c645e0582dd183cf406f0f4506001826dbc867f83041c0adc6fe9418c4c08f601ec89c558e602254c822a9ec4c80a0421ca30ca1540260228b1f040011a0cbea086694e3803d122d6a82808161e825ba2523c48a653a65087a7d32201e81e4acc10bd2f45c009423375013174d45800fc5b0e0682444ebe051c81f28038a7802a027418301c2086291ce09f20dc30080647fa3820136217404290e696133f10cd90c4a23d3200fc41d5f821022916a0772b9a3b04e02687a04da1dfd202d0deb80209be51889026f759140209b234a800ea25872053802b3a0a1d85649814b41208032f0922fa0820cccd5031d7c20b00bbbd48a4249a1d9ce047508c44032322f85019a3bc5042f5093562207a853410ca2018e6020d2a277c0e31cc1b209843dd4c038f2ff6500803f47b40cc137d7423e6d1aa20cd12106400e4bdf7c0330070a900658ed5430a2a195a085d51eba801240d732c098647d1803b969eb101df34a5882ea5883da091470d9502304e77e8952bf03cc0e14fad58002f0d827024a7f69a81b5062b880151b9d1c178ecbd710a0c14b9f00b3900d282226161be178cd1d2300758547a05ba31682c4fa0fc4bc08b6a9875124c8102481923c10881310349be10290c002113574725021b8869042cf9545000752d7cf004862a6d0005742b0a007bc7967008620fe420a9815f8e01a1ba80500f859a0de05b86a2f208ae7acf600d7c093f86ad9a8c600646476e6035b71e4c0879273c180a6dd535e07aeb999d04ba06005842eb709d00cf55d4c6194e5848809ab8068485f21fe8f8046d0fe301654e9453014d81c6f05a7380434067a021e4090c3bd80027c70efb12570f209c29cce25fc093c5a8870074743158012c151b00c3166cc403aaecde000808263c81113f202c0a5046e1406bcde4871b891715381dbb3419403bdfba940049024d204303a8e6823f0a55c400be0688c03fe4071c0c0349ee0862a1b36200a29e613a02a88730508fe44384019a35c5d40b45d3a20178a76a48048b0e29701c1087a8c072df90f0024298ef00b132a764810b39a74c119cf39941414f84b104400eef081c81869f405f9dc37e119efecc404752f481818f099b300d29114f807c853e3e03c14d4f88165b218700fbd26b8c0372d92351c6522eb709ceab47540e8c6d4fa1774c24c909ea7b67301773715b008b5e79a406eea1a2101747e02b023c9363c47088e6b6c044e95eca012510d918101230b7410793c1b60294fc815048a15e36860aa970ec05b8e6e0806886a69700347ec4b024406725c249c4064208dc3e935047a21e7205fd1ff758094ddba30083c8757509b97b86d022218d5e8114ce12200654d8cf4047002099849403fc784955de98c05da002d200ba5f14c011aa6cad811fc6b894149ef04480c4642e060605a911a006c90b5cc08f4188d70444090d5019fb444bc09ddd98f038ec130ec00a91b58d823611c3cc01b4cae1807e0ab4b601b87a07a81a6292890098dbeb4c14fa4c2e502e054d2d016d2839c411b4ae8dc07ae891dc017875ccf00633ea1940c41ba01204eee693503975ceac063e038158273c196141218892ea0c3a43252063e00f0880485f28380644102b3080370304019bb581f00179f40ca118ccde5b03932893180043d749c2395e7a7e0310c7e5f124e712c301e92a94c02005105d608089254712026132c017c1aaa900201f18b20324f4897034668a4381a33451bc00f8a2616030242704046f0263c02308774080a84f5d6008328ecc201485ed3d00ec3c41e41104e219208cc320ab01fd6acfc814cb941f00249b641e0090f50ec03196b431851d39a4c80eed28b78039cdd5d412cf660dc80da1fcb640b218a3ce080242de20c4c32c4c819135026407d9654f4074c7221f036a5c0c082320192cc1098cc2c80376ada8f04640da4e823008e2d80e84a6c7c087c7240c01f97626a0005b598782bf467d5802b0c8a4a0271706980026b698181100c01e208a02250e021e7289c819b32a4040a619a38e08be1103700b27a022818ca31950228de1a1210b8b329003d7428d200efbb616c0ed0bac34088437d2f03fb46c89822403e498315c559521424566dc00cd768a101ae12a9a827e5d70301538d01a203e04b69081b3a7f7600b01b788203a04cee503bd55c2708929e7b641128900c801bae916401797762101a31789942561c830c18060fdc122e16b23681e600e82c2339e182806480568a03ff4682281aa21988803e9d8226039eea82b03cc4c29501492529c831303b0ca1594b0611083d7803f804cb9e5984ca121c54048a0ced20420256a51a2185d3340541c0334042ad31c0002e72abe8163b5e0b828858b40c0490b3e3b18a47762a01862a57c822c9345540416e44bc0a053af5b820f10e5100b9da292c025002eef014a1f174021408b4bc0fad1d052071e36e2a03080bf43819631523c029915574074e8d98f042d1228200dbb9a2d40801c7922186c04cc20b2c5ec9681beac629c0dc867c780824680c30c1132e6e021a01828c22ddd680017046c60209d97240608fab665940bc1882860294e84980ba004509818431f2bc10d0208a6061091e1f03a751655020d8da4742358f3d84185208cdc01e85b71984c535d6881080a78d40850040d100bf74c128064ba41f42edd378c8068c22253085e74c0e846037c5bc2e2cf9b9207908dceb039b11f05054f089a781050af0fe16e8aa0f600a07248400b838b37406894b4c80326de92103fb2ee850034253a5c0fa85930a51fe8ce9e0c210a03e80ed36b4902685bd9f800bce648b0a55271500dfe14b40c0635c21340410db88e00b062505020c0b416c29b0a0d2c07f660caa183a672ea00ecb6d378243da9b32064434e4f00f571850008bb823c00f90ac284070a1aa0522a36684c01cd1037842729ba9181708711c302010695b804f38e1d804256d466124adf0fd03203cd0a043b2669fc29b12348e27c27187d2bdd18ab581fd89f4282a490f48e23e689275025c614c40181af40f40f30ea1c0071271da200822df5d80d3b445bc2bf1781540492c696c0b433f6ec89a6ab01bc2f18fb836073a2e9cb01836e41c01e20266380d8065c14140867a8e0b6509d05015a3181ec0379a033005ea6123a0b9e464548087b644880545b8130030e7f28601995c8fd01ba8067c80bbd153ee0220d69360a841713f01c69366e8693d86ac407d84b81c139b46014849693babc06e9a3a420610b5864023b65481890eb4409c06d9ad0ae04e085a3b03710a2f3051f33608c0e85058c4159440651139a044d48119b3614c03715645a14fab2d930b574f00c04fe1da9ac2cb952018172686c040bc72be68844b8ceac02d68feaf617ac4ec220a821513680edb451900d88063c606fa8d84501bd09b4e0174a5a6bc2e9c492e836d086d28029e23b2a805936015c0f744f82403b8ce4c1025463a04812cb1b0406f0cba824179a48c930b422f2e985ec0b61d8067da489811c482672025758ccc80eda708802441aa8e40280d0ce903414c069018c2794580939722b687186c915036638eb000f528b7f40d85141980448c743501976724f012eaf43f02918f7c6601debedaa089869c1e81b421331c02109f5260148d20a102750612d01dc0f42ec04557eb3814cabbce7019f6329605b99b04dc021da217e174c4d8d5015f62ca101a723a0944de0f50dc159a6d5f802aa25716816b8648880c150cb0c048cbe89708266840881d30c83bc0eac2a1d2048cbe877006c4df13051e0289780c513882607225c4b4011e66a08816d29732426958f92e031a2f67c03a52242805d58472900cd46b38203aac542c003115b460932a666e80a2568090338496a0403971547d8428a498c026f85ace001cac41380b72322798147a88590449d9500832eabc95c0aea03f0004922288d00c690628215d69a4f80194622638099a3a8a4004c98cf8002ec94d612aa5640d80afb1630808017d8d21370c305c0b2b156dc85581727f40e40031da06628a00c008417d3f846fb074c40bc49a3b604f6b18091b6c124a90443b242380a7cd8bdc17104cc6c02063751601602803c40d68b2a6016fc5806d039119e4801c106742c24496633805ce9acaa0a370832401c40e630803c18b19606e60713601cb5e86e85a517b50008e5661e00112b15ae01b64b4f7816226e4340da0d187e1704484a20b7e25e5880aeafc4382c54ddad816fe46ca90a0c2ed1a807c2c66704de8a789c0502699f702762b70801a59d60882108fcc7607081ecbe0ac44a89480c62fc2f00dec221e616644e9750b3d3d62d81910e367c05818214e02425c258029852c5d00de92094027fcd844606f0350dc08455dea6012325869026f97a8e010a6c584e038203e5981bc8b13500795748cc07020d0af035b2748485832360d00d6cc393006b82293a03732543580d62f510c0e0841094115e36e691352020a600238d39a82d38d190a051e8619c037f04a3201a615c41c281953a98327851254023356c738447b0c16404bd7a1da364463544013f5fa3a003429b6ec0598dac660062c283502815284e052d0d58700cf4dd0f606946705b02da416a0848fafe128038181862118c27e630a8b4c49580f59638a82dcc59812008cc1467037502c3501b58a62d4076d6c8d801d2be4b608da494fa9166a483080ab4303e004286b20702c24b44709a20495100d4011a4a0100b7d3109d659074014f2780cc068d38b5c15bc88ce403671b61c0140a852380c50d8a2610ccb016f092d0172b85951c50fc02b9622c41014b4d4602dd4721a057522a0b409190038003acb480001e65747981b300925003b56a25e155e13de401e95942a01aa8093d00c1c862fc1620571522ae74246705b20990300d6c5c95805089f45d01342db1c85529dc62408cd5195401b8bc8440b630f8190511a5b5e400c4f0440137224a3b02c247e4f8068ae338800217794e056c7f54f12b3324d00958a530340059788ba15ba56d8b01a25a61b85089ba7b80bf8fa89213761f23701105ce26816893c6782ab451ba6130c1de3f030d380600040884944065148ace06b214c020b4f1864c81921802f80211709844086ab16b014c4cad7853a1e066043657200e06201916302c23ce9b8c7d1009000d3c5500601aea99650adb3d87a859c13c210092d32a2c05c86b934020e52277819b8e438806855a1d606883b874005359a83002f2dd29405ec19c700094b881c02ca2a8c304faa35660681d4b98c0090b3cf202da40e0481002a31640751342d413cc8ed9329f04dca481891623a40cb8709be328e43a2f016e5469400a61a583c0d10170a80388775dd03221868380b11a88200cf45d88003aca29140a304fc5280532d50ec2b38f01d4066a37c7200773890600160488fc22507047005ba6c50403101289681920b43a024b529b460028b445f03390e81981639f22e04c80761a404c61e5de0116504b404109bc8284ccc1b1122302ad0090b122306f8079ac407c0b5cea908003cb1c78
private def patch124 := 0x48796381d8c62340167c5b84400db3a80f085d3e5e885ad37dbc415e10d0ec15d8d37341017127f28a94a946bc16701e9521b2635906059c150408535315da45640be0a405432e8750d803ce1e0a9397391433b5a91b405cef9abf016299ea2026987bb0813641bd7424e12dd01013f98abe01da3ce98c0d2e420d2279307db2035b6b57d8251217ae43608c69660406157ce0101647bd0172a2ae3014f15a8da021aedf2a014d9a8708011cad7780b39db5d0103e583d31a928d9030658b873b408e4b3f74099cd80d000509ae0b8a4cb9446c2f3cc969e04df2815203748b09c81b8c662e4087e3a42e0568c574703588c8958dc042a73c0465cb6660051348a800419a63d001c49083c08a57ded00a6aa40d01371127bd85734765fc2226661aa18b0f602a057904883824b9b3b0827026109a07a68073401625bbc006332e09e8276a34462094ce186a041c7d0ac8288a776a013555ebe800953306b022d8ecf980724b55881234dd582097a5aa9f039c872910020c1dad81480c3404066514984056505aaa023225ead015c49c8780ae0318eb04c96905a02350bebc822b931f3e69c0ca06b00be6b3a4813f304d2405420457c0820fbd1b04440dd8581a24584940742579ce0a8e89c7004b037f4901993c2a30342942af21ab266ced053432ad904714bc3300e621923407c8cf6920b9156f8682861fd77405f1c6e320974b81d3156902e5f882acb442c2265e15f60631194e602022b7d482881b67b432d57e35e173f0497b04664cb4c80234ba0a82abdf8d000970b0ded035f55b8f06a11ca474123597b702ab23391e04a849d2b0071cb61846dade4c9608f8c75f110f88df06029da152700b7e3a16e01932d0990067928d10164c7833813494dbaa00c12d86903e97bebd02ae12c01c0b5a3a15419d02b652051d4b87b027a2d80a40d4949e4a016466fad0019914d9806995fec00a9a15c30201702ea50861577ba81264893c82f31ff23c07e0e420a00fd8b51280be49d444001d63ee00952cdcfa09fa8bef40a78a9058412654ec480ab0354460bde2bd9001b396bd4011b1a633611ed27d1505323868e80db48a55c0c1e2d15e09ee33e220981517ba8171c217d013ad18394089664ed00a842e3c300ebc4a850017a54036001129c8102b48e21c96521b39c40b85ab5be253a39b87054b2362102468c8a9033b42bc521a74674990aa681f1482930d964c115925516117925913037c6555808d7c3f87427b6402320019205820ad08b84c8216814ba80319ec57819e0a509e01da451bc05f407cc48529190946024b25c0a00ff8acfd043848c4c80e91d6bf624bc45385138f7a4e50171008dc013144f49c0924cdc34141972ea9851844b6f8052a1a45c08aacd9a7030a85ea584debf79e41439128c608b4d792003983b78a8e86a10378094870708011f24c4208c5899008254b0c0a03071d481c0a522913214a905f3381ae34da44083e3c06c102f149ec0a998b84588d547c3ac4316333580946bfce20108902870109c327c00ff9dd038034b0723605340f20d064cb130f413d12419609caa040e02f07d7038189435000021e3d27809f047dba0af681ad809984270c40d120c992039ee2ed0025e894ae811e46525402623b2780a5a0b46605071e8c18181c126000f659ac681043208bf09812c7c282869d41844ca5dfc2e0a32550dd011f7ad4a80d5c713501351470ce14e8fde20048d61a1a01b2be8598146cac86c149e8a750003e1e9c7816c31ab5812e15d93a09fe6d51c0323063a301f52fb9301444802500a481c42d02a8856b080731f6dc8139c90b68128c4cb8104e943462099e40831c4c3e0c1bc091487e0b08fd34fbc8158989d38004a3a900085ed90c50cee3e473809534abd83399039f23178ecaa902428a42a05e50f9bc847522e9aa054cee64c02545c38482262e96fc12018208803a505dfd0ada65d5c828c01707414544e06019e47940f050f1785c062fa947b80de5ed20203291454100f08d8080640aee2c02c4072e700078d92e004885ce2082791cc0e823659fdea2720ead8100a38d4248162c27260136d051ba176aa02a104c2496820662a620ac03be3198401c62537c00a56ad710a682321a40959ec44609c27ac4810547f11b8886c5e2002971e645c16d4ee172043365292023c93f8e802d61538e083c2eaa203435f74802680bf67c04e22b8f402384476f0c00684b68415329bcc0df8ed5c604790b5190351714f60406affc24206427eea1988051bc13f6684bc024fa8a17421622229c0828cc54a00778b02300d744825c29d1e8c08017eadf22006a6816f85aa214b8c3354ef82201bf021fc0be5696bc89c0107bd002fe2988408f23a62e004c818f98108293c4812ecfb232011d144410408529120517173d1c13c0020ba090aa9c0a0c126707d01483f75ec4bb9f525822ed09d72012d7812c007e99bd6030599c95002d076f4a036d734b6826a18e29c033616ae810b5128920b2757955003ca3acf40950846860600b72a801c28588d001c4403f4454e1f93409627e8fd0a3083e6f0203b314180c51ec9ea01e711011094a87a4280f9883d4002ae152c8270aad26f00536c15900db4340a80f89204c209aa50c7814425e63e011e41e03013785686e0062cc2d003437884505df35655485f21a8700612f781e14db0f41a01a1b717504766138b60214c72d10c423fd00802f42d45c12f0d48c4140104d0e0c425ba4905d4af78142f21af19a0776d692302d77ca5e02669190f811e522278086eb3d22004685291820f30d0bc12c8e60ca09262a9c10ca93648a026903617046ce1304228a6a015a01703679d86560065e4329473b0208a89897c1001155aa014f341994107970a6a06a4eac5504704e65d82638eb2080666118d0079ace93102907ee1d80a941c45c0d5c555c8093e7b0a604c71ce11063da600fc13089603401cb0a8ab03f76541085f608ba280b10fede411c4ff1ac02021a79c80cb225c7411acb23aa128d08c8404c01e40800eb40e39851f855b9006c29ea7d00a45537c84e7107cdc05fe0d80412f8b76d602cc63b2e80f63878f80e55b690c02d8c72b11499188b6881e3e176412a0c202606e4dbd1404ac1f271863b8af6f04c31c0b2a050cf9441035062eff818539754c05d20698401162ab4110438247c0453c0255000a13f5fc159af2090002a82e56025883014012240f2fc02c302cba041b5a20a01be36c07c2dc944c9a09006ed0202617c82d859c959b2041c92f60409365903500d275b08023b0a464c05b5fb24e03a0b9eaf0c1d0491706052da09410117089a07503da8f02cf7781c0078c0c138080d125e809162d941026a6911c021aa8a27003517cd6a07d4bc8bf03047347002218857b810e11dab401d87bb1404574527208abbe458c11d8ca22a048cba68c00227f68880343fe3e002f2030901652c79ea01bc7de67024780442430b944900175ccac63048a28e59811db937400a19d4abe06bc9366308ec7c2b70a458933d40821f1100064857abd025c79460023a9a92300b71c4a8408c87b427041b386e805da06a9d012442b0660914358a402b86c0e5085f3fa0f4122c1295c08c644168048029e110128294a9c20a0a8638101061f160bf654c8206420e10d02c05a831e09004580d1a1e7a201014f2f19340005dd36a0306f9872034e632ca0005bb17180e7cba4be03524670e00967e226061aa382e01031461460496686e603c727322044dabcae410fc98330071ac78ae04384584c01eead000805bd35da008e0300f3013b7c82280cfbda04c07a8c9de6155ee703a04770485681043149440e099183200dae55e4017a7ae5e04863d04c02e4d890ae05fa08ac002997326701ae131a1c098d6bcc4106cf7cc510037b870009d3dc0741070c8b3e08387617309ae722db01ec28056831603825c0386e41a802de1a5600111bb70c00fdcf634c08d80701100df7b41181ba8449dc02c1ed84607d4a5c6c046a118178198b4a04c11a0130ba286a2dd82045c07e77016a22ca0405c1dda3e27c8a547d046215a30061c1dc04c25ed6850a01d8bb67d03df12708022a1362b871781797c06eec04e61a02726b00095173bdc0c74b9d1408428501a0b574970e01d510c8dc0f4c4642c07d2a003a14104287b00a03b05044655e00440168e858a00fd7962c04e8bb70d00ec47f45c02e0bee5f02d36c46c021c99b2a0639c71dfc0358e9928008850558019e20e9141090f60ea062cc45730b7d53ccd00a2b5d7d04d29742e414b2e4c1d1418220c502138645e803c187ca437c49312600cc469640a010fc6e449f0c0d72118af183604113c8878017bbb408306101828005a1fafe03d53dcd300dab8062840d1e20800066ed90a041d008c18508a67a34109cd89280048f003603593a91a0940afb7ec08a98542004b49b27301142c77301a3b01398104ca4aac0674b816b015d75e3c02148864e80424ed5a238761b0dc03366167404973b31300058475e816ccbbc7903ca360de81f62253a40679b83300320e512b03e543e8c00f7b9a0b023f1da07200e6cee1018d07664701862d06d810050404c0056cf60c14301b077047fb2d8600a08e952a13e4e15130355552c6021118c1c42be958bce185e45cbc2af82714102079aa3c410dc730ee3144152ef139f5267d002201dbbc0a895e42601063c2ea0a316ea8001ec90072010d80093e06fea8534035b5d43c80583a33bc10a0a00c2084e428cd1bca4947381258bdaf804d1cc9fa00d8e9cbe03196320e01c91ec744105017a8c0262db19803e0040dd84023a91900c318e008053e59a9300a632b688d42b5e0440555634b2085c0e84c00116ace581af1588b400c1d28bc177a930ea12ba5f8ce00418afb8803295bcce07429dcda03a131aeb01e983c6f82c608e4be07988f82f041724856814d3453203028ba948008c226df13fe36a2305e921a30805a1b32ea037ce1822026a6b62600abb3d7304bbc724e600ee9ee82022d6b68505f51e807440a4805ae06aa3a23400c73795f000bb8748802dd9f3ac08103990d0a126ca7601e020d4780f9cf20ea04becd15202ad67408805cb1681c0e294019816daabc09038d21cfb01c82285b802702f5ae282a31069004a0996b85681ba960058d9fb60082a2685501985c30f018b2f60c0103c7c88803f2d8ce8004d28765018b2f21380ca09a47a055cc4930020a676b6097f1ac8f80e3918aa20482d28f704071186801e603e65c0409b627407ea0ad2a03d63ca1681f507252c4eb0d8af407e259ca802b058cd9009d37c2842fe008a1407ec54c6801ab26f58058a8c19204d141845400a0b42310ba04841a807235d54821e0e654a066a0da2f00c56f84000c5ae38080beceac3815d0a799a00eb6f04201a72096d00cb15e94a10f0432bd23b8250bd09fc8b0068064d39ca00144d8d2403f802445014aacc67809d19609205e00425101015591c050533548401646fd741242d9cbd03590c2ff05343222ec056db285c01ecdb03e01646c24285d31935280f887f952044cc1579038a30ec6010b32849006997f37c040441e9103eb0c23a05ed0f93700f28c78de07627881010cb3f742802d2e1800024cfa50e131ebfdbc03df1e24a01d808b5cc024c8d55806ec9281203de1d84301a507c7f40209af9a206ea9089019345051e845f3641502b51103e0173e7dc3c03121cb1005749c383489019292e068675db008c3385468178a6466c0cad3da2006f46f16901a059cf400cf3403c02e74abab20088c759f01c32374801d91b31740d58723be1042a0a3f02fc14315851719b98c0d4911a8a023cd34df0328428cc818b1ae79001f5a79d4277e11d1d0b5e43a8f01671c9834005020d52048ec20fc034f222ea00ea1c49a02485902e20432c908f19540514f045d3355140c78424142560991bc00fc6a01300650d7a7c0eb4c881c01c8d441a010e3314201aa08e73c0e08fd852003cb2df0026e5d282808a0fea5405c0a050e072871866037134ca8853eaf32040c94deb6800cad18b918a86922a81af1cd52c01259428801c8cf8c9034c218dd81ce15d3a824a407d2827285011e026122d2904f4ad266426d59603a021889a4e01d3646410408b422b04e3464aac077c1a46102b155e8d0834170a104ec48b8a405f2a584b035044e53810b2fa43405709750236d27e4aa0bb41a8418137ae627c0c2141812061c9b8ce00b467c1a81b41b348408d57e8e80220cdc130b4546622051b2fb1d0097d5ea9803dec4840034f150d6001eaf366001cc05d2006c01e59602825b22c097982b81407fd6d2b606c67d05709a01113d01d803001401a861d1606fa6d45601165c8cd89bc17f40c091500c1c342ebf0a503a50c46004c5a2c8ac42195e3b027205c01312004470a04642ae78c23c11f464070053908034e3a6900197241144296d5ea7015783521a02a80ef14859e9a05b400050ec8824c4b747802aa376f9858f2501344dc4e1014041ca959b00742034080f1af441c2409940ee1432bd09608965a0d985cf8302900900b346e0720418c3015663a42006eb084d80c21201f2017c7ba4c005062e8384c7b1214c0ba10c2dc170a438d0019434b2581092128102db8a1a180372c08a009105a0cb00c62c56282d010183815b238df402f449c75811c865918227829cf802d2b358408b6584d781672850cc0dd870a1e16407654209e95ea30012908c8e806b58201e00b4c800c0ab95165684deaff16426218196c00d8c4cde01e150ada006385a9dc499cd8404037a5664c08f161e6680e2a747340ac52b29616804496f10bb62c49010c2c64502a754f80805c82e9e2014b6066800f30ba9440d7cc794404fe809c811bf5b890003031720805698500c04d053a1600d36224a00183170482439870f006e84f81403800fc5800908c79a022018599c05907d18d01ac5f00381b412f364067ce6c5806ce3750c02c74e82f849e0139a00b6131104056ca046701ea5968b8153a8a1f401a1878f2066e48160036d27036087f17c940077d5aa9c06b66102a00ec1bb3281ac84d4d800a48b4c606fc1a81903711de4d00460c999c24b1810a006562a98102825304401b61270f8026d732760524a3c6d02235940284032cb5e40cb0cca3e05cc8b4ed207460e42019d857588059571200036ab985d035c2b00580d424e7582d9885922009cbe8db00e95fa4b00d82e125806e16025a06322058c006a0273184c32eb0644db8428ac0306ba8040a320f7130c7227772c2db4380c6263a738c803571e86d816119f68407a1452dc06ae410c9086331921098396459c0da83182602902525102a04b07301012b33640b9cf6a3c008648e5002904ee0581889d92b80c44d4a1c0094bd84602b02a8df81ad8e90900ca8c699016a2208db09d02c70f04d62d30280ac9290b204880ba1203521ec3e04aeae011449cd331f20532459d709995768681a987d2f80bbd0602c02c429e44001e554bc812ba6648c2d4c4b14c01b23fe480b5a04c1c09ac8370ec09294803205cc8286202545122680291d086c06456316a1270b701b02b347052018317a48428cd3e202152e8912608f75bc4000d52c22440d384e0bc03820e62e09c83ccf300b6aa64f40960b0bbc0150b60ce0b11038ad8084adc11805916885a169c03c270b2d1ba80059c05e3c40bccf20280586850bc01aa1bb1404d591e8800c7839a6003ac9996a0a594ee0a85470a774c20450e3d614f2255e0030a1fe9d859991d1e008a10db14067a3940402e822eb5003dada1304b4ced9f405728903200545788e0075aaf4c001e142b0c039a9418213110169f855b1bc54009ed1c9ec04a6929150a8d4785985662061040b94a22a604789f41109b155c480185995138054487c5016023dd3d006d59a5a018a15130404356581414a48c53901fb4e88981559cb5088521608a415c66c8e20a7e4666e013ea1c4582a3108220007c9d18b012a5803f859311201401a921b76065e0588d02fd3282c810125e4a00cc82e03600acb284c032f13a1f049e0bb8a002fd6384402a041a1f0042530a401060d57e40a7ce82740654074a80a2620cf484382c228401155f17c05f61153c022e4de3005908fb150040d2db20063e1f4cc

private def residues : List ℕ := [4, 12, 20, 28, 36, 44, 52, 60, 68, 76, 84, 92, 100, 108, 116, 124]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem complete : ∀ r ∈ residues, goal r := by
  simp only [residues, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨of_checked rows4 patch4 (by unfold checked; decide +kernel),
    of_checked rows12 patch12 (by unfold checked; decide +kernel),
    of_checked rows20 patch20 (by unfold checked; decide +kernel),
    of_checked rows28 patch28 (by unfold checked; decide +kernel),
    of_checked rows36 patch36 (by unfold checked; decide +kernel),
    of_checked rows44 patch44 (by unfold checked; decide +kernel),
    of_checked rows52 patch52 (by unfold checked; decide +kernel),
    of_checked rows60 patch60 (by unfold checked; decide +kernel),
    of_checked rows68 patch68 (by unfold checked; decide +kernel),
    of_checked rows76 patch76 (by unfold checked; decide +kernel),
    of_checked rows84 patch84 (by unfold checked; decide +kernel),
    of_checked rows92 patch92 (by unfold checked; decide +kernel),
    of_checked rows100 patch100 (by unfold checked; decide +kernel),
    of_checked rows108 patch108 (by unfold checked; decide +kernel),
    of_checked rows116 patch116 (by unfold checked; decide +kernel),
    of_checked rows124 patch124 (by unfold checked; decide +kernel)⟩

private theorem cover (n : ℕ) (lo : 180001000 < n) (hi : n ≤ 1000000000)
    (hr : n % 8 = 4) : represented n := by
  have hl : (List.range 16).map (fun j => 8*j+4) = residues := by decide
  have hm : n % 128 ∈ residues := by
    rw [← hl]
    exact List.mem_map.mpr ⟨n%128/8, List.mem_range.mpr (by omega), by omega⟩
  exact complete _ hm n lo hi hr rfl

end CubeStrips

theorem OMA.solution : OMA.R_oeis_a343411_R1_H2_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro n lo hi hr
  exact CubeStrips.cover n lo hi hr
