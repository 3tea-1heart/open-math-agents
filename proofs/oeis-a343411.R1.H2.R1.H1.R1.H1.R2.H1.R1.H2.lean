import OMAReductions.R_oeis_a343411_R1_H2_R1_H1_R1_H1_R2_H1_R1

/-!
For each multiple of eight modulo 128 the bit numbered b certifies the value
1000000000 + r - 128b. Combine the two floor terms first, shifting the longer
row by each member of the shorter one. For speed, skip row pairs in which
both rows have fewer than 10 entries. Then add even cubes and powers of two
with exponent at least seven. The final 971 tuples are packed in 37-bit
fields. A kernel check for each residue covers 3203126 consecutive quotients,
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
  let patches := tree extra 37 r 10 7812500 p
  let mask := 2^3203126 - 1
  (regular rows ||| patches) &&& mask = mask

private def goal (r : ℕ) : Prop := ∀ n : ℕ, 590000000 < n → n ≤ 1000000000 →
    n % 8 = 0 → n % 128 = r → represented n

private theorem of_checked {r : ℕ} (rows : List (Strip sumRep r)) (p : ℕ)
    (h : checked rows p) : goal r := by
  intro n lo hi hpos hr
  let b := 7812500 - n/128
  have he : n + 128*b = 1000000000 + r := by dsimp [b]; omega
  have hb : b < 3203126 := by unfold b; omega
  have hm : ((2^3203126-1 : ℕ).testBit b) = true := by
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
private def z0 := 0xb3f61eb7d57a7f49e87cf79bf31e57c979011fe33c4f86f07e03bef7aeefdd3b8f6eed7da3b2f62ec017fae759eadd4fa874de95d1fa2741e7dcef9c735e65cc017f2ce53c9b91f20e3bc6b8bf14e23c3b85f08e0bc0b800
private def rowZ125 := mkRow Z 125 0x1676b4566a7b3763ec1d7d0f99deb5d5faa753426647a774be91d1d03985e85d
private def y3 := 0x49672ca58cb096
private def rowY4 := mkRow Y 4 0x4c19031060c401782e05a0b18602b0540a41430804e0981282460808c11021040c001
private def z124 := 0x10b15612c
private def rowZ120 := mkRow Z 120 0x2b4d099531261c3e9712ca564ab84d2824d49492703a444829
private def y8 := 0x4b0760ac0d80b0
private def rowY12 := mkRow Y 12 0x9912d63ac357eaf21dab7566abd5642b54ea8d4fa9c836a5d49a8f51902d43a835
private def z116 := 0x948c90d2024
private def rowZ114 := mkRow Z 114 0x159682ca590d115f2b8564ac1962a6540a694c31451ca21412806
private def y14 := 0x4e47c8b90f20e4
private def rowZ109 := mkRow Z 109 0x164698cd89ad34638c11762d61ab3515e2a45189d83ac744b89111621602b051
private def y19 := 0x7ecbd8fb0f6
private def rowY20 := mkRow Y 20 0x9731e63c4397f2ee5bcb78672be55ca794f08e4fc9b92f25e09c8f91721e43c039
private def z108 := 0xa38e710e09c
private def rowZ106 := mkRow Z 106 0x166ec1d6baa74ee91d0b9e736e61cab9271ee31c4b87d0ce0dc037d6f4dddba3716dcdadb43656c4d7dae3596af959a9b5069ad29a3b44682cf99db3866acc997b2c652c9f13323640c758d317628c458730b610c15813
private def y22 := 0x4146288508a014
private def rowZ104 := mkRow Z 104 0x163696d2899b1b606bad750d3576a8d45a8a0e696d21a2b45404d
private def y24 := 0x41062084088010
private def rowY28 := mkRow Y 28 0x95b1b616c287daeb5b6b2d650bb556a6d45a8a0f69ad2da4b4940ed15a1b416828
private def z100 := 0xb290514a114
private def rowZ98 := mkRow Z 98 0x15daaccf99330e5fb3d96f2c655ca764b27e4cc9391ec3643c819
private def y30 := 0x444688910a2044
private def rowY32 := mkRow Y 32 0x9c734e61cc096728e49c838e718e29c4386708e09c037e6f8de9bc3780ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586b0159aa3526a0d39a634a690d19a2342680cf99e33a670ce01b334664cc19732c654ca193324644c818f31c634c618c016628c498830e618c2984306608c09803
private def z96 := 0x9c0d80f0060
private def rowZ93 := mkRow Z 93 0x5559eb2562444686af55bab15590b195aa553ea654a414626a3543a815
private def y35 := 0x4566ac958ab056
private def rowY36 := mkRow Y 36 0x9b12c638c317e2f61d8b71662bc56c2b14e28c4f89d83625c4988f11b02c438831
private def z92 := 0x918c30c600c
private def rowZ88 := mkRow Z 88 0x160690cc193118600ba1682c6170a81442704cc16120228420818
private def y40 := 0x4706e09c0b8070
private def rowZ85 := mkRow Z 85 0xb2f602bfd7eacf53e9bd1fa0f3be6bcbf94f23e3bc5f88f0be0bc007feff9f3bcf76ee7dc3b6f6aecfd93b0f5eeb7d63aaf52ea013fa7e4ce93d1ba1f40e7bceb9bf34e63cbb95f28e4bc8b9001fe3f8738cf16e27c4386f0ae0fc1380f
private def y43 := 0x40660c81883006
private def rowY44 := mkRow Y 44 0x4e594b22232c257cae95c436564ab9552a884ca894f29a5310594928e514a22032825
private def z84 := 0xa08e1102084
private def rowZ82 := mkRow Z 82 0x15f68ece697b175feb9d6cccf56ea7d43a798de95d1fa2743303d
private def y46 := 0x4a4748a90d20a4
private def rowZ77 := mkRow Z 77 0x15269c5369d322614bc9770ed9b4b095529251c2363d2624948c91702d834809
private def y51 := 0x4b676cad8db0b6
private def rowY52 := mkRow Y 52 0x4e99531a61c4297d2ea5b4b38652ba554a694708a4f49a92d24e0948e91521a41c029
private def z76 := 0xaf8ff13e0fc
private def rowZ72 := mkRow Z 72 0x1622a2ce590b096043c56cac1552a8848a794c292521031432805
private def y56 := 0x4d07a0b40e80d0
private def rowY60 := mkRow Y 60 0x4e89bb2762ec1d7d0f75ceb5d63aba16ea9d4ba874f41dd33a5748e8e81ba2742e81d
private def z68 := 0x11d17a174
private def rowZ66 := mkRow Z 66 0x2b8d1196315a28bf1722cc56b2d14e2844d89562a23c448831
private def y62 := 0x40460881082004
private def rowZ64 := mkRow Z 64 0xb275eeb1d4ba814ce8dd039d734e5dca39171ce2dc4385704dfdbe3796f01d9b9b706dada9b3b646c2d79adb586aad49a7b4c692d2023343680cf59d337668cc59732b650c959131f638c658c016626c4186b0a60ec1180b
private def y64 := 0x480700a00c0080
private def rowZ61 := mkRow Z 61 0x15b686cad95129a26bed71acb59432659a9b5069ad350698a68ed11a0b414026
private def y67 := 0x41662c8588b016
private def rowY68 := mkRow Y 68 0x4e194326230c217c2e85cc361642b8550a984c2884f09a1330584908e114226030821
private def z60 := 0x9d8db0f606c
private def rowZ56 := mkRow Z 56 0x16669ccf89b31e60cbb96f0d657ca994727e0ec9792322e43c059
private def y72 := 0x4306608c098030
private def rowY76 := mkRow Y 76 0x4d592b156244157aae55aab4862ab554aa55490854ea9952aa5208a8d512a15424015
private def z52 := 0xac8f91320e4
private def rowZ50 := mkRow Z 50 0x1656a35359ab1d60abc676ad557aa9548c8d4ea97522a3185a855
private def y78 := 0x4646c8990b2064
private def rowZ45 := mkRow Z 45 0x1662cb561a0328620c1882cf85c0b21582a614b261402684a091822c38440821
private def y83 := 0x4766ec9d8bb076
private def rowY84 := mkRow Y 84 0x9b32662cc197f0f65ccb59632be16ca994b2864fc1d93325648c8f81b22642c819
private def z44 := 0x11716e15c
private def rowZ42 := mkRow Z 42 0xb1f5deafd47a5f45e7fcfe9cf33e5bc9f90f1be2bc3f84f03dfbbdf78eebdcbb7f6fcd9da7b3763ec1d77ad757ea9d47a774be91d17a173fe7f8f39cf36e67cc396f2ae4fc9390f1ee37c638af12e1fc3f06709e0dc0f807
private def y86 := 0x494728a50ca094
private def rowZ40 := mkRow Z 40 0x2aecfd93b1a21ebdd6fac75742bd4ba7f4ce96827a3743e81d
private def y88 := 0x490720a40c8090
private def rowY92 := mkRow Y 92 0x4cd95123626c0d79aea1c6b4d61ab355428d49a834e69a831a534868cd1502342680d
private def z36 := 0x9a8d50ea054
private def rowZ34 := mkRow Z 34 0x162694cc996d1a604ba9692cd974a89452724db1692122a424836
private def y94 := 0x4c4788b10e20c4
private def rowY96 := mkRow Y 96 0x136e65cbb95726e45c7b8d716e25c408770ae0dc0b7f6fadedbcb776eadcdb8b6f6dadadb4b680ced95b1b616bed75adb596aed55a9b5169ed35a5b4969011da2b43682cfd9eb3b672cdd9ab33662cbd96b2b652ca013b25646c858fb1d636c658bb15626c4587b0d616c258400760ac0d80b
private def z32 := 0xb4108150120
private def rowZ29 := mkRow Z 29 0x161692d08a0d31632c0574ae21c33455caa1512a0840c714b290514a22043045
private def y99 := 0x4d67acb58eb0d6
private def rowY100 := mkRow Y 100 0x4d192316228c117a2e45ac351622b4548a584a2844e89912b0544888d112216028811
private def z28 := 0xa98f31260cc
private def rowZ24 := mkRow Z 24 0x1562a8cf19230c5ec3d16e2c4558a584a27c4c89311b034438811
private def y104 := 0x7e0bc0f80f0
private def rowZ21 := mkRow Z 21 0xb175ceadd43a5744e7dce39973025f4b393720e35c5387708e05bf37b6f0dd5b936f6d8da5b4067cccd8db035d6b4d5daa35169cd2da4345684cfd9e3396700df1b333660cb595327648c858f31b630c558930f618c2584007c0cc0d803
private def y107 := 0x48670ca18c3086
private def rowY108 := mkRow Y 108 0x4c590b1160440578ae15a2b0860ab1542a45410814e298528a420828c510a11404005
private def z20 := 0x111162144
private def rowZ18 := mkRow Z 18 0x2a6ced91b0b6133cd6dac3556aa649a7b4c692d24c3343680d
private def y110 := 0x42464889092024
private def rowZ13 := mkRow Z 13 0x579a332e63c4768b2fe5ccb395f0bd96ca794326e4bc1762b23e44c839
private def y115 := 0x43666c8d89b036
private def rowY116 := mkRow Y 116 0x4c997122624c09792ee1c4b49612b255c289492824e49b8312524848c917022424809
private def z12 := 0x978cf0de03c
private def rowZ8 := mkRow Z 8 0x15d68acc896b155fab95690cd56aa7542a720da9551ea25424035
private def y120 := 0x4506a0940a8050
private def rowY124 := mkRow Y 124 0x97b1f63443d7faef5beb6867abf55ea7d4d08f4fe9bd2fa5a09e8fd17a1f43403d
private def z4 := 0xa68ed11a0b4
private def rowZ2 := mkRow Z 2 0xb435068b4e1903085e0b966c2c0550a4142c784c092118225830801
private def y126 := 0x484708a10c2084
private def pairs0 := ([
    fromY 0 rowY0 z0,
    fromZ 0 rowZ125 y3,
    fromY 0 rowY4 z124,
    fromZ 0 rowZ120 y8,
    fromY 0 rowY12 z116,
    fromZ 0 rowZ114 y14,
    fromZ 0 rowZ109 y19,
    fromY 0 rowY20 z108,
    fromZ 0 rowZ106 y22,
    fromZ 0 rowZ104 y24,
    fromY 0 rowY28 z100,
    fromZ 0 rowZ98 y30,
    fromY 0 rowY32 z96,
    fromZ 0 rowZ93 y35,
    fromY 0 rowY36 z92,
    fromZ 0 rowZ88 y40,
    fromZ 0 rowZ85 y43,
    fromY 0 rowY44 z84,
    fromZ 0 rowZ82 y46,
    fromZ 0 rowZ77 y51,
    fromY 0 rowY52 z76,
    fromZ 0 rowZ72 y56,
    fromY 0 rowY60 z68,
    fromZ 0 rowZ66 y62,
    fromZ 0 rowZ64 y64,
    fromZ 0 rowZ61 y67,
    fromY 0 rowY68 z60,
    fromZ 0 rowZ56 y72,
    fromY 0 rowY76 z52,
    fromZ 0 rowZ50 y78,
    fromZ 0 rowZ45 y83,
    fromY 0 rowY84 z44,
    fromZ 0 rowZ42 y86,
    fromZ 0 rowZ40 y88,
    fromY 0 rowY92 z36,
    fromZ 0 rowZ34 y94,
    fromY 0 rowY96 z32,
    fromZ 0 rowZ29 y99,
    fromY 0 rowY100 z28,
    fromZ 0 rowZ24 y104,
    fromZ 0 rowZ21 y107,
    fromY 0 rowY108 z20,
    fromZ 0 rowZ18 y110,
    fromZ 0 rowZ13 y115,
    fromY 0 rowY116 z12,
    fromZ 0 rowZ8 y120,
    fromY 0 rowY124 z4,
    fromZ 0 rowZ2 y126] : List (Strip pairRep 0))
private def z8 := 0x15d68acc896b155fab95690cd56aa7542a720da9551ea25424035
private def y6 := 0x4b4768ad0da0b4
private def rowZ0 := mkRow Z 0 0xb3f61eb7d57a7f49e87cf79bf31e57c979011fe33c4f86f07e03bef7aeefdd3b8f6eed7da3b2f62ec017fae759eadd4fa874de95d1fa2741e7dcef9c735e65cc017f2ce53c9b91f20e3bc6b8bf14e23c3b85f08e0bc0b800
private def y11 := 0x44668c918a3046
private def y16 := 0x4606c0980b0060
private def y27 := 0x4a674ca98d30a6
private def z104 := 0x163696d2899b1b606bad750d3576a8d45a8a0e696d21a2b45404d
private def y38 := 0x4746e89d0ba074
private def y48 := 0x42064088090020
private def y54 := 0x4d47a8b50ea0d4
private def y59 := 0x4666cc998b3066
private def y70 := 0x4346688d09a034
private def y75 := 0x4c678cb18e30c6
private def y80 := 0x4e07c0b80f00e0
private def y91 := 0x42664c89893026
private def z40 := 0x2aecfd93b1a21ebdd6fac75742bd4ba7f4ce96827a3743e81d
private def y102 := 0x7e8bd0fa0f4
private def y112 := 0x4a0740a80d00a0
private def y118 := 0x4546a8950aa054
private def y123 := 0x4e67ccb98f30e6
private def pairs8 := ([
    fromY 8 rowY0 z8,
    fromY 8 rowY4 z4,
    fromZ 8 rowZ2 y6,
    fromZ 8 rowZ0 y8,
    fromZ 8 rowZ125 y11,
    fromY 8 rowY12 z124,
    fromZ 8 rowZ120 y16,
    fromY 8 rowY20 z116,
    fromZ 8 rowZ114 y22,
    fromZ 8 rowZ109 y27,
    fromY 8 rowY28 z108,
    fromZ 8 rowZ106 y30,
    fromY 8 rowY32 z104,
    fromY 8 rowY36 z100,
    fromZ 8 rowZ98 y38,
    fromZ 8 rowZ93 y43,
    fromY 8 rowY44 z92,
    fromZ 8 rowZ88 y48,
    fromZ 8 rowZ85 y51,
    fromY 8 rowY52 z84,
    fromZ 8 rowZ82 y54,
    fromZ 8 rowZ77 y59,
    fromY 8 rowY60 z76,
    fromZ 8 rowZ72 y64,
    fromY 8 rowY68 z68,
    fromZ 8 rowZ66 y70,
    fromZ 8 rowZ64 y72,
    fromZ 8 rowZ61 y75,
    fromY 8 rowY76 z60,
    fromZ 8 rowZ56 y80,
    fromY 8 rowY84 z52,
    fromZ 8 rowZ50 y86,
    fromZ 8 rowZ45 y91,
    fromY 8 rowY92 z44,
    fromZ 8 rowZ42 y94,
    fromY 8 rowY96 z40,
    fromY 8 rowY100 z36,
    fromZ 8 rowZ34 y102,
    fromZ 8 rowZ29 y107,
    fromY 8 rowY108 z28,
    fromZ 8 rowZ24 y112,
    fromZ 8 rowZ21 y115,
    fromY 8 rowY116 z20,
    fromZ 8 rowZ18 y118,
    fromZ 8 rowZ13 y123,
    fromY 8 rowY124 z12] : List (Strip pairRep 8))
private def z16 := 0xa20e4108090
private def z112 := 0xae0fc1380f0
private def z48 := 0x960cc0d8030
private def pairs16 := ([
    fromY 16 rowY0 z16,
    fromZ 16 rowZ13 y3,
    fromY 16 rowY4 z12,
    fromZ 16 rowZ8 y8,
    fromY 16 rowY12 z4,
    fromZ 16 rowZ2 y14,
    fromZ 16 rowZ0 y16,
    fromZ 16 rowZ125 y19,
    fromY 16 rowY20 z124,
    fromZ 16 rowZ120 y24,
    fromY 16 rowY28 z116,
    fromZ 16 rowZ114 y30,
    fromY 16 rowY32 z112,
    fromZ 16 rowZ109 y35,
    fromY 16 rowY36 z108,
    fromZ 16 rowZ106 y38,
    fromZ 16 rowZ104 y40,
    fromY 16 rowY44 z100,
    fromZ 16 rowZ98 y46,
    fromZ 16 rowZ93 y51,
    fromY 16 rowY52 z92,
    fromZ 16 rowZ88 y56,
    fromZ 16 rowZ85 y59,
    fromY 16 rowY60 z84,
    fromZ 16 rowZ82 y62,
    fromZ 16 rowZ77 y67,
    fromY 16 rowY68 z76,
    fromZ 16 rowZ72 y72,
    fromY 16 rowY76 z68,
    fromZ 16 rowZ66 y78,
    fromZ 16 rowZ64 y80,
    fromZ 16 rowZ61 y83,
    fromY 16 rowY84 z60,
    fromZ 16 rowZ56 y88,
    fromY 16 rowY92 z52,
    fromZ 16 rowZ50 y94,
    fromY 16 rowY96 z48,
    fromZ 16 rowZ45 y99,
    fromY 16 rowY100 z44,
    fromZ 16 rowZ42 y102,
    fromZ 16 rowZ40 y104,
    fromY 16 rowY108 z36,
    fromZ 16 rowZ34 y110,
    fromZ 16 rowZ29 y115,
    fromY 16 rowY116 z28,
    fromZ 16 rowZ24 y120,
    fromZ 16 rowZ21 y123,
    fromY 16 rowY124 z20,
    fromZ 16 rowZ18 y126] : List (Strip pairRep 16))
private def z24 := 0x1562a8cf19230c5ec3d16e2c4558a584a27c4c89311b034438811
private def z120 := 0x2b4d099531261c3e9712ca564ab84d2824d49492703a444829
private def z56 := 0x16669ccf89b31e60cbb96f0d657ca994727e0ec9792322e43c059
private def pairs24 := ([
    fromY 24 rowY0 z24,
    fromZ 24 rowZ21 y3,
    fromY 24 rowY4 z20,
    fromZ 24 rowZ18 y6,
    fromZ 24 rowZ13 y11,
    fromY 24 rowY12 z12,
    fromZ 24 rowZ8 y16,
    fromY 24 rowY20 z4,
    fromZ 24 rowZ2 y22,
    fromZ 24 rowZ0 y24,
    fromZ 24 rowZ125 y27,
    fromY 24 rowY28 z124,
    fromY 24 rowY32 z120,
    fromY 24 rowY36 z116,
    fromZ 24 rowZ114 y38,
    fromZ 24 rowZ109 y43,
    fromY 24 rowY44 z108,
    fromZ 24 rowZ106 y46,
    fromZ 24 rowZ104 y48,
    fromY 24 rowY52 z100,
    fromZ 24 rowZ98 y54,
    fromZ 24 rowZ93 y59,
    fromY 24 rowY60 z92,
    fromZ 24 rowZ88 y64,
    fromZ 24 rowZ85 y67,
    fromY 24 rowY68 z84,
    fromZ 24 rowZ82 y70,
    fromZ 24 rowZ77 y75,
    fromY 24 rowY76 z76,
    fromZ 24 rowZ72 y80,
    fromY 24 rowY84 z68,
    fromZ 24 rowZ66 y86,
    fromZ 24 rowZ64 y88,
    fromZ 24 rowZ61 y91,
    fromY 24 rowY92 z60,
    fromY 24 rowY96 z56,
    fromY 24 rowY100 z52,
    fromZ 24 rowZ50 y102,
    fromZ 24 rowZ45 y107,
    fromY 24 rowY108 z44,
    fromZ 24 rowZ42 y110,
    fromZ 24 rowZ40 y112,
    fromY 24 rowY116 z36,
    fromZ 24 rowZ34 y118,
    fromZ 24 rowZ29 y123,
    fromY 24 rowY124 z28] : List (Strip pairRep 24))
private def z64 := 0xb275eeb1d4ba814ce8dd039d734e5dca39171ce2dc4385704dfdbe3796f01d9b9b706dada9b3b646c2d79adb586aad49a7b4c692d2023343680cf59d337668cc59732b650c959131f638c658c016626c4186b0a60ec1180b
private def pairs32 := ([
    fromY 32 rowY0 z32,
    fromZ 32 rowZ29 y3,
    fromY 32 rowY4 z28,
    fromZ 32 rowZ24 y8,
    fromZ 32 rowZ21 y11,
    fromY 32 rowY12 z20,
    fromZ 32 rowZ18 y14,
    fromZ 32 rowZ13 y19,
    fromY 32 rowY20 z12,
    fromZ 32 rowZ8 y24,
    fromY 32 rowY28 z4,
    fromZ 32 rowZ2 y30,
    fromY 32 rowY32 z0,
    fromZ 32 rowZ125 y35,
    fromY 32 rowY36 z124,
    fromZ 32 rowZ120 y40,
    fromY 32 rowY44 z116,
    fromZ 32 rowZ114 y46,
    fromZ 32 rowZ109 y51,
    fromY 32 rowY52 z108,
    fromZ 32 rowZ106 y54,
    fromZ 32 rowZ104 y56,
    fromY 32 rowY60 z100,
    fromZ 32 rowZ98 y62,
    fromZ 32 rowZ93 y67,
    fromY 32 rowY68 z92,
    fromZ 32 rowZ88 y72,
    fromZ 32 rowZ85 y75,
    fromY 32 rowY76 z84,
    fromZ 32 rowZ82 y78,
    fromZ 32 rowZ77 y83,
    fromY 32 rowY84 z76,
    fromZ 32 rowZ72 y88,
    fromY 32 rowY92 z68,
    fromZ 32 rowZ66 y94,
    fromY 32 rowY96 z64,
    fromZ 32 rowZ61 y99,
    fromY 32 rowY100 z60,
    fromZ 32 rowZ56 y104,
    fromY 32 rowY108 z52,
    fromZ 32 rowZ50 y110,
    fromZ 32 rowZ45 y115,
    fromY 32 rowY116 z44,
    fromZ 32 rowZ42 y118,
    fromZ 32 rowZ40 y120,
    fromY 32 rowY124 z36,
    fromZ 32 rowZ34 y126] : List (Strip pairRep 32))
private def z72 := 0x1622a2ce590b096043c56cac1552a8848a794c292521031432805
private def pairs40 := ([
    fromY 40 rowY0 z40,
    fromY 40 rowY4 z36,
    fromZ 40 rowZ34 y6,
    fromZ 40 rowZ29 y11,
    fromY 40 rowY12 z28,
    fromZ 40 rowZ24 y16,
    fromZ 40 rowZ21 y19,
    fromY 40 rowY20 z20,
    fromZ 40 rowZ18 y22,
    fromZ 40 rowZ13 y27,
    fromY 40 rowY28 z12,
    fromY 40 rowY32 z8,
    fromY 40 rowY36 z4,
    fromZ 40 rowZ2 y38,
    fromZ 40 rowZ0 y40,
    fromZ 40 rowZ125 y43,
    fromY 40 rowY44 z124,
    fromZ 40 rowZ120 y48,
    fromY 40 rowY52 z116,
    fromZ 40 rowZ114 y54,
    fromZ 40 rowZ109 y59,
    fromY 40 rowY60 z108,
    fromZ 40 rowZ106 y62,
    fromZ 40 rowZ104 y64,
    fromY 40 rowY68 z100,
    fromZ 40 rowZ98 y70,
    fromZ 40 rowZ93 y75,
    fromY 40 rowY76 z92,
    fromZ 40 rowZ88 y80,
    fromZ 40 rowZ85 y83,
    fromY 40 rowY84 z84,
    fromZ 40 rowZ82 y86,
    fromZ 40 rowZ77 y91,
    fromY 40 rowY92 z76,
    fromY 40 rowY96 z72,
    fromY 40 rowY100 z68,
    fromZ 40 rowZ66 y102,
    fromZ 40 rowZ64 y104,
    fromZ 40 rowZ61 y107,
    fromY 40 rowY108 z60,
    fromZ 40 rowZ56 y112,
    fromY 40 rowY116 z52,
    fromZ 40 rowZ50 y118,
    fromZ 40 rowZ45 y123,
    fromY 40 rowY124 z44,
    fromZ 40 rowZ42 y126] : List (Strip pairRep 40))
private def z80 := 0x114168150
private def pairs48 := ([
    fromY 48 rowY0 z48,
    fromZ 48 rowZ45 y3,
    fromY 48 rowY4 z44,
    fromZ 48 rowZ42 y6,
    fromZ 48 rowZ40 y8,
    fromY 48 rowY12 z36,
    fromZ 48 rowZ34 y14,
    fromZ 48 rowZ29 y19,
    fromY 48 rowY20 z28,
    fromZ 48 rowZ24 y24,
    fromZ 48 rowZ21 y27,
    fromY 48 rowY28 z20,
    fromZ 48 rowZ18 y30,
    fromY 48 rowY32 z16,
    fromZ 48 rowZ13 y35,
    fromY 48 rowY36 z12,
    fromZ 48 rowZ8 y40,
    fromY 48 rowY44 z4,
    fromZ 48 rowZ2 y46,
    fromZ 48 rowZ0 y48,
    fromZ 48 rowZ125 y51,
    fromY 48 rowY52 z124,
    fromZ 48 rowZ120 y56,
    fromY 48 rowY60 z116,
    fromZ 48 rowZ114 y62,
    fromZ 48 rowZ109 y67,
    fromY 48 rowY68 z108,
    fromZ 48 rowZ106 y70,
    fromZ 48 rowZ104 y72,
    fromY 48 rowY76 z100,
    fromZ 48 rowZ98 y78,
    fromZ 48 rowZ93 y83,
    fromY 48 rowY84 z92,
    fromZ 48 rowZ88 y88,
    fromZ 48 rowZ85 y91,
    fromY 48 rowY92 z84,
    fromZ 48 rowZ82 y94,
    fromY 48 rowY96 z80,
    fromZ 48 rowZ77 y99,
    fromY 48 rowY100 z76,
    fromZ 48 rowZ72 y104,
    fromY 48 rowY108 z68,
    fromZ 48 rowZ66 y110,
    fromZ 48 rowZ64 y112,
    fromZ 48 rowZ61 y115,
    fromY 48 rowY116 z60,
    fromZ 48 rowZ56 y120,
    fromY 48 rowY124 z52,
    fromZ 48 rowZ50 y126] : List (Strip pairRep 48))
private def z88 := 0x160690cc193118600ba1682c6170a81442704cc16120228420818
private def pairs56 := ([
    fromY 56 rowY0 z56,
    fromY 56 rowY4 z52,
    fromZ 56 rowZ50 y6,
    fromZ 56 rowZ45 y11,
    fromY 56 rowY12 z44,
    fromZ 56 rowZ42 y14,
    fromZ 56 rowZ40 y16,
    fromY 56 rowY20 z36,
    fromZ 56 rowZ34 y22,
    fromZ 56 rowZ29 y27,
    fromY 56 rowY28 z28,
    fromY 56 rowY32 z24,
    fromZ 56 rowZ21 y35,
    fromY 56 rowY36 z20,
    fromZ 56 rowZ18 y38,
    fromZ 56 rowZ13 y43,
    fromY 56 rowY44 z12,
    fromZ 56 rowZ8 y48,
    fromY 56 rowY52 z4,
    fromZ 56 rowZ2 y54,
    fromZ 56 rowZ0 y56,
    fromZ 56 rowZ125 y59,
    fromY 56 rowY60 z124,
    fromZ 56 rowZ120 y64,
    fromY 56 rowY68 z116,
    fromZ 56 rowZ114 y70,
    fromZ 56 rowZ109 y75,
    fromY 56 rowY76 z108,
    fromZ 56 rowZ106 y78,
    fromZ 56 rowZ104 y80,
    fromY 56 rowY84 z100,
    fromZ 56 rowZ98 y86,
    fromZ 56 rowZ93 y91,
    fromY 56 rowY92 z92,
    fromY 56 rowY96 z88,
    fromZ 56 rowZ85 y99,
    fromY 56 rowY100 z84,
    fromZ 56 rowZ82 y102,
    fromZ 56 rowZ77 y107,
    fromY 56 rowY108 z76,
    fromZ 56 rowZ72 y112,
    fromY 56 rowY116 z68,
    fromZ 56 rowZ66 y118,
    fromZ 56 rowZ64 y120,
    fromZ 56 rowZ61 y123,
    fromY 56 rowY124 z60] : List (Strip pairRep 56))
private def pairs64 := ([
    fromY 64 rowY0 z64,
    fromZ 64 rowZ61 y3,
    fromY 64 rowY4 z60,
    fromZ 64 rowZ56 y8,
    fromY 64 rowY12 z52,
    fromZ 64 rowZ50 y14,
    fromZ 64 rowZ45 y19,
    fromY 64 rowY20 z44,
    fromZ 64 rowZ42 y22,
    fromZ 64 rowZ40 y24,
    fromY 64 rowY28 z36,
    fromZ 64 rowZ34 y30,
    fromY 64 rowY32 z32,
    fromZ 64 rowZ29 y35,
    fromY 64 rowY36 z28,
    fromZ 64 rowZ24 y40,
    fromZ 64 rowZ21 y43,
    fromY 64 rowY44 z20,
    fromZ 64 rowZ18 y46,
    fromZ 64 rowZ13 y51,
    fromY 64 rowY52 z12,
    fromZ 64 rowZ8 y56,
    fromY 64 rowY60 z4,
    fromZ 64 rowZ2 y62,
    fromZ 64 rowZ0 y64,
    fromZ 64 rowZ125 y67,
    fromY 64 rowY68 z124,
    fromZ 64 rowZ120 y72,
    fromY 64 rowY76 z116,
    fromZ 64 rowZ114 y78,
    fromZ 64 rowZ109 y83,
    fromY 64 rowY84 z108,
    fromZ 64 rowZ106 y86,
    fromZ 64 rowZ104 y88,
    fromY 64 rowY92 z100,
    fromZ 64 rowZ98 y94,
    fromY 64 rowY96 z96,
    fromZ 64 rowZ93 y99,
    fromY 64 rowY100 z92,
    fromZ 64 rowZ88 y104,
    fromZ 64 rowZ85 y107,
    fromY 64 rowY108 z84,
    fromZ 64 rowZ82 y110,
    fromZ 64 rowZ77 y115,
    fromY 64 rowY116 z76,
    fromZ 64 rowZ72 y120,
    fromY 64 rowY124 z68,
    fromZ 64 rowZ66 y126] : List (Strip pairRep 64))
private def pairs72 := ([
    fromY 72 rowY0 z72,
    fromY 72 rowY4 z68,
    fromZ 72 rowZ66 y6,
    fromZ 72 rowZ64 y8,
    fromZ 72 rowZ61 y11,
    fromY 72 rowY12 z60,
    fromZ 72 rowZ56 y16,
    fromY 72 rowY20 z52,
    fromZ 72 rowZ50 y22,
    fromZ 72 rowZ45 y27,
    fromY 72 rowY28 z44,
    fromZ 72 rowZ42 y30,
    fromY 72 rowY32 z40,
    fromY 72 rowY36 z36,
    fromZ 72 rowZ34 y38,
    fromZ 72 rowZ29 y43,
    fromY 72 rowY44 z28,
    fromZ 72 rowZ24 y48,
    fromZ 72 rowZ21 y51,
    fromY 72 rowY52 z20,
    fromZ 72 rowZ18 y54,
    fromZ 72 rowZ13 y59,
    fromY 72 rowY60 z12,
    fromZ 72 rowZ8 y64,
    fromY 72 rowY68 z4,
    fromZ 72 rowZ2 y70,
    fromZ 72 rowZ0 y72,
    fromZ 72 rowZ125 y75,
    fromY 72 rowY76 z124,
    fromZ 72 rowZ120 y80,
    fromY 72 rowY84 z116,
    fromZ 72 rowZ114 y86,
    fromZ 72 rowZ109 y91,
    fromY 72 rowY92 z108,
    fromZ 72 rowZ106 y94,
    fromY 72 rowY96 z104,
    fromY 72 rowY100 z100,
    fromZ 72 rowZ98 y102,
    fromZ 72 rowZ93 y107,
    fromY 72 rowY108 z92,
    fromZ 72 rowZ88 y112,
    fromZ 72 rowZ85 y115,
    fromY 72 rowY116 z84,
    fromZ 72 rowZ82 y118,
    fromZ 72 rowZ77 y123,
    fromY 72 rowY124 z76] : List (Strip pairRep 72))
private def pairs80 := ([
    fromY 80 rowY0 z80,
    fromZ 80 rowZ77 y3,
    fromY 80 rowY4 z76,
    fromZ 80 rowZ72 y8,
    fromY 80 rowY12 z68,
    fromZ 80 rowZ66 y14,
    fromZ 80 rowZ64 y16,
    fromZ 80 rowZ61 y19,
    fromY 80 rowY20 z60,
    fromZ 80 rowZ56 y24,
    fromY 80 rowY28 z52,
    fromZ 80 rowZ50 y30,
    fromY 80 rowY32 z48,
    fromZ 80 rowZ45 y35,
    fromY 80 rowY36 z44,
    fromZ 80 rowZ42 y38,
    fromZ 80 rowZ40 y40,
    fromY 80 rowY44 z36,
    fromZ 80 rowZ34 y46,
    fromZ 80 rowZ29 y51,
    fromY 80 rowY52 z28,
    fromZ 80 rowZ24 y56,
    fromZ 80 rowZ21 y59,
    fromY 80 rowY60 z20,
    fromZ 80 rowZ18 y62,
    fromZ 80 rowZ13 y67,
    fromY 80 rowY68 z12,
    fromZ 80 rowZ8 y72,
    fromY 80 rowY76 z4,
    fromZ 80 rowZ2 y78,
    fromZ 80 rowZ0 y80,
    fromZ 80 rowZ125 y83,
    fromY 80 rowY84 z124,
    fromZ 80 rowZ120 y88,
    fromY 80 rowY92 z116,
    fromZ 80 rowZ114 y94,
    fromY 80 rowY96 z112,
    fromZ 80 rowZ109 y99,
    fromY 80 rowY100 z108,
    fromZ 80 rowZ106 y102,
    fromZ 80 rowZ104 y104,
    fromY 80 rowY108 z100,
    fromZ 80 rowZ98 y110,
    fromZ 80 rowZ93 y115,
    fromY 80 rowY116 z92,
    fromZ 80 rowZ88 y120,
    fromZ 80 rowZ85 y123,
    fromY 80 rowY124 z84,
    fromZ 80 rowZ82 y126] : List (Strip pairRep 80))
private def pairs88 := ([
    fromY 88 rowY0 z88,
    fromZ 88 rowZ85 y3,
    fromY 88 rowY4 z84,
    fromZ 88 rowZ82 y6,
    fromZ 88 rowZ77 y11,
    fromY 88 rowY12 z76,
    fromZ 88 rowZ72 y16,
    fromY 88 rowY20 z68,
    fromZ 88 rowZ66 y22,
    fromZ 88 rowZ64 y24,
    fromZ 88 rowZ61 y27,
    fromY 88 rowY28 z60,
    fromY 88 rowY32 z56,
    fromY 88 rowY36 z52,
    fromZ 88 rowZ50 y38,
    fromZ 88 rowZ45 y43,
    fromY 88 rowY44 z44,
    fromZ 88 rowZ42 y46,
    fromZ 88 rowZ40 y48,
    fromY 88 rowY52 z36,
    fromZ 88 rowZ34 y54,
    fromZ 88 rowZ29 y59,
    fromY 88 rowY60 z28,
    fromZ 88 rowZ24 y64,
    fromZ 88 rowZ21 y67,
    fromY 88 rowY68 z20,
    fromZ 88 rowZ18 y70,
    fromZ 88 rowZ13 y75,
    fromY 88 rowY76 z12,
    fromZ 88 rowZ8 y80,
    fromY 88 rowY84 z4,
    fromZ 88 rowZ2 y86,
    fromZ 88 rowZ0 y88,
    fromZ 88 rowZ125 y91,
    fromY 88 rowY92 z124,
    fromY 88 rowY96 z120,
    fromY 88 rowY100 z116,
    fromZ 88 rowZ114 y102,
    fromZ 88 rowZ109 y107,
    fromY 88 rowY108 z108,
    fromZ 88 rowZ106 y110,
    fromZ 88 rowZ104 y112,
    fromY 88 rowY116 z100,
    fromZ 88 rowZ98 y118,
    fromZ 88 rowZ93 y123,
    fromY 88 rowY124 z92] : List (Strip pairRep 88))
private def pairs96 := ([
    fromY 96 rowY0 z96,
    fromZ 96 rowZ93 y3,
    fromY 96 rowY4 z92,
    fromZ 96 rowZ88 y8,
    fromZ 96 rowZ85 y11,
    fromY 96 rowY12 z84,
    fromZ 96 rowZ82 y14,
    fromZ 96 rowZ77 y19,
    fromY 96 rowY20 z76,
    fromZ 96 rowZ72 y24,
    fromY 96 rowY28 z68,
    fromZ 96 rowZ66 y30,
    fromY 96 rowY32 z64,
    fromZ 96 rowZ61 y35,
    fromY 96 rowY36 z60,
    fromZ 96 rowZ56 y40,
    fromY 96 rowY44 z52,
    fromZ 96 rowZ50 y46,
    fromZ 96 rowZ45 y51,
    fromY 96 rowY52 z44,
    fromZ 96 rowZ42 y54,
    fromZ 96 rowZ40 y56,
    fromY 96 rowY60 z36,
    fromZ 96 rowZ34 y62,
    fromZ 96 rowZ29 y67,
    fromY 96 rowY68 z28,
    fromZ 96 rowZ24 y72,
    fromZ 96 rowZ21 y75,
    fromY 96 rowY76 z20,
    fromZ 96 rowZ18 y78,
    fromZ 96 rowZ13 y83,
    fromY 96 rowY84 z12,
    fromZ 96 rowZ8 y88,
    fromY 96 rowY92 z4,
    fromZ 96 rowZ2 y94,
    fromY 96 rowY96 z0,
    fromZ 96 rowZ125 y99,
    fromY 96 rowY100 z124,
    fromZ 96 rowZ120 y104,
    fromY 96 rowY108 z116,
    fromZ 96 rowZ114 y110,
    fromZ 96 rowZ109 y115,
    fromY 96 rowY116 z108,
    fromZ 96 rowZ106 y118,
    fromZ 96 rowZ104 y120,
    fromY 96 rowY124 z100,
    fromZ 96 rowZ98 y126] : List (Strip pairRep 96))
private def pairs104 := ([
    fromY 104 rowY0 z104,
    fromY 104 rowY4 z100,
    fromZ 104 rowZ98 y6,
    fromZ 104 rowZ93 y11,
    fromY 104 rowY12 z92,
    fromZ 104 rowZ88 y16,
    fromZ 104 rowZ85 y19,
    fromY 104 rowY20 z84,
    fromZ 104 rowZ82 y22,
    fromZ 104 rowZ77 y27,
    fromY 104 rowY28 z76,
    fromY 104 rowY32 z72,
    fromY 104 rowY36 z68,
    fromZ 104 rowZ66 y38,
    fromZ 104 rowZ64 y40,
    fromZ 104 rowZ61 y43,
    fromY 104 rowY44 z60,
    fromZ 104 rowZ56 y48,
    fromY 104 rowY52 z52,
    fromZ 104 rowZ50 y54,
    fromZ 104 rowZ45 y59,
    fromY 104 rowY60 z44,
    fromZ 104 rowZ42 y62,
    fromZ 104 rowZ40 y64,
    fromY 104 rowY68 z36,
    fromZ 104 rowZ34 y70,
    fromZ 104 rowZ29 y75,
    fromY 104 rowY76 z28,
    fromZ 104 rowZ24 y80,
    fromZ 104 rowZ21 y83,
    fromY 104 rowY84 z20,
    fromZ 104 rowZ18 y86,
    fromZ 104 rowZ13 y91,
    fromY 104 rowY92 z12,
    fromY 104 rowY96 z8,
    fromY 104 rowY100 z4,
    fromZ 104 rowZ2 y102,
    fromZ 104 rowZ0 y104,
    fromZ 104 rowZ125 y107,
    fromY 104 rowY108 z124,
    fromZ 104 rowZ120 y112,
    fromY 104 rowY116 z116,
    fromZ 104 rowZ114 y118,
    fromZ 104 rowZ109 y123,
    fromY 104 rowY124 z108,
    fromZ 104 rowZ106 y126] : List (Strip pairRep 104))
private def pairs112 := ([
    fromY 112 rowY0 z112,
    fromZ 112 rowZ109 y3,
    fromY 112 rowY4 z108,
    fromZ 112 rowZ106 y6,
    fromZ 112 rowZ104 y8,
    fromY 112 rowY12 z100,
    fromZ 112 rowZ98 y14,
    fromZ 112 rowZ93 y19,
    fromY 112 rowY20 z92,
    fromZ 112 rowZ88 y24,
    fromZ 112 rowZ85 y27,
    fromY 112 rowY28 z84,
    fromZ 112 rowZ82 y30,
    fromY 112 rowY32 z80,
    fromZ 112 rowZ77 y35,
    fromY 112 rowY36 z76,
    fromZ 112 rowZ72 y40,
    fromY 112 rowY44 z68,
    fromZ 112 rowZ66 y46,
    fromZ 112 rowZ64 y48,
    fromZ 112 rowZ61 y51,
    fromY 112 rowY52 z60,
    fromZ 112 rowZ56 y56,
    fromY 112 rowY60 z52,
    fromZ 112 rowZ50 y62,
    fromZ 112 rowZ45 y67,
    fromY 112 rowY68 z44,
    fromZ 112 rowZ42 y70,
    fromZ 112 rowZ40 y72,
    fromY 112 rowY76 z36,
    fromZ 112 rowZ34 y78,
    fromZ 112 rowZ29 y83,
    fromY 112 rowY84 z28,
    fromZ 112 rowZ24 y88,
    fromZ 112 rowZ21 y91,
    fromY 112 rowY92 z20,
    fromZ 112 rowZ18 y94,
    fromY 112 rowY96 z16,
    fromZ 112 rowZ13 y99,
    fromY 112 rowY100 z12,
    fromZ 112 rowZ8 y104,
    fromY 112 rowY108 z4,
    fromZ 112 rowZ2 y110,
    fromZ 112 rowZ0 y112,
    fromZ 112 rowZ125 y115,
    fromY 112 rowY116 z124,
    fromZ 112 rowZ120 y120,
    fromY 112 rowY124 z116,
    fromZ 112 rowZ114 y126] : List (Strip pairRep 112))
private def pairs120 := ([
    fromY 120 rowY0 z120,
    fromY 120 rowY4 z116,
    fromZ 120 rowZ114 y6,
    fromZ 120 rowZ109 y11,
    fromY 120 rowY12 z108,
    fromZ 120 rowZ106 y14,
    fromZ 120 rowZ104 y16,
    fromY 120 rowY20 z100,
    fromZ 120 rowZ98 y22,
    fromZ 120 rowZ93 y27,
    fromY 120 rowY28 z92,
    fromY 120 rowY32 z88,
    fromZ 120 rowZ85 y35,
    fromY 120 rowY36 z84,
    fromZ 120 rowZ82 y38,
    fromZ 120 rowZ77 y43,
    fromY 120 rowY44 z76,
    fromZ 120 rowZ72 y48,
    fromY 120 rowY52 z68,
    fromZ 120 rowZ66 y54,
    fromZ 120 rowZ64 y56,
    fromZ 120 rowZ61 y59,
    fromY 120 rowY60 z60,
    fromZ 120 rowZ56 y64,
    fromY 120 rowY68 z52,
    fromZ 120 rowZ50 y70,
    fromZ 120 rowZ45 y75,
    fromY 120 rowY76 z44,
    fromZ 120 rowZ42 y78,
    fromZ 120 rowZ40 y80,
    fromY 120 rowY84 z36,
    fromZ 120 rowZ34 y86,
    fromZ 120 rowZ29 y91,
    fromY 120 rowY92 z28,
    fromY 120 rowY96 z24,
    fromZ 120 rowZ21 y99,
    fromY 120 rowY100 z20,
    fromZ 120 rowZ18 y102,
    fromZ 120 rowZ13 y107,
    fromY 120 rowY108 z12,
    fromZ 120 rowZ8 y112,
    fromY 120 rowY116 z4,
    fromZ 120 rowZ2 y118,
    fromZ 120 rowZ0 y120,
    fromZ 120 rowZ125 y123,
    fromY 120 rowY124 z124] : List (Strip pairRep 120))
private def rows0 := ([
    shiftX 0 pairs0 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 0 pairs120 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 0 pairs104 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 0 pairs88 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 0 pairs72 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 0 pairs64 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 0 pairs56 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 0 pairs40 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 0 pairs24 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 0 pairs8 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 0))
private def rows8 := ([
    shiftX 8 pairs8 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 8 pairs0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 8 pairs112 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 8 pairs96 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 8 pairs80 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 8 pairs72 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 8 pairs64 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 8 pairs48 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 8 pairs32 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 8 pairs16 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 8))
private def rows16 := ([
    shiftX 16 pairs16 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 16 pairs8 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 16 pairs120 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 16 pairs104 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 16 pairs88 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 16 pairs80 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 16 pairs72 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 16 pairs56 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 16 pairs40 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 16 pairs24 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 16))
private def rows24 := ([
    shiftX 24 pairs24 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 24 pairs16 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 24 pairs0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 24 pairs112 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 24 pairs96 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 24 pairs88 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 24 pairs80 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 24 pairs64 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 24 pairs48 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 24 pairs32 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 24))
private def rows32 := ([
    shiftX 32 pairs32 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 32 pairs24 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 32 pairs8 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 32 pairs120 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 32 pairs104 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 32 pairs96 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 32 pairs88 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 32 pairs72 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 32 pairs56 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 32 pairs40 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 32))
private def rows40 := ([
    shiftX 40 pairs40 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 40 pairs32 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 40 pairs16 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 40 pairs0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 40 pairs112 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 40 pairs104 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 40 pairs96 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 40 pairs80 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 40 pairs64 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 40 pairs48 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 40))
private def rows48 := ([
    shiftX 48 pairs48 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 48 pairs40 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 48 pairs24 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 48 pairs8 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 48 pairs120 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 48 pairs112 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 48 pairs104 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 48 pairs88 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 48 pairs72 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 48 pairs56 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 48))
private def rows56 := ([
    shiftX 56 pairs56 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 56 pairs48 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 56 pairs32 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 56 pairs16 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 56 pairs0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 56 pairs120 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 56 pairs112 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 56 pairs96 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 56 pairs80 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 56 pairs64 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 56))
private def rows64 := ([
    shiftX 64 pairs64 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 64 pairs56 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 64 pairs40 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 64 pairs24 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 64 pairs8 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 64 pairs0 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 64 pairs120 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 64 pairs104 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 64 pairs88 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 64 pairs72 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 64))
private def rows72 := ([
    shiftX 72 pairs72 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 72 pairs64 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 72 pairs48 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 72 pairs32 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 72 pairs16 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 72 pairs8 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 72 pairs0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 72 pairs112 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 72 pairs96 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 72 pairs80 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 72))
private def rows80 := ([
    shiftX 80 pairs80 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 80 pairs72 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 80 pairs56 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 80 pairs40 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 80 pairs24 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 80 pairs16 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 80 pairs8 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 80 pairs120 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 80 pairs104 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 80 pairs88 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 80))
private def rows88 := ([
    shiftX 88 pairs88 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 88 pairs80 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 88 pairs64 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 88 pairs48 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 88 pairs32 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 88 pairs24 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 88 pairs16 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 88 pairs0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 88 pairs112 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 88 pairs96 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 88))
private def rows96 := ([
    shiftX 96 pairs96 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 96 pairs88 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 96 pairs72 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 96 pairs56 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 96 pairs40 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 96 pairs32 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 96 pairs24 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 96 pairs8 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 96 pairs120 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 96 pairs104 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 96))
private def rows104 := ([
    shiftX 104 pairs104 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 104 pairs96 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 104 pairs80 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 104 pairs64 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 104 pairs48 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 104 pairs40 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 104 pairs32 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 104 pairs16 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 104 pairs0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 104 pairs112 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 104))
private def rows112 := ([
    shiftX 112 pairs112 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 112 pairs104 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 112 pairs88 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 112 pairs72 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 112 pairs56 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 112 pairs48 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 112 pairs40 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 112 pairs24 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 112 pairs8 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 112 pairs120 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 112))
private def rows120 := ([
    shiftX 120 pairs120 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 120 pairs112 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 120 pairs96 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 120 pairs80 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 120 pairs64 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 120 pairs56 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 120 pairs48 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 120 pairs32 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 120 pairs16 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 120 pairs0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 120))
private def patch0 := 0x365844078214aafb6308cc8dc7100643f57ac075e032fc048caaed4
private def patch8 := 0xa047166901039c4118236b737f8153c95370083638b2b08c3968b901733eba1c206e6205426291d06e0a22101d8828c8c21d00c25ff1c409f2188e101f20dbb20189aa5b402c90665f203ee3cf36
private def patch16 := 0x1559401da06132881c015d9c02a011c4c63982f5a22210488f0184f009f994c002c49553800f720f33c0ace0c9bc02a19621c00574dd1a0254a33cd813c314679018c7139f04bf44da28046a58360053d1e9ce03ea8546b82aa06774c1189ad43e09e208e8601ca129e481ea3e77ec47d4f9f5c161b1f50f03fc7d2d7011d812eec077e1752204ecdff140aee8fa9e819e4575e8152096b8613a4a378e0ba37e303897fc812844c458f6380a883d1cb02d58bcde829d21b52049ea4aa1813472e854000198847017db8db600d55ddd081432f2ee0021772585809ccb04f00e983feb20a5293530053c4762e855cc881dc15b82580608988aec900ff159df810e271df809861649201aeccf4e01c77bd6585c2bd887415745c9d4332d294dc04666eeb4820d35b8a031cdc70cc1553161a4100351bc1060900fc4822ba5682a056d181610d462da71807814ceb00859416d60a6a589530ca86703202988ae60812b8734f809daab4a000e090aba8507c6466c14750d84803526579202b68c45100da45478c14c094a3e0a8801069028b8d438006145280011795347c01192585c152b3521d05ae8dad1c25b4fa70604dd1ac5b041775c4502948a5500122cef4be075efc4c005173de3e0664a5868424723e23809f86298c05033ba9501e03dd2a82a68fbeaa13731c108049410f37857e4056c8316560c080a463f08a03721619401a6c071d808ae291d806bc56b1e02866bf5885f0b974801430a310807d4d91a20ca2400f101c706fc3c14501b034002233b8304a71590f81fd37e2f012a10535003a61df6e04d03f28b8509be987008c61d20019f84449800838b6670021b7faf0055612b8402bf079d20a0488c070634ae53cc0ea464dd008b6a39bd0cce4100c8096348b582c29c045419a44756e02c764d4f0110c2b418030226178093e9a49004306188d861432b20822e9e849623fa18b560292814850168c0216c0108286d012631100504114dd11067387511451116d26c091a9c8c104da2285d024a2671dc50219e922184c1a277017c5bf7a8139a1ec48083213028097e2b16702b548d7b01fa8efa5804de162180405068f20a8343b84810b0d2d04261a1688e09983d06d0a1a82c2b8111b00af010b17a82c29903a802042b5dc04803023cc903270f499015f0f405804ba2625780a7c250680f3857534226cacaf30c9c07eba062b28134412d48392c1470fd4ec03a76bc038028c1c33c04a1f5354190c82459
private def patch24 := 0x4727ca0882ca1230a805657e6ea1942e2044186e9623b0d5b4496f02ec420e7800a42dba00262882b7803b1fbddc10f1aa25605e4e227102647d307028385a3400d25f806804610a94a008371d4f864d9ef0000ea5a3a5806642d2e5
private def patch32 := 0x0
private def patch40 := 0x2a8dc8e28196cbb62902ca061d400f0c28a6010fdcfb081a767f47b04aa502b204a6b55b9032b93f21a0a162487504a05502f81dd861ba00e318dc56092e2f9e10c7251a7b043f3de850074a128fa095c74c25
private def patch48 := 0x105aea744059c1ce3a82a22c21200fe0c0ea20a3cb298002f456db68645b2a8f010d20782e0a8ca888f0217029e705d645d180154d3e054051af02f60b7e8da04804c252ed8561c829260506137b800f921de901333fcaec143131bc207985c74e044b746de0236b7e70412b9b3a4e072ee42940c9a4774a018b472468044e4abb4186af7cf001ac00fe08249b8b1f02eb21a18c18b0eecd20cfb5da020149388bcc29d094f400626f8a6900e5964648228949ba05095c2bba03f3195e00ce45c45882712267c80ff02fe3402b2073af01c59341000343d8b340fd810e30252e2c78a0ce154aa782562878040059a965428d6b163202548e695800049743813ccb6bf01714ece19087e7038380d646e680212a094fa03fa39f961d1f40c3c80efc4d7a84fb9ec870029d1ed6f00410e7d30408345c9014fc1195c066a2ef56053c1ce3e822eb7212401d95beba05e07e34b0c9e2b133823ab5213429721e38409e833de3052103cac8180a32cd41408d4ae21952b51470535118250413c0b9a041da36b100a62170a304c62af0c8a5e2d200832e8cdc3412d6c2f2803797fa7802950f41d410a95ec8a04d9148fa1a4e8ae7d016843e23c2bba13250272afa0c904e04c840028a97e124131d5007c0a1c68c2f04d64ec27063a2cc69c05a637968105518d61051c0f8580a8e0e607012616c9f4035eba722051d0a43a807faeccac21fd4c69607a4ed4ac01777d92d889ec6d2a41374fe286174cef93908c38131e0061c664780e0dcfb9c099e934f804a0490da8dfe39117407a0c4ed218c857a6b0bd37427f820e3534f40455bada00483051c60c776004402870ab16c12a13e27611c2d62e410e1882d10195c022340b6d9655829509057200f7385b28003c6202422ed9b5e013549c33704d939a8100bac5701004ca1e2dc17c28669402da814690160a9abc010c1553c0162cfc40a04db2ee4e005ac2268c13808d99c053edd65a047357a25013d41a0a8128916a0600d50958912007f4d9803f1b9d4003f21f9340992481240cc43486001e133a6700a39f0b20034b0c44804c82f015023da7c2a811fd18aa4010ebb2eb029032b8c81d3824b000f4da79380724e085800087fad581d3901ac829d47a646154800f1c0b1224f7982159618c8079a0813801b2adef404a13982a81aa3735c841641c6960426fb15f
private def patch56 := 0x4d94c54c02b8da4e4a395a4a6be0360862c50207952c44033407f780a208c57a0b6d804e300c44a10bc2125cedca19b0aa85b023c8ce178267a310e00ce16156c01ad16c1b04f12361f000fc522c40bbdf40e0073cd7163036203d6f08b288fd1812350c0c00666ea848
private def patch64 := 0x0
private def patch72 := 0xb0273cce059b1c40b8055ce609814997d8ee33bb3449e051a3fb0b8499450a2c33b5791fc28e6e68ea0cd70512601944320b0348ca69ee0506abf240d251021e0004399afc02880d70a0350e32af0cc31d2ec823230a1b830097fb1210f30f44901c23b59a807bc205502fb19f93c096e104c8
private def patch80 := 0x47b64933068eae9544244671980133537c1400d79bc8b8d9348754814e8ca43400cc723d00d6147e7000ab4dc04827c24cbd80104607d502a745bcc0694ad830408565f23204a32f855058a2280c85dcc1e6d80e2c4e6f402d6873b504d457709013a92dec8147078c7c2ad01217a0243904ea01cd1f6d402a1586e980afa2cc24044a7b45a8038cbf4982d9056ef01310c476605751d65b02673452e066ed65ef22936b622a0397824d98550c8154412d1af06c0598c832519b0447ce8118c72750061a0cd301643075fc007429ddc00e9ca8028149ce2b3412bf2c05004fe5960e043acaa4a404060f522007839fba05562a05582932274a41478233dc01bf2498f052a48817824cb5932026ce3fb501abe0440b0473648f00988afdc340d1a239a20224ca74505040130b0120c488000b69b6db20a269a8b000779520100604a802804d009f5e01612949104b800b3d82882085a85385063de2a667682202e85c38d015e1bedb811a9bd04810c834bab093a65f9a0168b63b503045de9f806f07173202266e7788153c672f00c8dae568179ecde6800069320c0266a915e811d80f554173b004dd02748d45a029d09028013513b2ca06430716702a0243b908532add60246a4390a027f2046004aa3990f008d4586b01438e90c413711d8451c516bc33027ea0325823423e828096eadcbc017f8e64700c0c7229427721f36a13c51a410025b6ed5b057d42b0d411a07050c06fe42f1c0372754ee86140f6ae40d15fe22602b21738308938e05802103730b833c8f387e2677004a104f00b8c0840d3d29e449498a5c2199e479ac04f328e7e026025c1340da1ee836190e1f63904cf040d60185c0313824d9aada4099e285a00c7a1951f02169cc9a82ea1d21da161ed366404985362304a54531040558f1ea801f90dd7a0496326f2847eb31b941029a3214087cb419408bc61d7b8178326a200fdc3c56009281fe03041c67c0402740e826c02646e6ce06a68cece01fb7791c8a5b04c6bc332c8629c07badb837049413cf809b2bbd20451fd0cb3a03fcd16a8025c82c29015f0a5ca005a61a8c00738c1a0d02620739c84883b09480b15f90f20648eb160033e55947818b3d01ec127cd42b009a82184b03746f6b381d9b5353833381e98a002f0d0980478444ae0008c310a80fa4ea4c0056cf9824041449ef90070275c3452b4b498403c30092302023319282570bb46c23d20b9d802950684d
private def patch88 := 0x593030150ec28d50d8338d783100970d24d3053b4244089f6bb95e8050244a7a14011d80500db8b8dd8101c3e5b423e23305a10850a9ce02a50bf970092c1f4b802855edf40036ab301
private def patch96 := 0x1aec1f407
private def patch104 := 0x6223fa0c027c65f11c029928daf01ac8ef0982991e168c0cb9f9caa12d30868f05333d89a019ec008300ab62cb0014a31f82e13bc6a52480a01a1e3413dcbfb6c169f0843d041e2b764804747709411b956354195a6c1e0027784a5801740fecac28820d1fe173cbc218
private def patch112 := 0x13f1713a002c6f4b1f057d3a47a829629e63830d9a6d040b283d8bd011c9be3281c1c5d5280de23895408628ff060278391d781adc009701355aea00163f234a91188958df0681b2400c086ddee141978df8da045a46b72828eaed00032213fd440b062910600048dd2f0674126a2c0dde2ea1417f8b4ae40d821c0558a81b0534c43866797c0b0441c300ad23dfc60685ac5554094a541f81958bb214033a351bc80fb263e54217508f6824df294a305335163704408aaf344a983674e1351251c214377d236857ec6d53014654e22e10e512e7304457a65200ad4bd12411688adea06d492b4213f2780f50269a348e011344d60019fcb941503408b8728236aae9dc05b65c05415671d55d02f48f22304972c1df013641e4f811c52b53e015d633ac01a3c5b0b8071a33c120976c91400bee7fc6b8113167e8470f57fcc600fb056a202be8a4d5813648b26415688b0240aa84ec930282277c8020a146c1c1489002a0065abf30311a98931786423396401219114f622ef278d90d1d49a41810531acd40e31fbb5217562eb3d0d14398c905cd38197803ba2fc0e077502c680a256ff7802692d148411c00cd7e1a309043601b49282d82462818b802899de6008f6ac6200b447dcf8868f133620068228be60a4c67d21031288e4001b3c242180909c25b217e0e11df052f340260def904c3c03e94c6ce040236b9005262ae90828c1d93d413bcfe332253f164f504dc55e2a89d5893c9805ee3135226cae56452c613e742816f9c2d5033e9298e807d8efd0104b35d851825e87b9100385066fa00a4d970314fb17ae100ccc159000b9a1ba220482d52e605271c850068517b4e44cf95ddcc19fe4058b00fa8c4bb08a94781f810d953c7a08fe4067202dc4019d04ab88de2412e5013983a2055cc504095053b8200b8d3882d81ea30a0618bc6ce04d81ece705fcb933002f49d7946097a18a0704d548e2205b13e8360543c2c082071cf4c8b04e1208c701eb39e2e011754cbb006846ab1104c1150f109424341d80c7dfe9b024c8c6ad602d87dcce023e27f6740eb99940e0628d8e4b001e886ae012e98cd10095139e2e0352df6a202068784b81622b3b8810dd9585c1114a8f290839775378116bcf8582fc5b284e04610b41d04600752400a04423180b3801e5e09867bc5c02aa79ae6865b98d5a42a543ee7607d6d49030ae77ec210936a47c380a260905207f6d386d02ca3038e0088328b540491a258208e056607017286c04007742753c115d462c40522dfa3a03801256f026b07e0e8077d7fd9c01dd09d2f02bd5c95401872bca7429ddfaa5a248603b3b04c22e24a007196cd3044e2149d610c67a73c01e43659806352614a0531c1299601b308124027c4cd74821f2d118012bcc818c163439ef4012584a110164bdc1b01138f1b9e09168644229d48127681d1b5d3601138b1bee19543ed01036c70c288a4a0e45b8127cc01b8462ccea09
private def patch120 := 0x19eaa7226054e534300047b7ed34097e30c300541238c70188043d982682bd67c4496529ce0ab80900101539382b828e1945b014b0822920a4811cc5041561104051345c0d00871d1ce416a46430200378a64a064200284c336c8a9c60688cee25

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover0 : goal 0 :=
  of_checked rows0 patch0 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover8 : goal 8 :=
  of_checked rows8 patch8 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover16 : goal 16 :=
  of_checked rows16 patch16 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover24 : goal 24 :=
  of_checked rows24 patch24 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover32 : goal 32 :=
  of_checked rows32 patch32 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover40 : goal 40 :=
  of_checked rows40 patch40 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover48 : goal 48 :=
  of_checked rows48 patch48 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover56 : goal 56 :=
  of_checked rows56 patch56 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover64 : goal 64 :=
  of_checked rows64 patch64 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover72 : goal 72 :=
  of_checked rows72 patch72 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover80 : goal 80 :=
  of_checked rows80 patch80 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover88 : goal 88 :=
  of_checked rows88 patch88 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover96 : goal 96 :=
  of_checked rows96 patch96 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover104 : goal 104 :=
  of_checked rows104 patch104 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover112 : goal 112 :=
  of_checked rows112 patch112 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover120 : goal 120 :=
  of_checked rows120 patch120 (by unfold checked; decide +kernel)

private def residues : List ℕ := [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120]

private theorem complete : ∀ r ∈ residues, goal r := by
  simp only [residues, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨cover0, cover8, cover16, cover24, cover32, cover40, cover48, cover56, cover64, cover72, cover80, cover88, cover96, cover104, cover112, cover120⟩

private theorem cover (n : ℕ) (lo : 590000000 < n) (hi : n ≤ 1000000000)
    (hr : n % 8 = 0) : represented n := by
  have hl : (List.range 16).map (fun j => 8*j) = residues := by decide
  have hm : n % 128 ∈ residues := by
    rw [← hl]
    exact List.mem_map.mpr ⟨n%128/8, List.mem_range.mpr (by omega), by omega⟩
  exact complete _ hm n lo hi hr rfl

end CubeStrips

theorem OMA.solution : OMA.R_oeis_a343411_R1_H2_R1_H1_R1_H1_R2_H1_R1.H2 := by
  intro n lo hi hr
  exact CubeStrips.cover n lo hi hr
