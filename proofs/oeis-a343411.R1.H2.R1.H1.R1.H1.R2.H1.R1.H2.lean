import OMAReductions.R_oeis_a343411_R1_H2_R1_H1_R1_H1_R2_H1_R1

/-!
For each multiple of eight modulo 128 the bit numbered b certifies the value
1000000000 + r - 128b. Combine the two floor terms first, shifting the longer
row by each member of the shorter one. Use row pairs with at least one group of
size 26 or larger. For x divisible by four we use the larger selection
with threshold 10, since each such pair is reused more often.
Then add even cubes and powers of two
with exponent at least seven. The final 6420 tuples are packed in 37-bit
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
  let patches := tree extra 37 r 11 7812500 p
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
private def rowZ106 := mkRow Z 106 0x166ec1d6baa74ee91d0b9e736e61cab9271ee31c4b87d0ce0dc037d6f4dddba3716dcdadb43656c4d7dae3596af959a9b5069ad29a3b44682cf99db3866acc997b2c652c9f13323640c758d317628c458730b610c15813
private def y22 := 0x4146288508a014
private def rowY32 := mkRow Y 32 0x9c734e61cc096728e49c838e718e29c4386708e09c037e6f8de9bc3780ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586b0159aa3526a0d39a634a690d19a2342680cf99e33a670ce01b334664cc19732c654ca193324644c818f31c634c618c016628c498830e618c2984306608c09803
private def z96 := 0x9c0d80f0060
private def rowZ85 := mkRow Z 85 0xb2f602bfd7eacf53e9bd1fa0f3be6bcbf94f23e3bc5f88f0be0bc007feff9f3bcf76ee7dc3b6f6aecfd93b0f5eeb7d63aaf52ea013fa7e4ce93d1ba1f40e7bceb9bf34e63cbb95f28e4bc8b9001fe3f8738cf16e27c4386f0ae0fc1380f
private def y43 := 0x40660c81883006
private def rowZ64 := mkRow Z 64 0xb275eeb1d4ba814ce8dd039d734e5dca39171ce2dc4385704dfdbe3796f01d9b9b706dada9b3b646c2d79adb586aad49a7b4c692d2023343680cf59d337668cc59732b650c959131f638c658c016626c4186b0a60ec1180b
private def y64 := 0x480700a00c0080
private def rowZ42 := mkRow Z 42 0xb1f5deafd47a5f45e7fcfe9cf33e5bc9f90f1be2bc3f84f03dfbbdf78eebdcbb7f6fcd9da7b3763ec1d77ad757ea9d47a774be91d17a173fe7f8f39cf36e67cc396f2ae4fc9390f1ee37c638af12e1fc3f06709e0dc0f807
private def y86 := 0x494728a50ca094
private def rowY96 := mkRow Y 96 0x136e65cbb95726e45c7b8d716e25c408770ae0dc0b7f6fadedbcb776eadcdb8b6f6dadadb4b680ced95b1b616bed75adb596aed55a9b5169ed35a5b4969011da2b43682cfd9eb3b672cdd9ab33662cbd96b2b652ca013b25646c858fb1d636c658bb15626c4587b0d616c258400760ac0d80b
private def z32 := 0xb4108150120
private def rowZ21 := mkRow Z 21 0xb175ceadd43a5744e7dce39973025f4b393720e35c5387708e05bf37b6f0dd5b936f6d8da5b4067cccd8db035d6b4d5daa35169cd2da4345684cfd9e3396700df1b333660cb595327648c858f31b630c558930f618c2584007c0cc0d803
private def y107 := 0x48670ca18c3086
private def pairs0_0 := ([
    fromY 0 rowY0 z0,
    fromZ 0 rowZ106 y22,
    fromY 0 rowY32 z96,
    fromZ 0 rowZ85 y43,
    fromZ 0 rowZ64 y64,
    fromZ 0 rowZ42 y86,
    fromY 0 rowY96 z32,
    fromZ 0 rowZ21 y107] : List (Strip pairRep 0))
private def z8 := 0x15d68acc896b155fab95690cd56aa7542a720da9551ea25424035
private def rowZ0 := mkRow Z 0 0xb3f61eb7d57a7f49e87cf79bf31e57c979011fe33c4f86f07e03bef7aeefdd3b8f6eed7da3b2f62ec017fae759eadd4fa874de95d1fa2741e7dcef9c735e65cc017f2ce53c9b91f20e3bc6b8bf14e23c3b85f08e0bc0b800
private def y8 := 0x4b0760ac0d80b0
private def y30 := 0x444688910a2044
private def z104 := 0x163696d2899b1b606bad750d3576a8d45a8a0e696d21a2b45404d
private def y51 := 0x4b676cad8db0b6
private def y72 := 0x4306608c098030
private def y94 := 0x4c4788b10e20c4
private def z40 := 0x2aecfd93b1a21ebdd6fac75742bd4ba7f4ce96827a3743e81d
private def y115 := 0x43666c8d89b036
private def pairs8_0 := ([
    fromY 8 rowY0 z8,
    fromZ 8 rowZ0 y8,
    fromZ 8 rowZ106 y30,
    fromY 8 rowY32 z104,
    fromZ 8 rowZ85 y51,
    fromZ 8 rowZ64 y72,
    fromZ 8 rowZ42 y94,
    fromY 8 rowY96 z40,
    fromZ 8 rowZ21 y115] : List (Strip pairRep 8))
private def z16 := 0xa20e4108090
private def y16 := 0x4606c0980b0060
private def z112 := 0xae0fc1380f0
private def y38 := 0x4746e89d0ba074
private def y59 := 0x4666cc998b3066
private def y80 := 0x4e07c0b80f00e0
private def z48 := 0x960cc0d8030
private def y102 := 0x7e8bd0fa0f4
private def y123 := 0x4e67ccb98f30e6
private def pairs16_0 := ([
    fromY 16 rowY0 z16,
    fromZ 16 rowZ0 y16,
    fromY 16 rowY32 z112,
    fromZ 16 rowZ106 y38,
    fromZ 16 rowZ85 y59,
    fromZ 16 rowZ64 y80,
    fromY 16 rowY96 z48,
    fromZ 16 rowZ42 y102,
    fromZ 16 rowZ21 y123] : List (Strip pairRep 16))
private def z24 := 0x1562a8cf19230c5ec3d16e2c4558a584a27c4c89311b034438811
private def y3 := 0x49672ca58cb096
private def y24 := 0x41062084088010
private def z120 := 0x2b4d099531261c3e9712ca564ab84d2824d49492703a444829
private def y46 := 0x4a4748a90d20a4
private def y67 := 0x41662c8588b016
private def y88 := 0x490720a40c8090
private def z56 := 0x16669ccf89b31e60cbb96f0d657ca994727e0ec9792322e43c059
private def y110 := 0x42464889092024
private def pairs24_0 := ([
    fromY 24 rowY0 z24,
    fromZ 24 rowZ21 y3,
    fromZ 24 rowZ0 y24,
    fromY 24 rowY32 z120,
    fromZ 24 rowZ106 y46,
    fromZ 24 rowZ85 y67,
    fromZ 24 rowZ64 y88,
    fromY 24 rowY96 z56,
    fromZ 24 rowZ42 y110] : List (Strip pairRep 24))
private def y11 := 0x44668c918a3046
private def y54 := 0x4d47a8b50ea0d4
private def y75 := 0x4c678cb18e30c6
private def z64 := 0xb275eeb1d4ba814ce8dd039d734e5dca39171ce2dc4385704dfdbe3796f01d9b9b706dada9b3b646c2d79adb586aad49a7b4c692d2023343680cf59d337668cc59732b650c959131f638c658c016626c4186b0a60ec1180b
private def y118 := 0x4546a8950aa054
private def pairs32_0 := ([
    fromY 32 rowY0 z32,
    fromZ 32 rowZ21 y11,
    fromY 32 rowY32 z0,
    fromZ 32 rowZ106 y54,
    fromZ 32 rowZ85 y75,
    fromY 32 rowY96 z64,
    fromZ 32 rowZ42 y118] : List (Strip pairRep 32))
private def y19 := 0x7ecbd8fb0f6
private def y40 := 0x4706e09c0b8070
private def y62 := 0x40460881082004
private def y83 := 0x4766ec9d8bb076
private def z72 := 0x1622a2ce590b096043c56cac1552a8848a794c292521031432805
private def y104 := 0x7e0bc0f80f0
private def y126 := 0x484708a10c2084
private def pairs40_0 := ([
    fromY 40 rowY0 z40,
    fromZ 40 rowZ21 y19,
    fromY 40 rowY32 z8,
    fromZ 40 rowZ0 y40,
    fromZ 40 rowZ106 y62,
    fromZ 40 rowZ85 y83,
    fromY 40 rowY96 z72,
    fromZ 40 rowZ64 y104,
    fromZ 40 rowZ42 y126] : List (Strip pairRep 40))
private def y6 := 0x4b4768ad0da0b4
private def y27 := 0x4a674ca98d30a6
private def y48 := 0x42064088090020
private def y70 := 0x4346688d09a034
private def y91 := 0x42664c89893026
private def z80 := 0x114168150
private def y112 := 0x4a0740a80d00a0
private def pairs48_0 := ([
    fromY 48 rowY0 z48,
    fromZ 48 rowZ42 y6,
    fromZ 48 rowZ21 y27,
    fromY 48 rowY32 z16,
    fromZ 48 rowZ0 y48,
    fromZ 48 rowZ106 y70,
    fromZ 48 rowZ85 y91,
    fromY 48 rowY96 z80,
    fromZ 48 rowZ64 y112] : List (Strip pairRep 48))
private def y14 := 0x4e47c8b90f20e4
private def y35 := 0x4566ac958ab056
private def y56 := 0x4d07a0b40e80d0
private def y78 := 0x4646c8990b2064
private def z88 := 0x160690cc193118600ba1682c6170a81442704cc16120228420818
private def y99 := 0x4d67acb58eb0d6
private def y120 := 0x4506a0940a8050
private def pairs56_0 := ([
    fromY 56 rowY0 z56,
    fromZ 56 rowZ42 y14,
    fromY 56 rowY32 z24,
    fromZ 56 rowZ21 y35,
    fromZ 56 rowZ0 y56,
    fromZ 56 rowZ106 y78,
    fromY 56 rowY96 z88,
    fromZ 56 rowZ85 y99,
    fromZ 56 rowZ64 y120] : List (Strip pairRep 56))
private def pairs64_0 := ([
    fromY 64 rowY0 z64,
    fromZ 64 rowZ42 y22,
    fromY 64 rowY32 z32,
    fromZ 64 rowZ21 y43,
    fromZ 64 rowZ0 y64,
    fromZ 64 rowZ106 y86,
    fromY 64 rowY96 z96,
    fromZ 64 rowZ85 y107] : List (Strip pairRep 64))
private def pairs72_0 := ([
    fromY 72 rowY0 z72,
    fromZ 72 rowZ64 y8,
    fromZ 72 rowZ42 y30,
    fromY 72 rowY32 z40,
    fromZ 72 rowZ21 y51,
    fromZ 72 rowZ0 y72,
    fromZ 72 rowZ106 y94,
    fromY 72 rowY96 z104,
    fromZ 72 rowZ85 y115] : List (Strip pairRep 72))
private def pairs80_0 := ([
    fromY 80 rowY0 z80,
    fromZ 80 rowZ64 y16,
    fromY 80 rowY32 z48,
    fromZ 80 rowZ42 y38,
    fromZ 80 rowZ21 y59,
    fromZ 80 rowZ0 y80,
    fromY 80 rowY96 z112,
    fromZ 80 rowZ106 y102,
    fromZ 80 rowZ85 y123] : List (Strip pairRep 80))
private def pairs88_0 := ([
    fromY 88 rowY0 z88,
    fromZ 88 rowZ85 y3,
    fromZ 88 rowZ64 y24,
    fromY 88 rowY32 z56,
    fromZ 88 rowZ42 y46,
    fromZ 88 rowZ21 y67,
    fromZ 88 rowZ0 y88,
    fromY 88 rowY96 z120,
    fromZ 88 rowZ106 y110] : List (Strip pairRep 88))
private def pairs96_0 := ([
    fromY 96 rowY0 z96,
    fromZ 96 rowZ85 y11,
    fromY 96 rowY32 z64,
    fromZ 96 rowZ42 y54,
    fromZ 96 rowZ21 y75,
    fromY 96 rowY96 z0,
    fromZ 96 rowZ106 y118] : List (Strip pairRep 96))
private def pairs104_0 := ([
    fromY 104 rowY0 z104,
    fromZ 104 rowZ85 y19,
    fromY 104 rowY32 z72,
    fromZ 104 rowZ64 y40,
    fromZ 104 rowZ42 y62,
    fromZ 104 rowZ21 y83,
    fromY 104 rowY96 z8,
    fromZ 104 rowZ0 y104,
    fromZ 104 rowZ106 y126] : List (Strip pairRep 104))
private def pairs112_0 := ([
    fromY 112 rowY0 z112,
    fromZ 112 rowZ106 y6,
    fromZ 112 rowZ85 y27,
    fromY 112 rowY32 z80,
    fromZ 112 rowZ64 y48,
    fromZ 112 rowZ42 y70,
    fromZ 112 rowZ21 y91,
    fromY 112 rowY96 z16,
    fromZ 112 rowZ0 y112] : List (Strip pairRep 112))
private def pairs120_0 := ([
    fromY 120 rowY0 z120,
    fromZ 120 rowZ106 y14,
    fromY 120 rowY32 z88,
    fromZ 120 rowZ85 y35,
    fromZ 120 rowZ64 y56,
    fromZ 120 rowZ42 y78,
    fromY 120 rowY96 z24,
    fromZ 120 rowZ21 y99,
    fromZ 120 rowZ0 y120] : List (Strip pairRep 120))
private def rowZ125 := mkRow Z 125 0x1676b4566a7b3763ec1d7d0f99deb5d5faa753426647a774be91d1d03985e85d
private def rowY4 := mkRow Y 4 0x4c19031060c401782e05a0b18602b0540a41430804e0981282460808c11021040c001
private def z124 := 0x10b15612c
private def rowZ120 := mkRow Z 120 0x2b4d099531261c3e9712ca564ab84d2824d49492703a444829
private def rowY12 := mkRow Y 12 0x9912d63ac357eaf21dab7566abd5642b54ea8d4fa9c836a5d49a8f51902d43a835
private def z116 := 0x948c90d2024
private def rowZ114 := mkRow Z 114 0x159682ca590d115f2b8564ac1962a6540a694c31451ca21412806
private def rowZ109 := mkRow Z 109 0x164698cd89ad34638c11762d61ab3515e2a45189d83ac744b89111621602b051
private def rowY20 := mkRow Y 20 0x9731e63c4397f2ee5bcb78672be55ca794f08e4fc9b92f25e09c8f91721e43c039
private def z108 := 0xa38e710e09c
private def rowZ104 := mkRow Z 104 0x163696d2899b1b606bad750d3576a8d45a8a0e696d21a2b45404d
private def rowY28 := mkRow Y 28 0x95b1b616c287daeb5b6b2d650bb556a6d45a8a0f69ad2da4b4940ed15a1b416828
private def z100 := 0xb290514a114
private def rowZ98 := mkRow Z 98 0x15daaccf99330e5fb3d96f2c655ca764b27e4cc9391ec3643c819
private def rowZ93 := mkRow Z 93 0x5559eb2562444686af55bab15590b195aa553ea654a414626a3543a815
private def rowY36 := mkRow Y 36 0x9b12c638c317e2f61d8b71662bc56c2b14e28c4f89d83625c4988f11b02c438831
private def z92 := 0x918c30c600c
private def rowZ88 := mkRow Z 88 0x160690cc193118600ba1682c6170a81442704cc16120228420818
private def rowY44 := mkRow Y 44 0x4e594b22232c257cae95c436564ab9552a884ca894f29a5310594928e514a22032825
private def z84 := 0xa08e1102084
private def rowZ82 := mkRow Z 82 0x15f68ece697b175feb9d6cccf56ea7d43a798de95d1fa2743303d
private def rowZ77 := mkRow Z 77 0x15269c5369d322614bc9770ed9b4b095529251c2363d2624948c91702d834809
private def rowY52 := mkRow Y 52 0x4e99531a61c4297d2ea5b4b38652ba554a694708a4f49a92d24e0948e91521a41c029
private def z76 := 0xaf8ff13e0fc
private def rowZ72 := mkRow Z 72 0x1622a2ce590b096043c56cac1552a8848a794c292521031432805
private def rowY60 := mkRow Y 60 0x4e89bb2762ec1d7d0f75ceb5d63aba16ea9d4ba874f41dd33a5748e8e81ba2742e81d
private def z68 := 0x11d17a174
private def rowZ66 := mkRow Z 66 0x2b8d1196315a28bf1722cc56b2d14e2844d89562a23c448831
private def rowZ61 := mkRow Z 61 0x15b686cad95129a26bed71acb59432659a9b5069ad350698a68ed11a0b414026
private def rowY68 := mkRow Y 68 0x4e194326230c217c2e85cc361642b8550a984c2884f09a1330584908e114226030821
private def z60 := 0x9d8db0f606c
private def rowZ56 := mkRow Z 56 0x16669ccf89b31e60cbb96f0d657ca994727e0ec9792322e43c059
private def rowY76 := mkRow Y 76 0x4d592b156244157aae55aab4862ab554aa55490854ea9952aa5208a8d512a15424015
private def z52 := 0xac8f91320e4
private def rowZ50 := mkRow Z 50 0x1656a35359ab1d60abc676ad557aa9548c8d4ea97522a3185a855
private def rowZ45 := mkRow Z 45 0x1662cb561a0328620c1882cf85c0b21582a614b261402684a091822c38440821
private def rowY84 := mkRow Y 84 0x9b32662cc197f0f65ccb59632be16ca994b2864fc1d93325648c8f81b22642c819
private def z44 := 0x11716e15c
private def rowZ40 := mkRow Z 40 0x2aecfd93b1a21ebdd6fac75742bd4ba7f4ce96827a3743e81d
private def rowY92 := mkRow Y 92 0x4cd95123626c0d79aea1c6b4d61ab355428d49a834e69a831a534868cd1502342680d
private def z36 := 0x9a8d50ea054
private def rowZ34 := mkRow Z 34 0x162694cc996d1a604ba9692cd974a89452724db1692122a424836
private def rowZ29 := mkRow Z 29 0x161692d08a0d31632c0574ae21c33455caa1512a0840c714b290514a22043045
private def rowY100 := mkRow Y 100 0x4d192316228c117a2e45ac351622b4548a584a2844e89912b0544888d112216028811
private def z28 := 0xa98f31260cc
private def rowZ24 := mkRow Z 24 0x1562a8cf19230c5ec3d16e2c4558a584a27c4c89311b034438811
private def rowY108 := mkRow Y 108 0x4c590b1160440578ae15a2b0860ab1542a45410814e298528a420828c510a11404005
private def z20 := 0x111162144
private def rowZ18 := mkRow Z 18 0x2a6ced91b0b6133cd6dac3556aa649a7b4c692d24c3343680d
private def rowZ13 := mkRow Z 13 0x579a332e63c4768b2fe5ccb395f0bd96ca794326e4bc1762b23e44c839
private def rowY116 := mkRow Y 116 0x4c997122624c09792ee1c4b49612b255c289492824e49b8312524848c917022424809
private def z12 := 0x978cf0de03c
private def rowZ8 := mkRow Z 8 0x15d68acc896b155fab95690cd56aa7542a720da9551ea25424035
private def rowY124 := mkRow Y 124 0x97b1f63443d7faef5beb6867abf55ea7d4d08f4fe9bd2fa5a09e8fd17a1f43403d
private def z4 := 0xa68ed11a0b4
private def rowZ2 := mkRow Z 2 0xb435068b4e1903085e0b966c2c0550a4142c784c092118225830801
private def pairs0_1 := ([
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
private def pairs8_1 := ([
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
private def pairs16_1 := ([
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
private def pairs24_1 := ([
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
private def pairs32_1 := ([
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
private def pairs40_1 := ([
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
private def pairs48_1 := ([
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
private def pairs56_1 := ([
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
private def pairs64_1 := ([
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
private def pairs72_1 := ([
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
private def pairs80_1 := ([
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
private def pairs88_1 := ([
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
private def pairs96_1 := ([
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
private def pairs104_1 := ([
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
private def pairs112_1 := ([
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
private def pairs120_1 := ([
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
    shiftX 0 pairs0_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 0 pairs120_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 0 pairs104_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 0 pairs88_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 0 pairs72_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 0 pairs64_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 0 pairs56_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 0 pairs40_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 0 pairs24_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 0 pairs8_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 0))
private def rows8 := ([
    shiftX 8 pairs8_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 8 pairs0_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 8 pairs112_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 8 pairs96_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 8 pairs80_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 8 pairs72_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 8 pairs64_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 8 pairs48_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 8 pairs32_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 8 pairs16_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 8))
private def rows16 := ([
    shiftX 16 pairs16_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 16 pairs8_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 16 pairs120_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 16 pairs104_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 16 pairs88_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 16 pairs80_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 16 pairs72_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 16 pairs56_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 16 pairs40_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 16 pairs24_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 16))
private def rows24 := ([
    shiftX 24 pairs24_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 24 pairs16_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 24 pairs0_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 24 pairs112_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 24 pairs96_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 24 pairs88_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 24 pairs80_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 24 pairs64_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 24 pairs48_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 24 pairs32_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 24))
private def rows32 := ([
    shiftX 32 pairs32_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 32 pairs24_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 32 pairs8_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 32 pairs120_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 32 pairs104_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 32 pairs96_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 32 pairs88_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 32 pairs72_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 32 pairs56_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 32 pairs40_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 32))
private def rows40 := ([
    shiftX 40 pairs40_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 40 pairs32_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 40 pairs16_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 40 pairs0_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 40 pairs112_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 40 pairs104_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 40 pairs96_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 40 pairs80_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 40 pairs64_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 40 pairs48_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 40))
private def rows48 := ([
    shiftX 48 pairs48_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 48 pairs40_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 48 pairs24_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 48 pairs8_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 48 pairs120_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 48 pairs112_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 48 pairs104_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 48 pairs88_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 48 pairs72_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 48 pairs56_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 48))
private def rows56 := ([
    shiftX 56 pairs56_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 56 pairs48_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 56 pairs32_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 56 pairs16_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 56 pairs0_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 56 pairs120_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 56 pairs112_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 56 pairs96_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 56 pairs80_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 56 pairs64_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 56))
private def rows64 := ([
    shiftX 64 pairs64_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 64 pairs56_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 64 pairs40_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 64 pairs24_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 64 pairs8_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 64 pairs0_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 64 pairs120_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 64 pairs104_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 64 pairs88_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 64 pairs72_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 64))
private def rows72 := ([
    shiftX 72 pairs72_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 72 pairs64_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 72 pairs48_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 72 pairs32_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 72 pairs16_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 72 pairs8_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 72 pairs0_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 72 pairs112_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 72 pairs96_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 72 pairs80_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 72))
private def rows80 := ([
    shiftX 80 pairs80_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 80 pairs72_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 80 pairs56_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 80 pairs40_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 80 pairs24_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 80 pairs16_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 80 pairs8_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 80 pairs120_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 80 pairs104_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 80 pairs88_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 80))
private def rows88 := ([
    shiftX 88 pairs88_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 88 pairs80_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 88 pairs64_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 88 pairs48_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 88 pairs32_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 88 pairs24_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 88 pairs16_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 88 pairs0_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 88 pairs112_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 88 pairs96_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 88))
private def rows96 := ([
    shiftX 96 pairs96_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 96 pairs88_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 96 pairs72_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 96 pairs56_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 96 pairs40_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 96 pairs32_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 96 pairs24_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 96 pairs8_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 96 pairs120_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 96 pairs104_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 96))
private def rows104 := ([
    shiftX 104 pairs104_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 104 pairs96_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 104 pairs80_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 104 pairs64_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 104 pairs48_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 104 pairs40_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 104 pairs32_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 104 pairs16_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 104 pairs0_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 104 pairs112_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 104))
private def rows112 := ([
    shiftX 112 pairs112_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 112 pairs104_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 112 pairs88_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 112 pairs72_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 112 pairs56_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 112 pairs48_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 112 pairs40_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 112 pairs24_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 112 pairs8_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 112 pairs120_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 112))
private def rows120 := ([
    shiftX 120 pairs120_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 120 pairs112_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 120 pairs96_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 120 pairs80_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 120 pairs64_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 120 pairs56_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 120 pairs48_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 120 pairs32_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 120 pairs16_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 120 pairs0_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 120))
private def patch0 := 0x31515e59407291b85e0cc371a4686cc04304036584407826d4dd2e2050063a5a866daf971c474e630a0184ae0a3809038f11386af1c82a40631c2e4c090ae50a0047926f6b06ae13f41002be5e81001df1f5fa0c7142f5804afc25a10331846d0411152bc5502658beda0060cad0803284e3ce0214aafb6300d3904b88016baeb882d960f02c1728d8a5901346c181824b2537842332371c40954a4d08032b80e06003044460005014ce66053d08ccb04365ee9085973cd3280321fabd6035f0b80d01d780cbf0a5805162412ecd48a40438b56d603b2632d881232abb5004ee0d1d001527c32c
private def patch8 := 0x922d262201329c60402811c59a4040e7104604fb1ca1b04707c417015dcae1c815c50115a38b2e55f6058e07a7806c292d3d011b5b9bfc09c0d443a004e9a27c00874d4118284e4d35600151d64b0d6f3680782b606359c2cde3c12201d412bd1054f254dc0210b429d42afa36b7e010133477040c5ed5d020d8e2cac230e5a2e405db2204a0c5a17b7f01733eba1c206e6205408dcbe24813148e83700a7cb932835282334e1444203b102be9086f02b00d849414ccefaac0a04a5541053c014d3023134d750532140bfa0a6e3f18305571ca2100ed4845a813d12035a0a9e3f0cb0b9481aa8028296b7b0020a53150025e15bae0c007b25201508c2e1411dd9631a09da4ee0c026c537a5803a4209a405857e68819ceab40b08dc7a55f8407498290037e4a960077cec9ca14247524b001f46c6d414087cb9643ee5838903686d33b829210651004064800c09f29880102238ea180559ba8a2c4a2a1cb3c029f0c61a0b7281632829709d140011a23bde0924c287f00df8590d019d40d46c4f44b8de207b2ec50004945ee0e80641a8df428f62c07801509f35405191843a003045464029f4baeb209e64494d045a4faff816642714c1079b38920446d4ac5020f75d3b8027952dd4083a2582a00462bb7b00be88eb8822c0c19cc0dc9e029009b277cee0b337ea3e0184bfe38813e4311c2093c5c9f101f20dbb205f106fb280c4d52da00922412101c9e50c4906749503000b5dc4c7007ca8ca7f01f78763b01fd159a842728a2eb00300913380bac5b72611d0b9b3cc10a812d0e06e0d4a040ce22525c086639ba0404c6208e408c29b98103df6a47a826d82321013085d282009e38b5709e73739881f034920430ccd4c521648332f9019e83e6202511a941c02f9d9c7200490653e0caa3601e8e4590068c07dc79e6c171c9be6604a71f89d85923b60780f258b2cc02c81cf41
private def patch16 := 0x174cab2d009c98b6d427fcf263a02409966700454ea02c3620d91a0076831b7b02fc9466e852f4ca0482b525909606db1c14c055650076814a873f102221cd6960b2c1190604077b70702c81860e02b28b9f6208e8e2df203099440e00f6cd2374166c70840082ebcadc034e6af860215a53c3814bcccc600a665c632047a7be1405f8c393b407e164724045911a8a10a69c468808738fd300576700a8077869f65023898c7305eb444420047e70924488f0184f04e64a52e81ba42e820146975284294ccf2040d7d0fac192ba98f5741258d35c8075f1097d04f96628c006a44fa8c10ed2e5fa0abc8814c029505be0084e46b9ec162412a801af254564048579e2b06074194dc1624c48d0013f3298005892aa700c9849687c0f720f33c14de64bb80d4645acd80c6360d681221e487222a6e2f46058b2b83e8d902f7d1033e59c96a04693188305941960901c745f45c09e9ac67e259053bad02da94c1c01ebc4134834a5728161132de754012c9b64506b58116cc4ba0cb74013cf156750567064de019e4862542bb222c6008210394402a19621c003ccc263c08c237468015d3746809528cf3601cf45a360278628cf20040ed72d13cb854bd06c68a42f411c9dd2a4192a16ef0018c7139f008d2ace7800ea6c19e10092addc097e89b45023f3b05040701e361c1a80a090010e326be982742f86a412252656a0ae27841801941bfe785ef85dd64155103aa627def221f0286960258849945f4812bd73c5c35292b441053e5047d0e8130d3a0087241bf431c8897b9011a960d800234629c80a7a3d39c07d50a8d70d760f0aa81c7317bfc073a50378143cd3f48042349580045bc599f006e9fedb20156f9afe05540cee98119cb83080bbca1f3808c4d6a1f019c994460a8230f1b41185924b00026343d40a009820f053f39cc18070e638780060cd76a1137990838278823a180f62179cc098ed90c001ca129e481ea3e77ec12546d5c00a20b214a00f88954502be93524007ad3773202b73307c0aed9240000baccb01047d4f9f5c0414b5f78027b9506502932c30043264015bc14501d3bf03d2846a006b513b5244629f55d2161b1f50f0a79013da01c887ddc00f883ee9e158121d5a00d694ede86b19f2120070e610fa16f31156b03fc7d2d705cbc4a3c808ec0977603bf0ba9103a127bb100a28e2f2c05b24142004ecdff14057828a258155bcdb2804c53474415dd1f53d057015c9a828c88c8f4110de6a9404b234fb4033c8aebd02a412d70c07425e92a10f73052c042c3d18300ac49676035291e180003f33418106b9906d84e928de380ff1a351a039509a9a03e0830938d2ea53e2c42416c70a153d27807057d13a00017a48724802ee55b3801e31c23c0b918848f00ce0daf1015f0560300ad26b0240ba37e3038081213ec011a1e0834072b124aa0d004410502b59920dc23ba1f5160aea46c7600e926fe3097fc812844c458f63817fb0480601b870b9382a20f472c1279c40900aa883878027c8a30f068294d90c07265d86816a5165260870855539df2291bf4242a503681118abb8f0bf708b9e82392b89f406b6552b0040ce9b0605730a4760164b55c482e42231940343219e600678c52885124ae0a40b562f37a06004b38c1d53188c9821335892010487b65003c12d45a053a436a401d3bf07d80ae24717624f52550c04a5692bc01d0bed80801e4a178613472e85400ca96aa08000cc42380bedc6db02796ac6f9035577742099a9a1dcc2865e5dc007b6ff18102c291a0d869428e1b800766203024432a4a7003702be401a6a91ce815b8898fe09b213e860bf980282029426e43c085dc96161ae430c2c00f89820c8d144a33bc355414b0802732c13c0d4e4121601a33aba642e28bbeb20ac83591d032981d138252b720640f9d565ce16430a9f50a3066d9d81d307fd64140d6f07e06fa4336402059525c0015c9273c15500faf6167ed06ec03c68426402273bf38c1161bf3680aca30d04052949a980672b1208002be39c3808c29b2a40ac590c480030c9570034d92398008f69029c041e4dd6c0192a8bd1015bc24804079d070b1053c4762e855cc881dc15b82580601bb2ec960c6c744638525057ea8308428e320ac0554ad010f359d90a1f9c2bb0061a5a08c4438d372d044c4576484e74ad1f40a906b734055aa376004de62c2a009a47b7dc0a162d3c00a68085d60acd6b57f807f8acefc08451971a04389c77e153446079828d1c174c0ac5ccdb40784f91cd036d445a18183c701100d7dcdd1c175f0a88205523723a02b487d00820fe40bd814309d37c026185924829e8966b807de5214004eafbe9600d7667a704414b62e406525785e055711dee055136a390959c1c8fc071def596017870fad01e86739c80b4cb01f010b5d133e03629f38201fe9460e02a51d908c056a22caa257b145bf0b857b10e8413a7ae344f406c6742a7c0f1a20bcc82c07056a45864015745c9d4148646ba10d52066a581d0a5ec64142868c38026d2bcb5003d968530134c9102807da035280297022a8052848a7102aa186130137d7e954109e557b502c2471b4869e9d145027424e22008b2d31e50beb73b0484b545d88011e9bda1000c12796b04f31a32002ac94220c665a529b80379259470a9f8e4a4023e822b3006d2521820886b7a6f03468a41d019d93dda81289743be08ccddd690500374fd0e502ff7101069adc50019d2c80c0c7371c33095040597c12f9653800abc32c3c0d214c42402201b1b7c2baa341c01553161a40ad9511a60149338c54130584a740720fb9d50d5e1020382262e097405c24d274234f278f10bb7794f782093488fc335d820442006a378204e15e41281e0ba5880033e5615e16bc8d33804ba6621b860900fc481085e796807206bb3d02966cd7b007e48b66807124f140063f1095d04b066271069820535822ba5682a07b68b2ff017a9309601da4142b00ada302c20a2c93510003b9584600b345f82422aa560b40a1c21dff04eb492e1062a9e4af43518b69c619dab443502b184b09027cab126055547706204252113d00f0299d6010b282dac07664c1540a76688f90a898f072864f20899408b5776861a6c6113a0cf057464829a96254c0aae1cbc42776d327d03ab5f96081aa43f1c8232a2348216371541404dd0ad270033ca904002d2502041552fc6640d3903cbb0144c7c1881109d685e029900e9904f95563a0064c9a4c013b5638080a64784c913d874af882a30714a009b8c1f0e1950ce064035d824ca012335bc101005d3b4c17eef452f1d3115ec102988ae60813056aae405e71781b10d48e4e882a09821ac1354dfc481a267298b055109c038024bd9b2005d06374e0512ffe5420e96d78c8173b8fab80f119251a107e8c78c126382b1f80aec8061013949744e072efdd7c04ae1cd3e027501d8b450a9c3b20092e7f26409f387b0c869296a5c40802468420019270f003616655e85693b0a5009ba399ee15de6c763003d944158276aad280080208cbe08b801acd041e4656104a8ab5d8c34f0c380c154450b7d0001233d401ec855c8047d4fcf0419e479dcb02348aadf01c7b1fab82e520b89805e51600100e090aba841f4a00600a563125610c8cb738032b7c31002149dcb3c106938d58142d204e10a0f8c8cd813b4732d0051a3e30e2a7e458d80b366935e866b2d91d043d64c1a60342f7aaa03b280a0d858bc4a0300605b6614252514d78011292a7380ac4952bc14750d8480a686808218c29364f04b7c9135c23fd2cef8076a24b2d0d3f1c86f807d0c2e9811743a58c03526579200949287f821fb9b1700ada31144056918c8b10b49360c80b93d8ac4017e124c00369151e305133f89080d916ae500429426de06fb0701c03bc72706828ba1231c4f39f70ee0818f1037016b8ccdf013843e72c1035ceae408cedb88900bb62f9e02991980a41394d43e43444e1ade0d08400a8029812947c1510020d2100b2680c04e81b10a827c22d5880242462580315220f909dd80935027690f8102f69eba2805171a87004da58226019543b1e034e432202060f11c7c00c28a50005e42f8a5814a0df8ec2594f9245008a6a38e022f2a68f8089e372520193171e3008c92c2e000ec8355854acd48740a383558601eb9060701a1354a882d746d68e2321002760160139ce80174338ec2f71e1aa8085a312de096d3e9c1813eaa2cec330d689e604dd1ac5b04e00910d020bbae22814a452a80091677a5f04327285905f1238b5812a8e9c70164d0b1060b9e65b42028b1d13e01095d08f40306eb2cb02b3860d201d7bf1300097e360a403cac572202648d61101c116dcac145cf78f827dc3b70004367203d88a7c7557c337942220080e7cece0c1014d768246aef6102b9e1f21c0a5c53c6c085d81b36092b46c008095227af607dc70ee7001a60d9d01eeaf09f809522baa604251d85a01e18f64a05472f5c440ca6180dc21f825f9b0cc94b0d0829a8cb010142465b4c19da309ee04945aec78204bb21d41139b797607f4c46471aaf373af06990af2c812b8884a214551c06c0d3602a160548065dd82fc9e18581474cdefd0d0a41e0c828e983390130d3632401b9169c40ae800db100874852e024723e238024e68b89042b70e770645af658809b6262b216070e825040e5a92f00fec585e813f0c531805a03fb6305033ba950a988012080f01ee95415347df55029c836ea822a3146dc14a4219e8043d1b84a050b024c98a7ea310cc11e02d520093abb91703fa76a4289603e48a8086a2433a026f20c4e041a7148d828c9ae08826e638210092821e6f03d2758bb0634b0267808362f274010899b6700b066b8c81fdbb303802e633b0c1a2c6d41701bb8e07b02752055841069cc83801812141a0afc80ad902881b532804d2203de02b11858103807a2cb862cac181001e9b25f602391fc7d00615ef9a00ff4624440ae87b6c41564e1e9703ee6a6f781aec0c144148c7e11401831b55004aa4d0da02779726702ed446e1e05e908d32046510d4b004c2a1d440f88345ee04541137b122d81b0880281f9ddc044a3c95a08462f2c9031460167808e3a7af440c23f0c802d51d09d03741879381b90b0ca03228004d400fb1798513f075a1785bcbe54bc0eb9dbad8046d1706b000f8f8008179188d0c143cac9c4143e9a344028b6b95e8a7f046618032a3b180086660aa500d28ee500916c5832c13411ca9e03c5091ed007d8f23501b7bac77c46e235830198814e0e026e381ab8462bfa9700d36038ec19aa435df01fd8be5b00a8471008026e36a140457148ec001f6f76e065c2575c80bed02e50134f129830bb77943b827080972013050034c0650eba12035e2b58f01c73df29c0b8906e5802acd66e812d02b3a4828b87522011714ebec0a0a64c04041c5172a814335fac4080a2c94217c2e5d20050c28c4206781df360078a0f3cc218901a3d042904d5b00c2c3e6a4695ca3ec218f8bc10e04f811cb780ee45f0340746193681816bea0d038f1b78701f53646883289003c40a1c47c7714fd32267861336827c4ebc6b5fc0518fe9e4015c8d20700b424dd480e3837e1e07a6ebc3c03037591181eea95a0814501b03405ed0786a04f2192ba0077c4b63800446770601bcaaf3c01508ca5505cf35a8442eb956d2a39e25c131014b880ce0511951d8c129c5643e17d2ca9f401b6884b7825727b47c0d18b063a1582fe1b404f03447a048bc078a012bd4c8c4084e92e5c03fa4114e82860732244a6d4e61608924128803705795682680b971c01ce348a014dcf124004cc4884f80ceb74b0012b94990603fcbc30404515e0be0814c680d402f175e3a037b0c99902703c3a1022c2e95d4286605bc0060d02cc403fa6fc5e01af230ba40b021116c29c41258e0c9a5720402848590e805e482ee40a024705304a8414d400e9877db812e8a8ba600668b3570a3a886228265a3c1e44b345e68809d86ec4a048a47ae281c93a45c40f4dc91ee229f065ed01ff205b2807d2b2cb81340fca2e1426fa61c02318748004dfc4a40c246cceed229e46109304ff22433800dc2677813c49821c0446a6f1c025f824cb81f6153b041360f71c40688fc02901437f912024103490c2d90566240444fae1004a3420d300a5c5045033f0889304a061fc6b03d65173a820b106a98020e2d99c0674fc45700436ff5e02731224fc055612b8404dd0cc3f04ae386d980afc1e7483398de84609d6465220a0488c0701c7217b3c128c74c04159f050bd0bac3ff6202699de3fc13b01327a214a54f6e09ea36da98634ae53cc476e033cc230501dfa02dd824128479a4ad1c13c444224039cfa62001cb5598d85451acce826e204bcc075ee88e904e90c49e027b8eb23810118837a010ce32a9012b8a844025aa3b3d807e6210860752326e80a8552981022da8e6f43339040321976591a70ce731026817bbac7dc04b1a45ac1429011c60b0a701150a261849582f75c205219a44756e0afa6c72a8a642150340b3dd2c3409ee1787719c882ed7827c00e06c0085d551004c0f95e50b4a72ae808e9bf57ec1394971ee01aa1f36f1a18812d80057c1279c0b1d9353c04fb0906e087989c7600f6bfb79013c84a95802131481904705907480a93a4a04295e15138065cf8ccb02e57ec8f027415801413c46d88c09d24b8a202ce5ff59816440e008088615a0c09e802c3b04ae4806b809cc3558009161708e01a71092d03363997d000644b3a8240e2692204bb06d16088d501980a731421d009f1fcb1c164ef90b2000a211b480aab1eb94047e0fb5c0181130bc01218980d024fa692400f2038d9a156504009046c2a514027783c0a40ef1c809e09708945b04306188d861432b2080aa99ed1a1174f424b04b0060e30602078a8833b01d1200796e04920ced0621288fe862d5807cc9c6a0099a5b91f1af37d684814940a42808561807c0684a72ae01d57f2ec0168c0216c330cf882e0134b071303b0712758021050da00cad7152224747533300b573742062a2dc3a807921a0d6027aff9e90c0b2a744017aad5ac01144a9482074c27ed903eb6c410826e93c20c1318cfa0218f2a50ff0931888028208a6e888339c3a88a2888b6936128d5bd6600e3c351e8068a1c8f205d0fd44200746476f8246a723043350be01a024f1083d0b4f7629d81c4823b98202a230e20832c80f604da2285d024a2671dc50219e922196a6694c00c958586024e1b464410d97d9da184c1a277017c5bf7a817abec0e883b576dec098e67cae0a7c3b98f803cbe7850313888c84080c46e89032a2558180d992cd3c0119efc4233ad0bc0202381dda10139a1ec48060a1a166069e376f8018e73534057b298b10285166dd006b6eec1c020c84c0a025f8ac59c12c0f21e0041889f2110f07daff815aa46bd80b89f5192199e5940d004232fa801fa8efa58005e2001c088a196500cc603ca2818a3bf53c2668006a800ab0e4d80141639698967bf22182fd9a2886098461cd00c754c49f008c43a10051653830c0724a4a70090e8740501680ebc780581e345c1068bcaef013785886010141a3c82c19ec96218ba6060d0c5f0e91504ef19ecec013dd14d20660f24720a8343b84809a9a6d18260e0da900118f8e0900e287038820ab1d180839a1a18800eec3add04ae1ccbe02680a833408586968222cef62090c330232d820f91099812053217c34a6e52310b8300d6d00ee3db794261a1688e1912964540b9b6e88c89f83185543348578a437cececea020271b2782059529b00cf53dd4808e6a141a00548606d066902b0c82921e63a009983d06d08df824bf05f1148a380e1d8142814350585702236015e00cdc1a460129c6530020e30c89e02887ee6b055a179c4810b17a82c095c74019039e3755406569d40084d091a5720780d9000098484e3e023d26c0780651a3d3e01650c441046f0eefe00274016c046d600aee08b62161a10c478d128245a1343806fe0d1b01572f94d70ccd00c1102498106d011e505acc02b70a40204c91224c0a640ea0080d25b5b680856bb80900d12d7a305e734c2f80bc5e12581510fd88a006047992064e1e932013281f03c03a06fb2c036c72e350a0a2e051410098d116093a79cb6024d6e1260a31a8c1d40b95e620215f0f405804423bcfa0245a2e10423c1da46a00b70ac9c02da7aa66825d1312bc3294142de029f0941a03626e8b380d78aed0404f5f1bac168e65ad2139b2255b06132e81ec2c1d98c6612b2f95cc03ce15d4d066185820c010a15032226cacaf300c57ceeb012731ca44313d4a1da01e70985e0429454f401e434d01c12c83224208ae8499f02d87ac1c09bc159afc01c5dec4418e496c5202be75acc0243a1d1e000657a5ac19380fd7402ea73cc700e035a9e029ddf88d6046700412004476118809f3a28e40fad901580014e664f00a632f9c82352543643159409a2094a6489d0c8e1d4c585313f513802760f98807ecacdb404b520e4b059b3298340b15eb8c817b4ccc34017c81c80051c3f53b012b8a194607fa68a4b00dc4558e01a1b716000e9daf00e01490808b04a12389582469e43380a4172d3209542dd1801445ed6480cf37497800d60c1f400a3070cf01b9794ec0023bef6b823f60e89e026701d3c01287d4d501fab111683219048b2025022741
private def patch24 := 0xbc41fcc19683cee40b9887ae300664e623c11c9f28220990d1dae0d2060a3602ca1230a821b4eaf9a05a10428e03d18885000deccf2700e56308241a40ae94b04f64e70981062e0dec246a4842206ed1416901692b9e5040d4c451861941bfa202b2bf3750bd67f8da01fc3859443285c40881838fe0b203814a59e04f84936402229d063602cc6ebae052f45e6a02453296e424e616cea074f09078186e9623b0d5b4496f00e01c2cee0976176820b7579b120108494040005a4fa3617621073c02389180980e49fbe3011e5b0a04001898f8204406cad78215ba34981349542da132524cc10d472020480dbbf9a2005ca2740807da1ab1000f590aad0267add040035dd1dcc05b4e569b017a669910285a3705033f0c13720a604a4e101647a1578586c410dc01485b74003d51f844041e25f6e828d1d525c14bc9e8a000892388008497eb44860522dae004524402c03f318550036d761020a3d1669e80e6df618806846173404626905a01314415bc142c622dc00ec7ef77043c6a89581793889c42f5d8f46c0602ccaaf08987ed2f81381d4d40341ca618c1696ff02e02647d30701d1b338d043bd76e3a08ecbf07504cb258e0828385a3400d25f806819aa519880230854a5027519d16c07aa0938c00a11608d04685dc2081bc3be3ac06ca2218607a23d6ca008371d4f8589bf118412552e25a078ae2442039b33d6480f523dc9c6bb5d9b820069011df03984cd4406618b95540f884154c099e448c10055840b6014dbe854031f491bd00556c5e8601f67a6ed85a73a818c11f0e9304076863298143329917864d9ef00006bd346040752d1d2c0425502c901990b4b942c69d123a096c1c897
private def patch32 := 0x9d289d9013297242027a2d00740e7575da813cd1221703d7722f10a2937c0c003e24884a017d0ee1f0ab683235025b90252410685d4a208b89b0c8
private def patch40 := 0xae28acdc059c09c6402cc0fe28806f13af5c2868cb2a200194a5df80494e423c0c363fb181b126601302cc6b7978606361a4003cd217781546e471401657399c86ac94d724363c3413e196cbb62904f726b4102a52822786702659640a22b9528055e40a8802a124452c2b0233bc41860d326602ca061d405410b0ecc11087ae320b041548400a278989015f2b3d90207d3474e03c30a2980a3c63fa700652dae0812a599b5c05943779c05523e26602bb05219c1498b3be6014e5bbbf037f72b480aaf9ae128339d849c218a2022fd03435979202af0914a010fdcfb0809ee6721c039a73d2a069d9fd1ec2f853bdd025b852b7e0cf35727c829324706c353c8f9e003f289386035a75534880cb4ccd412a49751217bc836fb03fd7a86f01774592a00a563908e0a9a134280c34629100820b55c7c083a1fbea09f64d9de09ed884fb09770ceda812a410ce4075c64b19027d8ce6601f8835c200ab60840818ccd80ce03468544301eebd810814390810e06250dca805271808b05a7a71c14017a35b1202e088771026c8ae75826aa883600c4a0035004c2f0a740bf276412828b93c2c8030236268057aa0f1e003a8f22c82552815900aa0ece860810d6d7e01268d831063730a3282535aadc80275111910cae4fc8680f641b748142c490ea019eab335048750ec202502a817c0eec30dd0072814af809558a444066320c33007992666408846e25302cf818520064289cbc1380a81dc02051407001e17b70e008d31abac2b3917e0c09dc1a8a803b026b6981c631b8ac02d61fa58096e44da401a260b74814424ec240f10da55a0009011eb01e01d1a90006bb8980125c5f3c2000cc8add04a045a71805bc3c35c2a260416a18e4a34f603f06925d01673eb3f4089923e261732e1102036b3c163043f3de85047a5c0cd405f438f1001d284a3e84d12d7ba84c54fadc427eace40104ae3a61284a342a2bc1318858f6166ee6559019384427858b16fbb80206160ae37da8324804ac22e9781a93557140b00eedee035905caf0b6128d64016636382c32d8708961038f6ddc
private def patch48 := 0x38248c86105aea74403588b8e18470359db812edb732208d059f1610708d3450a3bbde3841670738ea035d33d4704dd3bd4d01da44064815594987a0a52a09c305445842400a749b87c2bae539900b023657a056a0b4ea81fc181d4414089551406a60d79a048b78a7d0138cc40b800be6ca8416ab218b0031492098828f2ca600031e701d807948e34703648e897827bb334b80bd15b6da0442547ca0d951ba65802d431b3002c26ca5e0a3ac302a05321932282721c4a441368e5536100739454090b40fe405c0967e0040d67283a10e4a8fab053e1751701d1c622e413a89cd3e15fb25d1001f497ead825d39803c05317ff12013854fda014e3a7e5850f47a8b414b56c1b40730d26ed0410513838645b2a8f013d9a30a8044f310f005320352101cea12d7410d20782e06a91bd5205465444788484d64a0085c0a79c139934c640bac8ba30052fa61e6c0f5201bd60ade63965056448a17018c3e1aa8154d3e05401c6e43460d711e2c882b60cb6a40590387b2051af02f608b38ad4902074222b415313b1d61287368240112964e30649ba14fc10720d0ec09e035a9605522f4e7829d08b8a030fdfe9820a28b51630d8f1d02885bf46d02411d5d132e07aca9f15058f0625006528e8b7c02612976c004c1f3db049775c4c86afa4107c2e658660c0898fcc5101368f722803bcbf6382c5d0f6fc1ada185940cae71a6d0c1bcda15012bdc49c41046ed329049775637050ecc2038561c8292604672b9490080183eb8009cd81801341b30d0093816ae40b4a8251e8503c7887008fa5030e297ed1d86019499c1c014184dee001b26b89400a0f970104aa70e7c007c90ef483271c8a3004ccff2bb05604344504e7c9874c33256143c00472c1b614800cb7b827db123b009765a0001a54afc84019491701803d22eed826b6640f80a1898de10a41533c28195be2a2409b231c3205b9258870d7e23853026e01ba74154d1c16007fd0708d0a2f8f4fd01124ba0380ff03a688038d30c810d6a2de9481e98c2d545330e8d0c1ae465c6c03cc2e3a706be92802c8aea303dc06af1b08f045b2218300d04c51f40619846e0060e1f79804667962c811fa67e38112dd1b780ad657d1c03537515501fdad5b6811b5bf382016f3385a0508534d00062bd5c0803da61a28031a977a000148814980c34c03900b9e2eb9406289cf5f04ae6ce9382a91bb580254432f960aae0b5aa01d07917c8ddf311b700e0d8f5e6093abfe1603977214a05c04107c8235a5c2b419348ee940cd43753c01070dbeec55a08f26e05711c5aa00f33d9db858e4773500ac57fe8c062d1c91a0d162e3108063b62d241221ce96e06cac570200489924501fc4122d81121d632a16651c86f011392aed04f08e9ef40a9e4c820280c20b3505523ba8e05914771080b3e37b1c053073395037089891813e367c680fa454684186af7cf00b897a923865c03bac87570ee0f818c6f044b01c28b52184714bc46006663e404136d2e49d03138a4d381bdb6caec06b003f82073f108541bca54b800cb502cf1013053f46a0868b4aa204937163e015a0afe7c2dbe053f600e92e91e014e6ada2020b3dc58c14754e9c0155524c0a0bac86863062637e76428765417e14a0f06dc087298609820e0cec802f7878e7e15ed105e4037418fb581d0b84a20142910bb808d27b2ca098d91ae1826fb1e23c3161dd9a4168abab1903cd7531c01b541974c0db5b6574061f1a91005025ac64052dc3792033ed768080681178d2032a8d43381664735444f292662c05848c77501b39644e00ccc509300a1d6c6a404ba97b7d0c286ed0882a30a269c09ba3faf607f09e2ed089e8f70402a19ec45c1474194220524e22f312157a369853a129e8026aa3fbb236171c093056814c630201bfc1a8299538eea16df0c56c00127c77002353944a412b8e3d0e0aa05f1250b5d888950015c936f02139dc6060001022ba03137c53481f240c2400c8212bda188eee8fd009a962898195c534f03025fa82e14c896b780819972468973a7ed5034e863b6a099ac0156055e2246d81cfbec78c33898212c04dcd9f0b0aa57e93f8104957e980d08f56b2077e3e342153c4400e0484cb519c2845d4dda06111a0c304f45be418072cb23241144a4dd003a10a66f01e491cb70623bba2f4110132d6a025b2c8510398862108152c74500019a10528176a1f74701e694807098e006dec30604ce28064034777142570aee82013f00e00350a9f6619a0c600e0127920ca05c64244a0344d451260890aca8409e7711828a093e316009d081730073623f4e052e47030026630445c005245b6607ece560002778a4ed80904ae004029a580a603f3195e001e78facc0246980a900b745df08196c9223305132d8ed85b9b6da6406ba28442044203ba301a92afd301bfc31280049e519f819c8b88b10c6260d0e016c3b8a7408b9b161a0a9662c2e004d95c1982882812080fe1c4c0a13172903b01011cbd90623b696f04e820f94c15eb0262104e244cf9024c2b58480ee9455e60934d5872024c0c9ce0198a10d3055681b04a0994b118f0b813f59982a394d3e00ff02fe3408b4d45bb01e54fbb900ac81cebc10a058dfa0a787405b10881a3d9020e3cf1540f751ddec08b6e60320ae3251bc80d2c9d20081f4f3f3a0aa0430830d1d49a038016c8c6240951cddae08fcdc06101c5934100260a5d80832854543209d0b348704c6516e886a59262a804ae518dc11c12982100687b1668aaa06504004ac25f5c07ec08718045f2c562094b8b1e280f510ddfe05cd188720194926838156358bb8338552a9e09e8abc231540264830256287804253c12756192ed286c000194a00005849d3d409b61b3fc002cd4b2a146b58b190802958e9c0efd9751204c41679103a30479e018045703814ecd102204a91cd2b0b58816d001b53799fc21be5091824da2038e054a0ca608199304bb41424b9b8c076d01826102e8d8ed0140c742400046472a6000125d0e0c396b0e4827996d7e031f097d4c03b4ec2d0049a6686880a59d2e4c15143f1b209c09b58a022e9044085c53b386421f9c0e0e03591b9a005094c22502100d8bc81230fb4d616031441103216656a015745c464212a094fa03fa39f96007d89f0b08e448d1c41500419dc05d50a9ac08c17cb5781e09c2c3c747d030f203bf135ea05470361e09aba50c7833e860bf0026f25c0e05323420081673f38cc12b96baee056903e0f13ee7b21c02788588280ca4e768e17f42230601b58dcc384641e6e3c053a3dade0a347451f03a67fe688020873e98031a4b90803b7208dd04ff4c0560210a44ab8121cb2d1003e5165b4081068b92007ec5d780015459f4838b2d1d8201a38e6b70192c3c1c814fc1195c13d0b5f4204ae10135819a8bbd58082d9ce2004e2bd720035c820a58652b191a4546482b141a820141b049861c99808aa9bd90118c26d700a7839c7d02288d69b0099811e800d69fe32c07a8f8c7b045d6e424803b38bbd454fc230c004a718939007656fae86442db7083248dfcc6084ec8a11041c75c18062b1e1a6410458348c05e07e34b021e7595b82941a90a804d24783e193c5626715391e41f01df8ccc7007159e6260a6a4887304756a42688e5c6065829721e3840a16749430012137d00160456180200a4908e01d6b8b4905350d86d04b4948e4c303dd41f227a2e65cb04af5fa050e2ab5351c01064715e0996b28200a018f41b810827cd500b69ec47e09e833de30bc37ce24069090e4f8093dfd4900a4207959033b09fa70180a32cd41380ae3e8079af5ce40b3d6535c816f42c5dc27a43e71c1a484b91100fc67f8d0262abc3dc11fc6bd1c154b111510cbd10322807745f6ec13586e42e0a046a57104f439ec58654ad451c14d4460940a4e5d01801068e0b980f6c655402d5d7a59406a2d728308278173404dd339c3833b428bda197eb505a031181ccb883b46d62014ac9e0a20562f624a00948ecad04edbe19fc0464e070c0a62170a3053216a0d811546a3300bb824ec009d27b191039a7b0b58082aeccf42a0df0c9e160f085532499508ed81cb3c26bc1318abc32032876f7b0cb83eaff025b9d283c3434ea1c4083adf94a03566a54206572d73f833890131a0868e00bb14bc5a401069212d32832e8cdc340701008660abf71d4a02978a200425ad85e5006f2ff4f001ec5d795027e8446e014a87a0ea1a5e0043701756458d86930d83684c5c84e9a029714dbc035b4d77e00d4b19c680276428a019aea442c04ae4eed381534107700f056153e04f41877301056dd7905c09cac4410a95ec8a007a8d770026c8a47d051f01edec24ce3f0b8072c1572003e05634782891a6288331115b5c349d15cfa03780b9960d93be87180dd06be5600fd06e3c04f844a09047b47544c33693f05006fefec3c041449f49016843e23c27113fe9c04fb045e803f8722a48408c5e6582bba1325002ef1d896029788c7709cabe832429f62893a078841b02043e58f0e0270264200076ddbd3810bc97b63046651d0805013ada7801c55fe8c0900c744a00da8c8b78010c5c65c5248aa4a2033cf129600518fc3d063cb26008148c690260a2a5f849025550d9b0263aa00f811f1752dc28a2a722101e6896c2022a066a881324e839800d8abf4a02438b80a80664605e81438d185e07ec8caad019d85af9026b2761380dbdfb1ac0a30394e7004f898e100ae1d4dd0147c1f14405631042a00d5379bd89784204800c51bdcd619884420603147a6f78130c4e34831d16634e09b897c05050e1369980b4c6f2d00918a66d4105518d61051c0f858044911de205470730380930b64fa02754a39d051faa6ca80ee5e70a60884d740f030084a3d00d7ae9c8810686558e003aee2aa051d0a43a807faeccac1424c394c0a32030c5029288a078041a8fd38045438f1010fea634b04ce4e64602609de70413b50b8c8097ca700d02584b39d002f868e280f49da95812123a785087c79b480072c654c033680f3b00704f88de032c7a6e480bbbec96c1468028ba227b1b4a904dd3f8a18108c4b4d03414ce84e174cef9390472634010461c098f0116d8f2461814462c8043e6b0100061c664780d59ee2de0706e7dce00128e630006f973df0014a28b22099e934f811822d1bb00e946112414389d8861728bca8304f43ce05803bc684280501d0d5e0940921b5050034a228dfe39117407a0c4ed204011351904365c0f4810044157c54407c8c22a145186201d20cbbb863215e9ac33b0bd2a0056d0bcad0c7646b06014dc37270060d7b62c075428b000bd37427f821636113814406709205e40a745045d151400088c6a1202006329fe0838d4d3d05032dc08816eb3fa900455bada014bf104bf0241828e3063bb002201099b10fe15510cc2204b74c096012b42f5545275608ce020cdc2d30a0c4fb9901d9a61ac81438558b609509f13b02c52afa20470b58b9001ca350da29f83192b10e1882d1059dbe65280ce9fe8e209c66f922032b804468147ad2bdc12056127e288e7066a02db65956023f9ad8a80be854e783632ed1f3027c6ad5580d7080dcc12ac90c0008bc8f219025488007815a282c28120c8e47a45030cc99008e177bd8184b729501190514d414431189214a8482b905e43a51b807ae19adc093a4761202e7327970d8b3c472812eca3b9c10982b37a03bb40360007b9c2d9403d5af5aa02e51642d01d9163b50003c620241325121bc1176cdaf0149b2d10104d5270cdc095165dfe1954499f4025c6a9568472c5d23c12ccf631e08b62b26c04d939a8100bac5701011e16621a16ce2070f04e12da9800a4c5906822922f01e09ea5087c026a0fbaa007abe492012155f1a209fa2b87f04de160b880b1c4c40812c4a3ba807b4652bd08ba12fba811e4372f4330cd6af209d04a11b0a8051f84098f38a8600b85e63a802650f16e10378b81b827b11e160294076ea8021e58b69008f281b700fa1d7d2c13e07a0600690f90480be14334a05fb36a3680b6a051a40486af30101e688a280160a9abc01340a4ad619e60b4d904f716a2d00de177d68010a2c02817d6076c10491430d5004542a6bc12794405005590410204a83f8bf867b04e25c26ea0b36e09ce5e450013488e83823109a94c11bd6917e2440433540c542992902798c30f0016956e4838c0bb4860a3876921019d36d86410c1553c0012069f5e04f408e0180873f286c128ce4b4405d0b86ba0b167e20502798220842d61c7b8006ba09b0604585ec0401bb1a3b941250b53cc19d42c4ce00ca89271827881e0240e99d102445aa77f1503957582a00e741864049fe0f032097a031aa02648481a012cc242782088de6b013fd0359904db2ee4e0026c1c6f00f95b5948184ecb449018a75335800a42b62c054520e70197a6a147038f43d5b805ac2268c13808d99c09d0234b7012a87295864522163811697401201a312c26029f6eb2d003b2e6c1011cd5e8940652f8036030f7a4a601e3209a6007f2190d004f50682a0c046807704deb78a4444861d23001a8beef702005bd7605ed2f17e0023e172d219d01a01e013d02bb104b3bde8783314ed07e09448b503037f760020506c2d130a87192d7a00d50958904d50689301813ea1100b49c94202400fe9b301967173e80a7140d5c33900908603c6fb1df007e373a801ea2509a41340bd11429be3a41d00fc87e4d0428444030135c7b1ac092898c3f00690ddb1007abe18680fd9813460992481240cc4348600150051cc80006218680784ce99c023c8365a814ca7ebb42a41db3e628d69fd46028e7c2c8066c1101e00a69d63fc1680ebd4809b22b9a50093c3c0280a71fd20c09b6008ad0be06ba1b011841933c0652198de40d61ef5f02f47ce39024f2024940c8de98dc39944390b01a58622402570d064412046dbe8199c5348500cf844b2020101ca3813182fa720838c5c9514240733701f1b531b82d0de081609905e02a04af02ec70401c3c1583260113900220f262f047b4f85505583fa12433545d104106b029b400da1a5ac023fa315483234ec2fa08c4a68fb04ac2aeb081e28ddac82b5de0b0e00300a75a02aa7ea5882461a0668240e1a89a0336d7295049a3a8a2804ec333100da8ecd86014f0dc0e1360023748129bff47011a8c33d40700606c70a197f0ba0c72906d48021d765d6101ee6e68038363cfd89f19e99b40a40cae320910575b7013783c9b826389b3b800821a84a2902009e402d963937817d94cc08732c7b08e13790887c08ae75b2681d3824b0009ade934607a6d3c9c24c2258508556ba874c0e0dc399c28d61f60204c103e8304d6c035c0011905e620724e0858010e85a04096736888011395995603d6ab6ea0c8f44a4a02122e63c8332c10070196e01535029d7e4020029c2e1e402e21611202d0e824600128545e814c3ec32432f49c0f2093637185028a7e82680043fd6ac0582032dc074e406b20c8746a1e81d0a5b99808d1bcc8c05ea2ff040a751e991824f1e02302a9001e38076e8f26103ed0e5420589127bcc10acb0c6407b4ce89401e68204e06458b46a41304470fe086cb3c4d00d956f7a02509cc1542c3d52d28167aea47902457bcba864220d3e012c8aa13e11d70945503546e6b90206a717680d1d1755219466d0691059071a58109bec57c24c1dec28275ed689004570cb0401e0a3295491f11d0c200a50941f0465418b88041149d044a89e6290129d03d1e1c5200707009baeeb4431f8aab34036b040ae025a7ec3100e7c0f17008a02f65a06a4b165302db79e27023e18b61409046164e05d6ef101126b6593881c0b7623832cc8b890375a33ea303992a5520817899d1409e873630103f03539
private def patch56 := 0x56a7280e09ecc3d9f03978e03e0422cda50402aa7213a038aacb9c05641f2e7005f47399426c65c30e13653153004178380981dcc4e0840d9d0a6cc0826b3adb0ae369392813ecb11002762601f01440cf34e03e50b3a80127cac3e4258d5cf1a395a4a6be039c88c6982bd0982c40379097620868e1e01038e846d081ab932dd012e0b6d3a0946dec46090a9840e867f2d83a40d8218b142a5a5d5c301ff9466a025d24891c09c24a0a027fc55f1e054e38c2b005e32fd3c34b914216081e54b1100cd01fde01644723f0144118af402b12259f05541ce7482ac80c348140d4422408c6e0927034d800f705b6c027181558818ae00bf13a3b096e31bd1820c94fbf806063939603112842f03607d1010444bcab7005c9ecd861a7446d5302528f0960033099ec002be3040801b12415604571676a02642607780726449c006150f527052739c5f865f2ef38013f935928189ee189202c2303b5828191e7442cb5c1d100952c20ea052338e3a005f10ae781458013321092e76e505094405702900e655814c88295213fd1e852247a0994c866c2aa16c103dc9292014c55b9400429140581bb1dfc5c02f2438be09d48a13f0d2725c27011e4670bc3055c0a7e0078e32e00d1d2e20d81d1923c5010ddaf27202aa03f8e033383837828a9842400ed1ec15c062d04d43032683c49013ec510004dc08f64608129e6800d121c481814236fab4095911e8e16630349501b46e96680c545155409f5845d0187c5ca8601c38a460866497967c133d18870114cb7b1f0b865d33e022806e9ec22a4a46e20670b0ab600d68b60d8229a567f813c48d87c003f148b10cc0110d6020e3234bc00e0cceb607a4df43403f9614d804afc1869000921da34202cbcaf9010083cc50177be81c0137021876298e5a00d039e6b8b181d68f4ae0123037b84183409e63036203d6f06511d61fc0994bbe3805800a71503906dc7b88b288fd1812350c0c016f29568103c543d2d8199baa120099df714417f67523b
private def patch64 := 0x493919eac14c08eaf2168694b2e00a28face023cb5f2580a54a8ef0347edbecd04f1232b502512a1464124c3135a0378c72b0
private def patch72 := 0x66b1320c0ca57723186cd8313341604e799c0b3638817248c4a5630055ce609814997d8ee1b06704a504de6d6508ceecd12781610cf92218f8f4c8e0ab395a19810d4987341468fec2e03786dbc109328a145819dc3e7e455e8a39900a4c7cde30d722268a0088c6c91c1534f926e0ad84ad0705683245e06bc81d01021ca284de04b6f0adc0a5e003d682ba08e01813815f36219dabc8fe14737347500a64b701c14cd1c1d419ba0b26e0caa68e7d826f2ff2a4234935f1a0942bf1b9012490cd5017f330bdc0ec928e0e03fa1c7a20cde1132506648fd964335c14498090ac11c0086891ea502860ef74c717886580014827ba802967cd2f01df3f700432580ed1409ec8896a00e684d27012bc0b8d820ddbce0203ecfba7813fc77e4e81944320b010e1c603800231a5a2011a84b1e069194d3dc14d42d8d804a6037800c892e138060f0b0b7812f926382119270f88150f2acb0028404c67c204e3ca62023f20016028355f9201fb38b57034944087822d8037860a8288e448a7b9ed1e453a4d3acc08b4c793401ea8c224805f4377840021ccd7e014406b850cb64d09c80c3c6229c007c01f08195ea48e0047b5ca8802212d973c06a1c655e07eae2c9e04d04922281c636782c26620740c08807366f0cc31d2ec819d16dc6c1191850dc16128330e01877254e82432cb0b009721a08e106d1450b022c848a081cbb924f43358ad1c20990674fa033a742ca822f2cc0642508326b808a4a51750c025fec48a609b81740d41da9b610f30f44901c23b59a85f8a0197c03de102a817d8cfc9e01f683c10015480ac80064a10818183cb115803eb65642058239067031383cc34103678f3004b50d87e0968b129900778c3e52096e104c8
private def patch80 := 0x2a22845a4070e6e8f00a2ec2d1c04008782c8658b984c41668201d008f6c926603a788acd02b29b769010da0b90a0a5ea499f0d1d5d2a88488ce330014ecd443004dd1ea1e099a9be0a006bcde45c05727093c18fa42b0d1b2690ea902383e911c219a60b7a04aceff0d01ba9b05d80d0301e1c015e6d2700a746521a05942305b00234e32e408e6473f60502a878a0d8c0c49b8620c0a184079e5eaf00926e717a01259bc66801340cbc40b2a09d3004773245002ed94a3100ad47d944294a25ce6182853343014e3dde400decd7010040a4d436036d2c1bc08e99450402bc1385b412e1cc0d200cc723d00b6f45fb406b0a3f3802f961c9e219f2ce4c501569b80904f84997b00d0a0d4961b1406d240191707a30041181f5414107ecfc07f10a50d03203c3c58229316a28011e37cdc297ce2c8603a64c1a282a39b37700854d877c008f3789703e58648882c31800c40a9d16f302432b6382147779c698030c908b01275c62c817d70d4c50d295b0608457cdd1a400a5fc5f4042b2f919155a47e790047290ea415b50606204a32f85500b69b809851d0bbf14049a6c8700adc4cd7b056c1c0ca82c704d2a031a5d930c141530cd104ef6647e061d898cb022aca47a80b14450190af68dade0236b69828363c2f018080aaeaf002dc93e2d004ec9c8080df2331941773079b604b11076a02968678d80dd8856fc07162737a056243a53812a400afc0a9a512060a9c9291000ab035ec0578bb8b500a41f3590160f155e5013599c7102c48b219404e264a3407ff070e508b85f5c1809dbfaba005ad0e76a09febd5480b978b049826a2bb848046ccaf900796b7afb0b968aa638028135f4411a42ce1007dd0ac57032e8d4b30257123b1c2c78faefa00550aeb8145f6cb0902134041f80b112eefc02332062a05411b0fc013a92dec8127dbe29411d70b6b11d3d5182005d843b4a8147078c7c09f0c38ff0ab08393b09f027ac4c35e49e19c06d10f5af006a970c181bab3abc01540ce3220a22bb4501568090bd06bf10f1a014c94f1080ace7706d0a61311d6048d42aab809564635219fec20ad0243904ea017a2d4d3072f01ed7607347db50023b125dd81eca0dcc02f261c0e8054c28bab1a7a94a6806073f951c09292b720068ebe3221c4a738e5810e4976680d722b2980823030550d761828484aa047f3024be650e606a90e5c602f7379c484c3ca567434018303a00da157d00ce5614aa02aa16f61c345c36c8207131251a0a8561ba6002a351d581269ca08a06611954a056e334070007b2cd9c34495ea500afa2cc24044a7b45a8552062ea4355cfa1d20ac82d96901118ed1702ba14e0f8489d7aec60272d1f540013681ae01134b20a835b457a601a34af0d00578094650038cbf49801a010f9a15ccbc33e05603029185b20adde002420bd7c009d2f13a0988623b3059fc5060033a8db4ae0aea3acb604d26529a81d1300bc00caa3a8881ae817cec04ce68a5c047ccaa63432ad86bc206331e08803385c39480c64b642c43c044f920a908e04900f18df1a022b39b65015dc490ee3376b2f7904d26627c81f3c1c09427ca43b8e055084b8601bd920de020cbb574823ce3846005f2f429e04f55f8678197c6f1b80fe9f431208150105f02fc31fc2801bc7b870478ddf5ea072f108ad0a0d8d106064f328724526d6c454160414b8f0a7693c02006eca06980da0deebe072f049b303a84bd9281fbc0b27000e9c8e4e15432055105582c89c007fb46d380d70206ea09d0c449500d863db08153c9207c53708acf00ae60e848082a8873c82a803e6480a0a16c9801f72859204b46bc1b0243b921bc2e460c3422ab02a567099796c410464cbf2000c28bc6fe0598c832519b0447ce829418375813a95933c04631c9d4056527e5202213d107446c24537418fae3cf002e78d6a7011648465c2ac82bf360270a7f8614394956802aa1ce160237e58a4e13dcfeab1038e87e3d828e21f668112c6bdf80506f66b0030c8aabb0646b5d59c32bdad10802652e07402149446400332afe102ff9655860a908082e00878594782b60430440c4a2ea78030d066980c007fa02016dbf19c832e47d52e0ac2470bf00ad928d800c9c598c021aa5b1ae1643075fc0d5f13a8485598d5e540211c3e440a08765f601e5918c2024d29e8f801a25c8d20a967746a037d868900481c9a628147124a9c10452dca202bf68586824a21fa0c01aa5c0d612ae2f7b90c137c86b803a14eee008164ba4817d8c629a04f75ba1500e9ca8028069a5608a0a4e7159a03af7b2f804714787d801da5b0f812bf2c05004fe5960e02a996b3700f0054e8410eb2a92902a4908408093c62884043a590e6356ea7f5105155220d0c60c8474404060f52205651e8eb0150936af06a898a29000f073f740880f0826022c429c48232390454041a551fc0aac540ab032e8b61d82932274a40b5e0946603c9189f80c916d45a0061c06ab80054f674a03a079799094a8defc826022c8ec513054de0097ccb0c3052f224d982643240203540ad1ca0a3c119ee04b64a71a069c9fa33073218b9b623692159602c08f40d0499c955d414d4d92a200a32c83400df924c78411cb20a014a92205e20692c46e0170371d182af0a41181265ac99013671fda80bd96115381c0c322d008580a74c1abe0440b15492868f01b9b8f9f00d21b6d64004b2a4f8020a0f9d3029e9ec13411cd923c00a2a4b9e70b758721202a815c2644c457ee1a068d11cd102b81b1c502910db74010d045df611ee1d7b504fb3a4f6028b0007d00aac15f1c05371d5080168493c50076cac1140d0902694024f16e1c0142904d702ac0d51c814dcbe2a20224ca7450a0c4c7bb05c29a6d000d2c7f6c40a08026160022952688120c488002aca33a7609a8a19c314ba1fb3e024b35037c0b69b6db20a9a0e11805134d45802a805c3e407464d12028b2e4cde047416d6285a2aaac6407b5d0dd00836d4e1c1ac37b73c826319f94408e6468c4030e6ef9c02340edce82aa0372fc0d421ca062a743516f01943efc9821a3ab46c124d0a4dc0572c731203c78027000f046872821ba4fa3006e8b6eef036d824c282a490e3c801de5480401812a00a0134027d79158ba6ad00391c2e1c050c50f8901497bd6082aa0a707c10185861e163f1448b09ee7a75c06020e3c384759f7d3c054d1c8b1052e4043488e0c4588402c25292209cc58e24024a90a44825c0059ec547d09a0c0a208216a14e1418f780cc3d4b000a3a312ba20d1294740aa7223c1819abfe7c464e40d75826ec4f748008d924aa0118b8cb9454cced04405d0b871a04606d8a180e947562c01d2518c60220f36cd02ce8be73815e1bedb808405473402a9258ea0d1f3fa820069065eb0207a40b2e08d4de82408641a5d5849d32fcd0307957d1c14ed0a60d00ff359cd80f448e0f00b45b1da80a8a0e0ea0286427b48608bbd3f00f747f632128d2686301e58d8ca000d46a77054fcb101c0a527c01c037683e6a81f03ad6e40b219d5e00a7854cbd037838b99007149d15c05fe22c34044cdcef100ad93c1e8511c586dc0a9e3397808bae04681b7282c93081a06bea811cd5cc4401a921d5f0c4e57129029307f6240c8dae5680828c1a5305460c43f85e7b379a02cc1ea452019617ba7047565ac002991693b430b52ed3e0928af9e0009892a73815b43a69813f93890005ff01dee0a6d6eb6e02a2884060532963a440a3a70d240163924458005c7b638311db62bc024aff28c10fc92e17818c09ed84001a4c830099aa457a03c37a4b6023b01eaa81084a95c209b66ddfc04435812705cec0137402a862746083cbaa56049456eed820c06cbc414fc5e8d40a445953c0cb75a2a5813a46a2d012b98587614191798d04ea50c6c01e33dd48014fc308a41a0a235cf044271a2389df3a07900e02088c60705034b303d77aa7d01942a2c300935516860195234dd002e8671b80272a9d8014e84814020167c789053c1141f0678a225a0265a3f21a15163537a0bc77d02482871ff3ac13513b2ca0643071671c1376033829c8bf1180a8090ee41872496cb08d491e3f04fdbf09c02bca1da24065b0c80402e988475821d3546540d05feb440398d130b04496fa210682a282ac52bd7c8da1a0a3b5b301c18fc56822ab643a00ca610a540530fda2e03e36392a02050b4bb414b48b96c06ab054f005330ae57064d9c0920457225bc60a462013c0cee4c65c08532add600c0e1e052002c90375038e7fe4185840b6d64080e322800a2c4ad54091a90e42823eb1255027f23a12c0159210ef0c935cab6815ea58ce82f35bc3f214d1170ee023b87adc066713984c2fc09b5e408dec497b01e28c4ac02970f206c03b855f2e002921ca30092908668036234dd0071a35a520974845e704fd4580a02940fc2b0095a3182a09ec61d95029f0ffb70162c1371028dd965fc027f20460020981d15800548526411316fc02099ea3102134782a6b80004348600c3e1618e03f439383052a1684a82551cc8782f899a45809e05f1a504c955e0a02618a58a000a92a6d40235161ac050e3a43104dc47611442de3c23408a66b28f01178f8688045c626447145af0cc0374fc66301bc8e83202572bb4ac0e99b84360a2064cde083f9005400ffc653a00cf20b17e06030c05c102b1d9c884ef46938813c0ae342027d17d7c0c246fe6e02801dd3a413f50192c0069111e514076aadf80d7c73038415a400bc05871045210c14bdb1014d97bd70345cb889e05ed0b8a2141e71040067b98e5982e08bc62c1742f902908d08fa0a01a437795812dd5b978077872eed02f17990e80bfc7323806063914a13b90f9b50d142b26005b34011740b6cb1e9c0714ee1ac0bfd6c2d68049c7c10413fce61c409d06f577034c8144e00d846b2f8278a3482007e2e0973025b6ed5b060ab0d80c0f1576ce403c6eb29f0c4b6749d01ee9c4b602bea1586a00c673b7a04f442605851bc5b12011a07050c0944a756b00d18caa901bf90bc7000de014aa05e70258202e26f142028f87c0c4342cba98a16a1018590372754ee808744d6a012b15d9a2090ec14280c281ed5c82090d5b2c2a897c5e00a263f0d103457f88981924161542e74dedee17760370109e2559990167127d3c03b5a95e805890a5160506014a400d4c672180d290261602b217383012682512803c1dedc4224e38160062905c830d170d03c8926c2c62c12157c11408b0ce00502048ac6282441ed86c1081b985c0a1c05cf315121f00f004c355bbc13d8e396a04d297b3114d63dcae81ba3db47c008a351d419e479c3f048a5aa8886660587a007f87c6e01212c970709f1225b80214a66958267e2c2260740eb96a0d0f16858801b4158801378e829a2677004a1220e854d4827805c60400562632206fcef578051205c2702740e16340e15ee8c00944af4270b91712ea816f3ec6fc128132b0a08b0a55f3050526458864eac40c40a721996a088eba9b004e836292845746241808712b676005519cd803cf3396a803f8d8e000b7a0e1ba1a1e1506509bc8b81d82609007980b8d4edf0049d1185e024c5698a017037c9a412c5401e81034f4a7902b233fa0028701702c097a10b00089c9be17036a6533381ceba55c0065a1fafa06fef2d1c04fd22e7b0089c6506811159b9480249149400b1b095998009c55520320c7ec8808be8f21904d21aadb8929314b842bb4d265a09d475409034b758e7810dc4920801d92de9a089279258034c38983809730cc1c333c8f358005ccaefb04f328e7e00571f8d8013d4be116263101421047240b098030c2b75010a1a0a1a09bc6294604c04b8268405c6402c1354e227c084cd4c6400c039db280ca45716c0f8c0e5a8058cafaea00e08c207811338fa2424922628407447eed003614996d05da96db7c10f4cece4115f1610314360e14a015fc1d2e02b0d3261601151843c0a688588301cd0a8be40da1ee8360a042c41d0c870fb1c82491078801370d3248071cc1e5b01c159d898215921a480410356ec19e459c8f0b363e38082103036b82199af5a807a8b1e4f04cf040d60482c405c00c2e0189c026315ca60158131b8824d2a407c2afc92e7a0281160171a8085a0306572741a00a4924636003b1156209366ab690066a68d00133c50b4018f432a3e0cc33aaaa81e433978401da0740004a90498200f63e3ac01f737b17c2e31e087429f81605602b48267b818a226bf0054a2a00e19a44557e042d3993502552751100148eceba1750e90ed0b0f69b320492944da40a29dd4480930a6c4614a92baea84a545310433bca80002850a720604f12404b0174c07250070e238f802ac78f54045a60221814dbdc76803f21baf4129b10534011384ed7015838e92801061a320092c64de503360198d004dc1c7500f94a4d7002b3128d808fd66372821bb28228095e1691411ccbe304030a7f23380824464702f4da8b1e035c98f2f02b57d4cc02728d74581340dc9f60814d190a104187aae8db82df9e813cc3e11407a6e08b50ad38160401fb3690a03330c1a88087cb4194041f67e3701f835848812141ac441178c3af701dd878578569bf352011cd6591c032cfedf501f67871e8595137c4432a12f86005e0c9a88045d5c8670d7ebf52f80a3a0e09407ee1e2b004292b93b808d8a2da401e04e6d80772e38d30207824c60054a61ce012503fc061086a232d041c67c040212b2e2cc44d22588807a805ec714c419ac801fc3017242118d8eb419c850865029c73f1681e932a714134cd395c18aea15ad12f476ce600d744006c20351c68209785b57604e81d04d8225b0108012f5090aa19148998d001189c01812c33ea940f3473d88066489ae20c2f1c13c004c8dcd9c204dcd51409109e11103144c56d000744c18c49e5d246006a68cece01fb7791c8a5b04c6bc3310573021850bdd6204a7338ca84c2c2e4f801a1f44460193128180ccb218a7016dbfd0a812f005b34189634657025d83c3e81eeb6e0dc12504f3e009d01a017013e882500dc5262a7011396f9ee062c64f05084316bb28475be886404cdce4f426caef48103b3716470414ba49e403e2228ce105b061b402c81459600e343037c131c3ead429ba170f40bf62054f0a3fa196740a6a05156038d0c0cf091a4379e812025ec3c0a54f163606f8e90ef01de83ca0025f9e2190073e1814804ace9e2d01fe68b5401ba3ab31c0bd5e92aa16aabb66703316b70a04dda94c34083205ad210d510c2a2acd6b9280075a81c8010d1353cc2406ed62f00a7219ae04c1c370a00905f237c056500040025c82c29054cc042940af852e5011db029bd11230f9ae0980235b8c32550aa7817bad390e04a02c2cd8108b15b00094dfa2fc03c25834404d50de72025d1d80cc0f513fc8e0852a99b600488785611ccac49300fb94dc2e119d0f4140123179ac80b4c35180287c1d68a0738c1a0d00087233e80122c1c1802b21d148069893ab604ba0d0b480e13f56f009881ce7225b2fb45a0910761290428c1b600130c5ea700998350f9086e8763c026614a1f00d7c0fddc05b6fb02c04a83ac870162bf21e4425cd6692037c5f34101ea83c6e00304333b8073a111aa071ee1cee0ccb198770085c361580c91d62c0067cab28f01fa6dd3b08e6c1d3e4065e16098030cb8ae7149746a25818b3d01ec0f59a919408daa00f604345e046824f9a8560326859b6809a82184b03746f6b38426333b1006d9bdce8023ec6ece1b207924c01f4b3c3700ecda9a9c1071031a002394bd8081793c156433381e98a002f0d098005585e72026191239c13404c8de098c4dc910caa34c8a025e915440085e0a15c06822d6f20c7d494828057b37af005620f2481154e726209e858373023c22257007358fd6c00d10299a116c5238301cc99aac024c9d3c96081ab558204b62e06e01e5b3f4b8013a19086149aff50b00a18488c0008c310a80ec1af1f8070494a8600576595f86619121f826aa0d99202e50941700358488402630a326410458606a0838bb8f003b56c44784b5b49a70239a158a009765404603e93a9300150bec2280dbcef564164eea51c02a079ab505f03065d4677cf764000d4fa1dd048c43655025d13d2240ad9f3048047eff4ea016282891047689dd300049fc36814470281211028485b861801a9146aa585d04082893df204b13041589f51d696800aa1504e10e4c1ecf02180719a8070275c3433004d142266673acf081a7671a0222ab80e000860e22e049affc440a915db4e01c137e2900ea0d5d2c13310114d14ad2d26100f0c0248c09b1f81ae0404663250c84124db81cc3554dc0fbca7cdc11bf0355103d76508502101938b841ce1117809760a4c202f37768702570bb46c0cb5c32ec150afa8b102be70af4043ec241b407cdde3d40204ce6a4044d0250a025b10b1d00914cfe2c28a0575f301998284302558d44386e0c1bd82080c29e61141c2e519821728c58c23d20b9d808c2795920017816a700a541a1342b5de70a800522034601ec80665013ba12bcc0786011c602e0f75bd
private def patch88 := 0x1bbb7bb9813f9613de0623270a403547cd4685e1a5ccf8063612d9004df2cd2603fa86423021b3a384c5634928b6125d36883008997ecf02c98180a814916821e03b920223153108f1b02b69ec2fc15552e0ba172d0d9a0024b96e6305b6941dec76146a86c14b8e8b0502bd8f8c205bcc26720338d783100ae65301501e76e596821c885c6005f9a7e8a229a17bc100b197852825c34934c4a5a3732e076e8eb2005600228480e0cab178065a4bade0041285710c094557901c84351880e22162360a768488101a495247021b30398c13c944b1818763eaf7055725e4304fec924600c921ab0c09bc7022515362f8a6029f8185a81238515581aa61c4b11398840300273a4270c122182b7a0499204a60928938501572c0f808048d8368c0a940283a00418e2e109f6bb95e8050244a7a099a01e4e025d8ee0705cbc082ac4656263e8030b2380d009a3c5c700f946d55014dc551d006d50742f03ef06f8300b7c2d8c054d81f17214011d80500db8b8dd8142baaa405374483fc03b813f8702c45378d020435e6bc510592b4415a30e49704735e6b3018bb33a984b09e0480101449b8303027c8e18228900a30080e1f2da0a0461828004f1cbc0094cc195c4121cefc2808bac887108f88cc16819bbfd0404eb4ecdaa016b1098d0842854e7066a81168c07917260608f2b4c7e0449500ef05ad3d30fc10a160ba62269130220480388f400c3c421cc0d694c54815aafe8b402ca71512893a3b58380872032f608e09c555021684258015285fcb80f195dc38178cd941d0ac67d24e0092c1f4b8211db55281800c6ce000a157b7d000daacc0411685ac26040f01906034e4e54481e2ab57e80ad985cde0438ef5ce
private def patch96 := 0x67c23b4361aec1f407054d3f66a01cebf37500a9defcd8184e756a9
private def patch104 := 0x95e7bac7010e721a6020442e314155125a9a090af4462048179a4c02c28224d002e26e04a12473313602750a7df06223fa0c00f06258b8050d2cc2703f156380011f233e842ec621a10152b1263b020c9764784f8cbe23850bd73d5c126abef7800cd023e802623601d4053251b5e06d51842104325f54a80d647784c071a08562041f2c4ba057b0ea01026ab4104014c8f0b46066e74b6d05542c6ae81973f3954014e5e21803a128559009c6b1a30034c9a6e015b8430681ad03dc380cf04fade04b4c21a3c0c861e3520aae5d4c203a185c3882999ec4d006e240b5603408639503ae84052019ec008301039f087000e52b40404ee598168156c5960012c59616409b47de101d4a2247381de3ba7b800892ef0a04a9200c5009c92c8e8528c7e0b833ac3a43e09a6979b5051c32cae856d4590581391223261a821086608040f7d202998703f84ef1a949202806878d01f48aece827b97f6d82d3e1087a0864dfd080bbc7ae87042747e4501078add9200e6ee6b814fa43a3b00833a3b1c0d66060f8097aa7508040432f6480474770941434b5000033d188ef0a056717580e6c6404006dda9dc80521015d301836797b802f147e04044e339ec058b0b488016a109be893844205811b956354195a6c1e004d302ae10196402028018634070044f0d5420cff2721c817aa33c300e905bde204c10a10b04e422898815741c00c23aa25a2604ef094b009637314688e22a2c640ba07f656077ce3cb90aa85117b00e9c1f5d8329486baa02c6f8628016159b850195bdd3002759e645c05f679f0404206603f007a29ec7812284cc0a116b124330ab77e897862a0e590011e54f0461441068ff096a7692701f5b55040058d0966a048103512014c74d2e0080b7ba3812890e90a24f0aaadd0b9e5e10c0095c311e832491b83a07d8cfc0704394c2e0026804517c25518859811dc5b742026513b94051189dccc0f2194a9e3032acaf8129c659350c5915dd0002b6072920664d51cd
private def patch112 := 0x745d366c037b36cc40c2c7f8c382732ff79028fe1b5440b3c3800f057314cdf06ce0fe19406291c77e29eed44a1055751c4a86078c1d4c08ccaef9409f8b89d00d9c1d22d0e8f23685c058de963e0a74b6831059220a8180c6444ab05540dabc41ace5e9b5100979d9482c78d24ac1620df0c20afa748f5053222b218254bac31035a8c1b420a58a798e0553322f005604b306844c21fd6c00e7112b602d99583c82223d869821e53af6e407ea2fb20cf26a62b827da6c8bc30d9a6d04088c7331905941ec5e827231e69834319481412eb3746f02212efe306552fb9042f4a239d606d0f868510549be6882898029d04e6a08430023937c650bdd8884c802448f8d801aa4ec2a399078ea3010d223ed01c1c5d52816484418e0748f825703788e25500d24858b802d90678a061103a7c0d9507a2d8221c002380aca551ca0477314481061998b3808d81ff7023fa0d5b20371285e105232a5218218a3fc18205592ef8009f1b2720278391d78274b1c5fc1069b84e007c6abf0e035b8012e0270b3259416341c1d41b141ed0404d56ba8002932d23e803196a72c16c914d9c0074954f3058fc8d2a41155f6924194edf5641ae793e14805432bdd846225637c17ec05753050336b2d09d1c5c0dc0a222c4741a06c90030b408f87b06861b89280f910ce6c0436ef70a052755ca48123c0dae0107203a4a059d24d470cbc6fc6d01bbc0d8a833a575b800259350c4002285b5f822d235b940b744675404a1239ca051d5da00064427fa8800fc767ae2570fa6bb058314883017f320ccc0dbe3709402a32c9a50469716ea0d67ba3bc40e4a222da07f4e7a4c093b861580057c9b7f00012374bc14c90b28303e93bd9c861a3ff0f88c3240a4e19d049a8b04a54df4202b58e25e40dde2ea1406df1a85005890362a02872de4c02ff1695c8012ec2f7c05811786e08024cb468354104a98093ce5cbc0a2b93ec4014aca23cc3608701562a06c14d302006db9c807647b8e443866797c0b0441c300c805294a829a2a41101584b62d20a7a23a020d850b40780f6204eb012aca658419da6a26704557a08701c145d19c2e8c80ece01653210f03648a4b0005fc649807588a1ad8094cc3a020c4244b7702be0c137824016e70c0882fa8880ad23dfc6029a09d838342d62aaa0b041685b057f1d823803f4c150006b94072e010920e2204fd5f285003c4ce21c023a48402011a9b3a502529507e021c3eb3182e28c36c809584c2bf049773201063b27fa800e32299221958bb2141b6b8be5c862f3478a00869ff57806746a3790831363e0859b47514c4cbd6ce6a095c71ea301f64c7ca824b303874035a55b3a10ba847b404527849c015a49042449be529460a66a2c6e0881155e680434ba540110dc73ca0ad254d0604727700280a24b84d84a983674e0a3aafc6409a797e2409b5147dc026a24a384286efa46d04a86f83f8a8aad105c4c0cc770e196cd552704126314c8185c7f03832dd00d0609fe74a2b0bb68740b829da175700f45ecbf423431f9ff035b405ae810dcb01d85199d2a9008b4f20650c0e7131582bb87b1f0141491486029d10e770afd8daa609a82c4ca8110d1adb404372754a05195388b8521337cf0147149a3417a409f4b04ba0bd56058733ac2421ca25ce6077f0793b03f37b8da8295a723f049c8e3732192cdb14404457a65205e43d18182826551a809648127d015a97a2482b51491b011688adea05f81438f055e3660e05e2321b0030c1f20840551228fa03c7804c6810b07bed00da92568427e4f01ea0b198d2828086cbf05854f12488039a219a8b04d34691c069128a3180f161294446cf1113505671d873822689ac0014b86e3d40a6e139da056201a97829fa27338134c4850c19fcb941503408b87282850438e002a25f11219b019e80042354d5f0186c7222411b5574ee0a62970af016d9701502a09d2524279e393dc163c5a379056e10e0f82872725c82ace3aaba091cdf0e502f48f22304972c1df00572599b40a947b4c50a4c918a8826c83c9f00cba13bc611c52b53e0801603b4816ac801d806602cf7402bac6758018d8334c0595c0d86410c9ae43c08e8e252603478b61701ef41217c071a33c120a504f9d901a5073dc05b0939d94089e500fc07510b86b0d5b2f20e00f4c9c48c03ba4faee0640d16ed04bb648a0026e18795402c0e6f5a046d2707b0b768882405f73fe35c03b8c076606611156a04c859edb021e3ca130359c14008044c59fa105175086b0000c4299c03e5ce61e387abfe6305421b4c604dc47c72001f60ad441550b5f4205284bc0e820e3df214059deadb40824ea5bd0ae37954901e3a07c701580189963aae2e91609de8b70700dd4359740239a9e76094aa622800f88eafb82a39cf2700c65fec60002e67baf053016ae08481cb20380dc614ab41a1aa68af01d98fed3090e02eea0027a0f52407ccff0d7137e73d3501720d0e140afa2935604d922c99055130804057846d09802023343008e0516c90bc180a978698a2c05814354718404f899b69055f11a1c02ad1160481251ad9de168c8d74205001bb10827107e958007e579380aa84ec930d124c08e02a01dd1280a089df2006f2e0a83041428d838e1eb7f6ac0ba0d46e4056d1dc9d00b114ddb0128b7ebd41489002a0065abf30314824c13505e63ec5b403e6560b219c26a62d11a98931780e7c9f07012b99f8a60046b2f6e044c726a0864233964015683a11213ac433a60357878788e7a8168c431a52ad0e04126839604fa56c3106732097e413716da1a06b8f3e3501a59367204b30d0eb81219114f63aae118a40bed6034a00d7c9c2d00ce9cc51622ef278d9027c5cd9c8898395c0824725380c0aa8100bb0d1d49a41810531acd40dd4496a80771030c504db3c50c8152426848264a4f8de06d44ab52135d83cb981c63f76a42eac5d67a0a16a082d18c5357d18045c62824152c871aa157e6637704336112402603122b02ad90becc03f122d06007440fcb8181a6ccfc1049c439e1a28731920b9a7032f0566c6a18403ba2fc0e077502c68085f9485d8626b9a31c130d6fab810412988105530a409829f1a01ec0c56063e20a72710080254896ed8260b0b298028caaf500423072520a5e8fa6481ad4235201009ed07e144adfef0001e7856e82a413916414fc1027c09faa505004d25a29092191aab60344c5e3ac04e71b13700ec89f108179c07838148835b600587079ff049569424001dbeeac40fe900dd608e0066bf14881db5200fa1a7e3c34651c1280928b2de7090192891868c2410d80fbd9fc9c03692505b054b0e04b013447241005a21dc6c00f69f379044772c630135c337f02a9e368720918a062e0c846ae4e026f1fa7b82fc5ec1c21618daab803445a17e81dabc771022043d75607f0ac6a90d0b20aea81688c1de0020d78ea40a323b1b1021262995826a2c643c0f343fe481553190ea00a267798023dab188014c870aa20725050a300b393c258475c617ac4d92158f41688fb9f102b06997581df8aeca41510820e2108d2781d1124920890220b725d00ea20392c032c44f9d050949c6384d247a5a0347899b1019ea9654401fe8730800d04517cc33d94784c0a4c67d21053432e3904ec3c9ad025d86bf40102c7d390036c6eb3b095138fae80c4a23900077428f280b1b7ab1a01b3c24218206608cf213cc2b79702a08bc8185382b4cf40909c25b207ba697021c803774081e039e7cc1438cdb0e236d2302b00dd6919105f838477c3371472860a5e6804c0b0a86c9d84ada94d9402820e4ca37be4130f092b92802807d298d9c05f2439fa09e4a1c60145c5df0184cdc8a29c12017738208cccc18f03ac7bcb70456c348ec025d0471016ed05ca6013a84528004427adc0129472ce01a58630aa027c8d61d0457b41c8c08046d72007f0722e70acf8ac0902351fe9f82d12170520a4c55d2105183b27a82779fc664142436b84699e929b4129f8b27a8405c940141371578aa03d51e4f30c8667a2f812b2c6cd00cdcb2e90275624f26017b8c4d489b2b95914b184f9d0a29e8889530d1d39a4182043b80280b7ce16a8057d13cdc02e0814f0067d2531d00fb1dfa0205a91110504a062221829302a4f812cd761460924c50f2021a323bd803f89fe7004b1436c2097a1ee4411ef8e86800b1884e5810a4795a8153514107013490e39804647f4a414a0b382c1518a4b35037a7b4d200b44841600385066fa10ad224b400526cb818129c5254c25cc7a72229f62f5c20245263bd00ccc159000b9a1ba22095c889fa01ed8ea3802532cc5440bd1e2c7c1a262c17002416a9730105360ba0333cf2baa179cb6a8d049b60c470220068b0414b82f91838bec6d8a037145f8306899904000116411b818ee5a67c049e6041a82970870302ec5d8b4813351c90505240948300762a0d54014a4291e07041f72b044e636d58270a7715033f9009c6005c3ff9305271c85001972b2bc83428bda7202f0c9b16030d85e120403c218dc0a0d6962e021aebabf0316197a68564c44114110db70020920c308b133e57773027c1b956810812f50630810464e02fc86602813e45609c0dc5fd9cc255312c3e03917e41e822804cab00a0a28190265f060e90d2322a268a0f1d2ac40864666fa04d90ed790cb338f04067f90162c0cd9d943a183cba22a030020fa706851cb1e40f45e402409405963d01c26797f027a04f6dc00c5d857801f5189760b28171a20237335160454a3c0fc09a6a1c0e013a7495f821b2a78f411fc80ce431ad1758c02dc4019d027289b7580079316c207fa1bee4023b826fe00d8c7017006e1f8cb2098ca7c29052209a460261a3c628441e3723806b65932602c88780d81a340f024255c46f12025f1717504114454e00aac6e3ac12657592811f11d8ad103577b54825ca0273011c19118c274e806e903c675ea2068594143c7440ab98a174289ae2050436c548232b224302e1de0b180778aca9a04095053b85c98e5c50085e202f805d0eba4304eb44a3d011a9a2d8c04a2369d6177af24040c8f532ce0275a230b812b95f816061afed84040171a71028a1241c42e51e12c2352e74f4a0c671494185b03d4614420e173f80a12564da04d94ae13064b2dc33014644e0ee0439059eb03ad748c401862f1b38073a014520660ff92b04d81ece705fcb933000ff5c49f0042b150d00b362039884e1b95ab400f63815807204330c04f428eab80f9bd797000c1ddd3c08ccac9ca01ae14fbd85e93af28c044232a021724f6c2c011c8ce72825e86281c07a1b4d9223571395200988ca8981aabd16200e39e5a3e04cf1182e11fc88ca181d3ad9a08135523888053aff9ca04bf478a8865091189012c0f738a00451852501a07dd220a230dea4c0b61bc4ea113b1b40f0a170ebb685b13e836001a0a6ef616e450f0f293d8ce0c884dc257dc0680d8ece02511455d094b8c269805abe19a031f0e8c5409f268c540058898c281aabf319002a627ae82a1e1604104fe1d08c02462db2280cb0f7e22137efea25038e7a645857941630451619406809c24118e042b658b6006445d45c140016a32043472355038323d83825e2663640f59cf17003dcf7a42043e6843a89fdb117c411159919208baa65d8038e7a02c81a11aac4434140e9a60632ee5e804c1150f102081b8a6c4a121a0ec064cdca4404b93d8c88035225d640c7dfe9b00460fe5f70c2123551028383e1880cb9984fa02df13d1c00fa8c22f867912345c06de2128a24c8c6ad600de1bbbc016e2d3b68068a2b0d026a6b26ad04bd4c407816c3ee6702a5a09ac0074cee87603d272e60018dafcaa40c61c744608f89fd9d0b75794828154bfa68012ec873aa12788a35002d28341e01a7be90c00031fb46e14584435c04c606ee4824b89e87c2b212d61601dc05f7713fb6d27e862db0238005f9df4e00058fce3900c18b65a125183b82c02822e13a03524df6604b8434a1027d8ec1cc0af9ebbb804ed051660aad01ba38174a52c041394dc01409563a5f0025881cc9924d88784813d88594a130a913410b967725285e8b9403c12f47db8838e4b9448030d7f26c051bc3a1741398d081007a8e2cb303ae66503867a0bc3500c51b1c96019064765001e886ae027b08b31427f2013b6067cdda160c9354a228077c1f7381398b11be28e8b3cd904eb15c8c812e98cd1032b0e8b3404a89cf170ba076226012f42246406a5bed44200f031fd01a646d9f0116bde834323c45436008f079d3044c5dca0002a150da806a21d2601740b3e6802068784b81622b3b8801c0cf6c4086ecac2e0ced2703c84452a3ca404ae06bd4153a647340c8e2f6fc01fc2d582c52e51f04e079e1aad003fb608e800e3c3f3380b460418009e809c870a266875b027a09711c13c850120123510135135809185040cb22bb801585b6dc158cc82a003c61ab6804f5c3a2d02e29c9ad20640fb4010a46203a68e6b88957812641ac000122fb22a0adf80064012f9e9cc01338b4a8009981e984083977537867904b0ac0d09ed12609ce208fd022885c5d88a7bf682013b42a16c045af3e162b457aa5b02528c4778108cdd4d003e6f263004941a6fd800ab6aae02fc5b284e19b65a0c10ad438b8c024a1a372c08c21683a07f4d38f404d32b089001124dcec0269ec47e08c00ea48017707db1026d0984b0338c90918043f0b86a04243c92a80a044231812292ea7a11c31247402ce0079782619ef1700aa9e6b9a196e6356904981e6f3026f91e2cc2a543ee76145f0790c026f0f1a1019d1edba411d15b86407d6d490302c48063104fdc2f220056928e5e07badb432047051a9e809c961d6009303b68e0634f885001797e8f80573bf610849b523e1c23f402f52041c0df428144c120a40feda70da1966804cc14e509022825b1cc4680aad1ce0405946071c0169231ac066b959070085dc64c405390283e0b4c6890f063aa894440aad0061c003ae727c01106516a8092344b040df1ba33201e9029c4001261574823815981c0d35df1922528e4e292c3d4ece600d643222805d5d14c6084ac5c7603fb3693c042abe883c2a36031840926908f50cd30688482581ed368025dea45c0928938b8022684032810609fd2401c61f90c174ee280c042744510810605fd2405ca1b01001e0e3e7e00ee84ea7808e243cb42cf94554e087eaf5580b1d36979807b42c4a812bca1adc08aea31620460504aa023426f55813389795803d9084ce03de04b5404833be9040a45bf474070024ade015c7c2ff000943c0380551aa54e08c41662403347845c02509b2550086e0d8dc0586e3a0504d60fc1d00efaffb3803ba13a5e057ab92a803f567c1086269fb7c0134872876061caf29d0a777ea96892180ecec1308b892809623096f00118702d04b305dd4807720d1ec01c65b34c001f858890805c2253810556233c0736e04b204cc22834801342c4340d81cda1c4642f10cc03d72e349089c4293ac218cf4e780584fa0d31035663618c28c36004439039eaa196465cec12137f6b3005d985d202da08a5b80856ad17804d00122b81ef857a70102d8e0da089cb0087019c049a580f21b2cc00ba1eb9ac092812db704265f60201ffb1c37431a930a50084a83612044a5863c06640f419c32650a8060040e466b10a845b94825715748c531c1299601b308124200382cb080d639a91809f1335d2087cb446004a03e22b88182fdb6c47fd166220912898d604af3206301f7b0e5140dc4f2d6405d2e35d00458452ce81f7a0093807c4926700314f75dd004c85c13025483f598279df434209822f8bd02ee764b3814bbec2fc0d4dcf1860842b84f802397b2cd0225aab2f00fb0dfcc205ecf309d00b05fb6a856139c7200021ceca60794d343512d87b02e024d9ec04c2c6873de8024b094221cb00869a822da1f63805d51963219560794c02c97b83600fb40f1b440c20ca52052efb00f00ec84c0a09d3b4e4b00b09deace089c78dcf048b4322100653b889c0bc9daa76080203a6f04a81d89a80954193cc0f594bc0a087c711f6033d6b6e2064c8395f4a752049da0746d74d8120f80a538a328847c00a3df413017eec603301e025d9882271637dc12f05284c08a86a9d400291b7a306550fb4040809fe9e606d8e185114941c8b701e89cb99812c0998bc05de2eefc0a626bf21024f98037006e0eae3e011cf8dcb01858225d01b937b3000addcf35e069ae2cf60b1d7546201ba37f05c12cc4e17a462ccea09
private def patch120 := 0x67aa9c89807a91b77052e0f930e03727c941024ab6c78c24ea7104a0a9ca6860056a054e481e7a4ccf412d9c89a0007b38420027b92ed304231cef3415f8ce156057b2752a02d783f3a0047b7ed342725f6dda124f3545f086f9a26200bb3dcbe402f1cbe6604bf18618043603f8f82173cc604088924728062d02e4b0cb16da4a84c54668dc12bdb016c0541238c704277c85f01fabd46a0077656006145c98b7e02b68fe6b81cb8cbd50138cf744403112a8a204c9584dc8109c9c23c062010f66198cc410604d057acf82ae07a2b04496529ce0ab80900119458a5140096b9fbf013ed4e12e11daf46cc088e8672b00a9c9c15c60f4a274e04952045d047c5aeff828e1945b042364f0a22a824b05d0cfb3ced0023db581e014b08229210e4fee9109cf90c10028c08d65434e86d92e03e42eb910d2f2aa5b81b3b8d9404c0d00e8414d70e5bd022e1e7c2001348e06822be4509464e483b59052d0d26102458cc9d0230d96e380a522549804fd35ca88a878a958c14902398a38f497215051a1c477020ab088203211811a6144d1703404ae4e6bc816bb6da40083a0dbc209969a8a81003890d5000a47010c11849f4e608c4c70c60b1e7eca4024f05489800596865220db1593e04da4221200cb140dac0871d1ce40564daa7b02f03d38c8421b51b642d48c860408aabe10203b77189a80ca82eda81005b20e010271546300378a64a01913e235802cde749e09ce47032011488085066d8754bc4b31f9a68190800a130cdb22a7184fb3d085803922301a03fd0ac54029674d07058e24cb4840a61c9d20888ba48e034467712821a97a9203334aa02a052aa32e204bf31c4906142ff2682ac99bcd20540fb4e2007d71f37008f84ed3c082e098a82718d099f018083c58822f28c03420f60aa4a24e2fb892

private def residues : List ℕ := [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem complete : ∀ r ∈ residues, goal r := by
  simp only [residues, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨of_checked rows0 patch0 (by unfold checked; decide +kernel),
    of_checked rows8 patch8 (by unfold checked; decide +kernel),
    of_checked rows16 patch16 (by unfold checked; decide +kernel),
    of_checked rows24 patch24 (by unfold checked; decide +kernel),
    of_checked rows32 patch32 (by unfold checked; decide +kernel),
    of_checked rows40 patch40 (by unfold checked; decide +kernel),
    of_checked rows48 patch48 (by unfold checked; decide +kernel),
    of_checked rows56 patch56 (by unfold checked; decide +kernel),
    of_checked rows64 patch64 (by unfold checked; decide +kernel),
    of_checked rows72 patch72 (by unfold checked; decide +kernel),
    of_checked rows80 patch80 (by unfold checked; decide +kernel),
    of_checked rows88 patch88 (by unfold checked; decide +kernel),
    of_checked rows96 patch96 (by unfold checked; decide +kernel),
    of_checked rows104 patch104 (by unfold checked; decide +kernel),
    of_checked rows112 patch112 (by unfold checked; decide +kernel),
    of_checked rows120 patch120 (by unfold checked; decide +kernel)⟩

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
