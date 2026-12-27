import OMAReductions.R_oeis_a343411_R1_H2_R1_H1_R1_H1_R2_H1_R1

/-!
For each multiple of eight modulo 128 the bit numbered b certifies the value
590000000 + r - 128b. Combine the two floor terms first, shifting the longer
row by each member of the shorter one. Use row pairs with at least one group of
size 22 or larger. For x divisible by four we use the larger selection
with threshold 9, since each such pair is reused more often.
Then add even cubes and powers of two
with exponent at least seven. The final 9439 tuples are packed in 37-bit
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
  sound : ∀ b, bits.testBit b = true → ∃ j, f j + 128*b = 590000000 + rem

private def mkRow (f : ℕ → ℕ) (r p : ℕ) : Row f where
  rem := r
  bits := tree f 11 r 8 4609375 p
  sound := by
    intro b h
    exact tree_sound h

private def moved (word s r v : ℕ) : ℕ :=
  if (v+s) % 128 = r then word >>> ((v+s) / 128) else 0

private theorem moved_sound {word s r v b : ℕ} (h : (moved word s r v).testBit b = true) :
    ∃ c, word.testBit c = true ∧ ∀ a, a + 128*c = 590000000 + s →
      a + v + 128*b = 590000000 + r := by
  unfold moved at h
  split at h
  · rw [Nat.testBit_shiftRight] at h
    exact ⟨_, h, by omega⟩
  · simp at h

private def joinRows {f : ℕ → ℕ} (g : ℕ → ℕ) (r : ℕ) (a : Row f) (p : ℕ) : ℕ :=
  collect (fun j => moved a.bits a.rem r (g j)) 2048 160 p

private theorem joinRows_sound {f g : ℕ → ℕ} {a : Row f} {r p b : ℕ}
    (h : (joinRows g r a p).testBit b = true) :
    ∃ i j, f i + g j + 128*b = 590000000 + r := by
  obtain ⟨j, hj⟩ := collect_sound h
  obtain ⟨c, hc, add⟩ := moved_sound hj
  obtain ⟨i, hi⟩ := a.sound c hc
  exact ⟨i, j, add _ hi⟩


private def powers : ℕ := 0x5ab49ca307b9ac5a928398a418820
private def pairRep (a : ℕ) : Prop := ∃ y z, Y y + Z z = a
private def sumRep (a : ℕ) : Prop := ∃ x y z, X x + Y y + Z z = a

private structure Strip (P : ℕ → Prop) (r : ℕ) where
  bits : ℕ
  sound : ∀ b, bits.testBit b = true → ∃ a, P a ∧ a + 128*b = 590000000 + r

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
    (h : (gather l).testBit b = true) : ∃ v, P v ∧ v + 128*b = 590000000 + r := by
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
    (he : n + 128*b = 590000000 + r) (h : (regular rows).testBit b = true) : represented n := by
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
  let patches := tree extra 37 r 11 4609375 p
  let mask := 2^3203126 - 1
  (regular rows ||| patches) &&& mask = mask

private def goal (r : ℕ) : Prop := ∀ n : ℕ, 180000000 < n → n ≤ 590000000 →
    n % 8 = 0 → n % 128 = r → represented n

private theorem of_checked {r : ℕ} (rows : List (Strip sumRep r)) (p : ℕ)
    (h : checked rows p) : goal r := by
  intro n lo hi hpos hr
  let b := 4609375 - n/128
  have he : n + 128*b = 590000000 + r := by dsimp [b]; omega
  have hb : b < 3203126 := by unfold b; omega
  have hm : ((2^3203126-1 : ℕ).testBit b) = true := by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact hb
  unfold checked at h
  have hbit := congrArg (fun w : ℕ => w.testBit b) h
  rw [Nat.testBit_and, hm, Bool.and_true, Nat.testBit_or, Bool.or_eq_true] at hbit
  rcases hbit with hit | hit
  · exact regular_sound he hit
  · obtain ⟨j, hval⟩ := tree_sound hit
    change extra j + 128*b = 590000000 + r at hval
    exact ⟨j%1024+1, j/1024%2048+1, j/2097152%2048+1, j/4294967296,
      Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, Nat.add_right_cancel (hval.trans he.symm)⟩

private def rowY0 := mkRow Y 0 0x41f82f03e03c007fefddf7be77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b07600bfd7baef5ceb7d6bacf58eafd5baaf54ea7d4ba8f50e9fd3ba6f4ce97d2ba4f48e8fd1ba2f44e87d0ba0f40e800ff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c800ff1ee3bc738df1ae33c638bf16e2bc5389f12e23c4387f0ee1bc3385f0ae13c2383f06e0bc1381f02e03c03800
private def z0 := 0x257c979011fe33c4f86f07e03bef7aeefdd3b8f6eed7da3b2f62ec017fae759eadd4fa874de95d1fa2741e7dcef9c735e65cc017f2ce53c9b91f20e3bc6b8bf14e23c3b85f08e0bc0b800
private def rowY4 := mkRow Y 4 0x20c401782e05a0b18602b0540a41430804e0981282460808c11021040c001
private def z124 := 0x10b15612c
private def rowZ106 := mkRow Z 106 0x4ab9271ee31c4b87d0ce0dc037d6f4dddba3716dcdadb43656c4d7dae3596af959a9b5069ad29a3b44682cf99db3866acc997b2c652c9f13323640c758d317628c458730b610c15813
private def y22 := 0x4146288508a014
private def rowY32 := mkRow Y 32 0x209c037e6f8de9bc3780ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586b0159aa3526a0d39a634a690d19a2342680cf99e33a670ce01b334664cc19732c654ca193324644c818f31c634c618c016628c498830e618c2984306608c09803
private def z96 := 0xd80f0060
private def rowZ85 := mkRow Z 85 0x94f23e3bc5f88f0be0bc007feff9f3bcf76ee7dc3b6f6aecfd93b0f5eeb7d63aaf52ea013fa7e4ce93d1ba1f40e7bceb9bf34e63cbb95f28e4bc8b9001fe3f8738cf16e27c4386f0ae0fc1380f
private def y43 := 0x40660c81883006
private def rowZ64 := mkRow Z 64 0x4a39171ce2dc4385704dfdbe3796f01d9b9b706dada9b3b646c2d79adb586aad49a7b4c692d2023343680cf59d337668cc59732b650c959131f638c658c016626c4186b0a60ec1180b
private def y64 := 0x700a00c0080
private def rowZ42 := mkRow Z 42 0x25bc9f90f1be2bc3f84f03dfbbdf78eebdcbb7f6fcd9da7b3763ec1d77ad757ea9d47a774be91d17a173fe7f8f39cf36e67cc396f2ae4fc9390f1ee37c638af12e1fc3f06709e0dc0f807
private def y86 := 0x728a50ca094
private def rowY96 := mkRow Y 96 0x20dc0b7f6fadedbcb776eadcdb8b6f6dadadb4b680ced95b1b616bed75adb596aed55a9b5169ed35a5b4969011da2b43682cfd9eb3b672cdd9ab33662cbd96b2b652ca013b25646c858fb1d636c658bb15626c4587b0d616c258400760ac0d80b
private def z32 := 0x108150120
private def rowZ21 := mkRow Z 21 0x4b393720e35c5387708e05bf37b6f0dd5b936f6d8da5b4067cccd8db035d6b4d5daa35169cd2da4345684cfd9e3396700df1b333660cb595327648c858f31b630c558930f618c2584007c0cc0d803
private def y107 := 0x70ca18c3086
private def rowY108 := mkRow Y 108 0x20440578ae15a2b0860ab1542a45410814e298528a420828c510a11404005
private def z20 := 0x111162144
private def pairs0_0 := ([
    fromY 0 rowY0 z0,
    fromY 0 rowY4 z124,
    fromZ 0 rowZ106 y22,
    fromY 0 rowY32 z96,
    fromZ 0 rowZ85 y43,
    fromZ 0 rowZ64 y64,
    fromZ 0 rowZ42 y86,
    fromY 0 rowY96 z32,
    fromZ 0 rowZ21 y107,
    fromY 0 rowY108 z20] : List (Strip pairRep 0))
private def z8 := 0x96b155fab95690cd56aa7542a720da9551ea25424035
private def z4 := 0xed11a0b4
private def rowZ0 := mkRow Z 0 0x257c979011fe33c4f86f07e03bef7aeefdd3b8f6eed7da3b2f62ec017fae759eadd4fa874de95d1fa2741e7dcef9c735e65cc017f2ce53c9b91f20e3bc6b8bf14e23c3b85f08e0bc0b800
private def y8 := 0x760ac0d80b0
private def y30 := 0x688910a2044
private def z104 := 0x11b606bad750d3576a8d45a8a0e696d21a2b45404d
private def y51 := 0x76cad8db0b6
private def y72 := 0x6608c098030
private def y94 := 0x788b10e20c4
private def z40 := 0x93b1a21ebdd6fac75742bd4ba7f4ce96827a3743e81d
private def z28 := 0xf31260cc
private def y115 := 0x66c8d89b036
private def pairs8_0 := ([
    fromY 8 rowY0 z8,
    fromY 8 rowY4 z4,
    fromZ 8 rowZ0 y8,
    fromZ 8 rowZ106 y30,
    fromY 8 rowY32 z104,
    fromZ 8 rowZ85 y51,
    fromZ 8 rowZ64 y72,
    fromZ 8 rowZ42 y94,
    fromY 8 rowY96 z40,
    fromY 8 rowY108 z28,
    fromZ 8 rowZ21 y115] : List (Strip pairRep 8))
private def z16 := 0xe4108090
private def z12 := 0xcf0de03c
private def y16 := 0x6c0980b0060
private def z112 := 0xfc1380f0
private def y38 := 0x6e89d0ba074
private def y59 := 0x6cc998b3066
private def y80 := 0x7c0b80f00e0
private def z48 := 0x960cc0d8030
private def y102 := 0x7e8bd0fa0f4
private def z36 := 0xd50ea054
private def y123 := 0x7ccb98f30e6
private def pairs16_0 := ([
    fromY 16 rowY0 z16,
    fromY 16 rowY4 z12,
    fromZ 16 rowZ0 y16,
    fromY 16 rowY32 z112,
    fromZ 16 rowZ106 y38,
    fromZ 16 rowZ85 y59,
    fromZ 16 rowZ64 y80,
    fromY 16 rowY96 z48,
    fromZ 16 rowZ42 y102,
    fromY 16 rowY108 z36,
    fromZ 16 rowZ21 y123] : List (Strip pairRep 16))
private def z24 := 0x9230c5ec3d16e2c4558a584a27c4c89311b034438811
private def y3 := 0x72ca58cb096
private def y24 := 0x41062084088010
private def z120 := 0x9531261c3e9712ca564ab84d2824d49492703a444829
private def y46 := 0x748a90d20a4
private def y67 := 0x41662c8588b016
private def y88 := 0x720a40c8090
private def z56 := 0x11e60cbb96f0d657ca994727e0ec9792322e43c059
private def z44 := 0x11716e15c
private def y110 := 0x64889092024
private def pairs24_0 := ([
    fromY 24 rowY0 z24,
    fromZ 24 rowZ21 y3,
    fromY 24 rowY4 z20,
    fromZ 24 rowZ0 y24,
    fromY 24 rowY32 z120,
    fromZ 24 rowZ106 y46,
    fromZ 24 rowZ85 y67,
    fromZ 24 rowZ64 y88,
    fromY 24 rowY96 z56,
    fromY 24 rowY108 z44,
    fromZ 24 rowZ42 y110] : List (Strip pairRep 24))
private def y11 := 0x68c918a3046
private def y54 := 0x7a8b50ea0d4
private def y75 := 0x78cb18e30c6
private def z64 := 0x4a39171ce2dc4385704dfdbe3796f01d9b9b706dada9b3b646c2d79adb586aad49a7b4c692d2023343680cf59d337668cc59732b650c959131f638c658c016626c4186b0a60ec1180b
private def z52 := 0xf91320e4
private def y118 := 0x6a8950aa054
private def pairs32_0 := ([
    fromY 32 rowY0 z32,
    fromY 32 rowY4 z28,
    fromZ 32 rowZ21 y11,
    fromY 32 rowY32 z0,
    fromZ 32 rowZ106 y54,
    fromZ 32 rowZ85 y75,
    fromY 32 rowY96 z64,
    fromY 32 rowY108 z52,
    fromZ 32 rowZ42 y118] : List (Strip pairRep 32))
private def y19 := 0x7ecbd8fb0f6
private def y40 := 0x6e09c0b8070
private def y62 := 0x40460881082004
private def y83 := 0x6ec9d8bb076
private def z72 := 0x90b096043c56cac1552a8848a794c292521031432805
private def y104 := 0x7e0bc0f80f0
private def z60 := 0xdb0f606c
private def y126 := 0x708a10c2084
private def pairs40_0 := ([
    fromY 40 rowY0 z40,
    fromY 40 rowY4 z36,
    fromZ 40 rowZ21 y19,
    fromY 40 rowY32 z8,
    fromZ 40 rowZ0 y40,
    fromZ 40 rowZ106 y62,
    fromZ 40 rowZ85 y83,
    fromY 40 rowY96 z72,
    fromZ 40 rowZ64 y104,
    fromY 40 rowY108 z60,
    fromZ 40 rowZ42 y126] : List (Strip pairRep 40))
private def y6 := 0x768ad0da0b4
private def y27 := 0x74ca98d30a6
private def y48 := 0x64088090020
private def y70 := 0x6688d09a034
private def y91 := 0x64c89893026
private def z80 := 0x114168150
private def z68 := 0x11d17a174
private def y112 := 0x740a80d00a0
private def pairs48_0 := ([
    fromY 48 rowY0 z48,
    fromY 48 rowY4 z44,
    fromZ 48 rowZ42 y6,
    fromZ 48 rowZ21 y27,
    fromY 48 rowY32 z16,
    fromZ 48 rowZ0 y48,
    fromZ 48 rowZ106 y70,
    fromZ 48 rowZ85 y91,
    fromY 48 rowY96 z80,
    fromY 48 rowY108 z68,
    fromZ 48 rowZ64 y112] : List (Strip pairRep 48))
private def y14 := 0x7c8b90f20e4
private def y35 := 0x6ac958ab056
private def y56 := 0x7a0b40e80d0
private def y78 := 0x6c8990b2064
private def z88 := 0x93118600ba1682c6170a81442704cc16120228420818
private def y99 := 0x7acb58eb0d6
private def z76 := 0xff13e0fc
private def y120 := 0x6a0940a8050
private def pairs56_0 := ([
    fromY 56 rowY0 z56,
    fromY 56 rowY4 z52,
    fromZ 56 rowZ42 y14,
    fromY 56 rowY32 z24,
    fromZ 56 rowZ21 y35,
    fromZ 56 rowZ0 y56,
    fromZ 56 rowZ106 y78,
    fromY 56 rowY96 z88,
    fromZ 56 rowZ85 y99,
    fromY 56 rowY108 z76,
    fromZ 56 rowZ64 y120] : List (Strip pairRep 56))
private def z84 := 0xe1102084
private def pairs64_0 := ([
    fromY 64 rowY0 z64,
    fromY 64 rowY4 z60,
    fromZ 64 rowZ42 y22,
    fromY 64 rowY32 z32,
    fromZ 64 rowZ21 y43,
    fromZ 64 rowZ0 y64,
    fromZ 64 rowZ106 y86,
    fromY 64 rowY96 z96,
    fromZ 64 rowZ85 y107,
    fromY 64 rowY108 z84] : List (Strip pairRep 64))
private def z92 := 0x918c30c600c
private def pairs72_0 := ([
    fromY 72 rowY0 z72,
    fromY 72 rowY4 z68,
    fromZ 72 rowZ64 y8,
    fromZ 72 rowZ42 y30,
    fromY 72 rowY32 z40,
    fromZ 72 rowZ21 y51,
    fromZ 72 rowZ0 y72,
    fromZ 72 rowZ106 y94,
    fromY 72 rowY96 z104,
    fromY 72 rowY108 z92,
    fromZ 72 rowZ85 y115] : List (Strip pairRep 72))
private def z100 := 0x10514a114
private def pairs80_0 := ([
    fromY 80 rowY0 z80,
    fromY 80 rowY4 z76,
    fromZ 80 rowZ64 y16,
    fromY 80 rowY32 z48,
    fromZ 80 rowZ42 y38,
    fromZ 80 rowZ21 y59,
    fromZ 80 rowZ0 y80,
    fromY 80 rowY96 z112,
    fromZ 80 rowZ106 y102,
    fromY 80 rowY108 z100,
    fromZ 80 rowZ85 y123] : List (Strip pairRep 80))
private def z108 := 0xe710e09c
private def pairs88_0 := ([
    fromY 88 rowY0 z88,
    fromZ 88 rowZ85 y3,
    fromY 88 rowY4 z84,
    fromZ 88 rowZ64 y24,
    fromY 88 rowY32 z56,
    fromZ 88 rowZ42 y46,
    fromZ 88 rowZ21 y67,
    fromZ 88 rowZ0 y88,
    fromY 88 rowY96 z120,
    fromY 88 rowY108 z108,
    fromZ 88 rowZ106 y110] : List (Strip pairRep 88))
private def z116 := 0x948c90d2024
private def pairs96_0 := ([
    fromY 96 rowY0 z96,
    fromY 96 rowY4 z92,
    fromZ 96 rowZ85 y11,
    fromY 96 rowY32 z64,
    fromZ 96 rowZ42 y54,
    fromZ 96 rowZ21 y75,
    fromY 96 rowY96 z0,
    fromY 96 rowY108 z116,
    fromZ 96 rowZ106 y118] : List (Strip pairRep 96))
private def pairs104_0 := ([
    fromY 104 rowY0 z104,
    fromY 104 rowY4 z100,
    fromZ 104 rowZ85 y19,
    fromY 104 rowY32 z72,
    fromZ 104 rowZ64 y40,
    fromZ 104 rowZ42 y62,
    fromZ 104 rowZ21 y83,
    fromY 104 rowY96 z8,
    fromZ 104 rowZ0 y104,
    fromY 104 rowY108 z124,
    fromZ 104 rowZ106 y126] : List (Strip pairRep 104))
private def pairs112_0 := ([
    fromY 112 rowY0 z112,
    fromY 112 rowY4 z108,
    fromZ 112 rowZ106 y6,
    fromZ 112 rowZ85 y27,
    fromY 112 rowY32 z80,
    fromZ 112 rowZ64 y48,
    fromZ 112 rowZ42 y70,
    fromZ 112 rowZ21 y91,
    fromY 112 rowY96 z16,
    fromY 112 rowY108 z4,
    fromZ 112 rowZ0 y112] : List (Strip pairRep 112))
private def pairs120_0 := ([
    fromY 120 rowY0 z120,
    fromY 120 rowY4 z116,
    fromZ 120 rowZ106 y14,
    fromY 120 rowY32 z88,
    fromZ 120 rowZ85 y35,
    fromZ 120 rowZ64 y56,
    fromZ 120 rowZ42 y78,
    fromY 120 rowY96 z24,
    fromZ 120 rowZ21 y99,
    fromY 120 rowY108 z12,
    fromZ 120 rowZ0 y120] : List (Strip pairRep 120))
private def rowZ125 := mkRow Z 125 0x23ec1d7d0f99deb5d5faa753426647a774be91d1d03985e85d
private def rowZ120 := mkRow Z 120 0x9531261c3e9712ca564ab84d2824d49492703a444829
private def rowY12 := mkRow Y 12 0x7eaf21dab7566abd5642b54ea8d4fa9c836a5d49a8f51902d43a835
private def rowZ114 := mkRow Z 114 0x4a590d115f2b8564ac1962a6540a694c31451ca21412806
private def rowZ109 := mkRow Z 109 0x238c11762d61ab3515e2a45189d83ac744b89111621602b051
private def rowY20 := mkRow Y 20 0x7f2ee5bcb78672be55ca794f08e4fc9b92f25e09c8f91721e43c039
private def rowZ104 := mkRow Z 104 0x11b606bad750d3576a8d45a8a0e696d21a2b45404d
private def rowY28 := mkRow Y 28 0x7daeb5b6b2d650bb556a6d45a8a0f69ad2da4b4940ed15a1b416828
private def rowZ98 := mkRow Z 98 0x9330e5fb3d96f2c655ca764b27e4cc9391ec3643c819
private def rowZ93 := mkRow Z 93 0x12562444686af55bab15590b195aa553ea654a414626a3543a815
private def rowY36 := mkRow Y 36 0x7e2f61d8b71662bc56c2b14e28c4f89d83625c4988f11b02c438831
private def rowZ88 := mkRow Z 88 0x93118600ba1682c6170a81442704cc16120228420818
private def rowY44 := mkRow Y 44 0x7cae95c436564ab9552a884ca894f29a5310594928e514a22032825
private def rowZ82 := mkRow Z 82 0x1175feb9d6cccf56ea7d43a798de95d1fa2743303d
private def rowZ77 := mkRow Z 77 0x122614bc9770ed9b4b095529251c2363d2624948c91702d834809
private def rowY52 := mkRow Y 52 0x7d2ea5b4b38652ba554a694708a4f49a92d24e0948e91521a41c029
private def rowZ72 := mkRow Z 72 0x90b096043c56cac1552a8848a794c292521031432805
private def rowY60 := mkRow Y 60 0x41d7d0f75ceb5d63aba16ea9d4ba874f41dd33a5748e8e81ba2742e81d
private def rowZ66 := mkRow Z 66 0x96315a28bf1722cc56b2d14e2844d89562a23c448831
private def rowZ61 := mkRow Z 61 0x4ad95129a26bed71acb59432659a9b5069ad350698a68ed11a0b414026
private def rowY68 := mkRow Y 68 0x7c2e85cc361642b8550a984c2884f09a1330584908e114226030821
private def rowZ56 := mkRow Z 56 0x11e60cbb96f0d657ca994727e0ec9792322e43c059
private def rowY76 := mkRow Y 76 0x4157aae55aab4862ab554aa55490854ea9952aa5208a8d512a15424015
private def rowZ50 := mkRow Z 50 0x11d60abc676ad557aa9548c8d4ea97522a3185a855
private def rowZ45 := mkRow Z 45 0x128620c1882cf85c0b21582a614b261402684a091822c38440821
private def rowY84 := mkRow Y 84 0x4197f0f65ccb59632be16ca994b2864fc1d93325648c8f81b22642c819
private def rowZ40 := mkRow Z 40 0x93b1a21ebdd6fac75742bd4ba7f4ce96827a3743e81d
private def rowY92 := mkRow Y 92 0x40d79aea1c6b4d61ab355428d49a834e69a831a534868cd1502342680d
private def rowZ34 := mkRow Z 34 0x96d1a604ba9692cd974a89452724db1692122a424836
private def rowZ29 := mkRow Z 29 0x232c0574ae21c33455caa1512a0840c714b290514a22043045
private def rowY100 := mkRow Y 100 0x4117a2e45ac351622b4548a584a2844e89912b0544888d112216028811
private def rowZ24 := mkRow Z 24 0x9230c5ec3d16e2c4558a584a27c4c89311b034438811
private def rowZ18 := mkRow Z 18 0x91b0b6133cd6dac3556aa649a7b4c692d24c3343680d
private def rowZ13 := mkRow Z 13 0x23c4768b2fe5ccb395f0bd96ca794326e4bc1762b23e44c839
private def rowY116 := mkRow Y 116 0x409792ee1c4b49612b255c289492824e49b8312524848c917022424809
private def rowZ8 := mkRow Z 8 0x96b155fab95690cd56aa7542a720da9551ea25424035
private def rowY124 := mkRow Y 124 0x7faef5beb6867abf55ea7d4d08f4fe9bd2fa5a09e8fd17a1f43403d
private def rowZ2 := mkRow Z 2 0x903085e0b966c2c0550a4142c784c092118225830801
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
    shiftX 0 pairs0_1 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 0 pairs120_0 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 0 pairs104_0 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 0 pairs88_0 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 0 pairs72_0 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 0 pairs64_1 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 0 pairs56_0 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 0 pairs40_0 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 0 pairs24_0 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 0 pairs8_0 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 0))
private def rows8 := ([
    shiftX 8 pairs8_1 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 8 pairs0_0 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 8 pairs112_0 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 8 pairs96_0 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 8 pairs80_0 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 8 pairs72_1 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 8 pairs64_0 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 8 pairs48_0 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 8 pairs32_0 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 8 pairs16_0 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 8))
private def rows16 := ([
    shiftX 16 pairs16_1 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 16 pairs8_0 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 16 pairs120_0 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 16 pairs104_0 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 16 pairs88_0 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 16 pairs80_1 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 16 pairs72_0 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 16 pairs56_0 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 16 pairs40_0 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 16 pairs24_0 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 16))
private def rows24 := ([
    shiftX 24 pairs24_1 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 24 pairs16_0 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 24 pairs0_0 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 24 pairs112_0 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 24 pairs96_0 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 24 pairs88_1 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 24 pairs80_0 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 24 pairs64_0 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 24 pairs48_0 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 24 pairs32_0 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 24))
private def rows32 := ([
    shiftX 32 pairs32_1 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 32 pairs24_0 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 32 pairs8_0 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 32 pairs120_0 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 32 pairs104_0 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 32 pairs96_1 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 32 pairs88_0 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 32 pairs72_0 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 32 pairs56_0 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 32 pairs40_0 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 32))
private def rows40 := ([
    shiftX 40 pairs40_1 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 40 pairs32_0 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 40 pairs16_0 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 40 pairs0_0 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 40 pairs112_0 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 40 pairs104_1 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 40 pairs96_0 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 40 pairs80_0 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 40 pairs64_0 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 40 pairs48_0 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 40))
private def rows48 := ([
    shiftX 48 pairs48_1 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 48 pairs40_0 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 48 pairs24_0 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 48 pairs8_0 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 48 pairs120_0 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 48 pairs112_1 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 48 pairs104_0 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 48 pairs88_0 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 48 pairs72_0 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 48 pairs56_0 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 48))
private def rows56 := ([
    shiftX 56 pairs56_1 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 56 pairs48_0 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 56 pairs32_0 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 56 pairs16_0 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 56 pairs0_0 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 56 pairs120_1 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 56 pairs112_0 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 56 pairs96_0 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 56 pairs80_0 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 56 pairs64_0 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 56))
private def rows64 := ([
    shiftX 64 pairs64_1 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 64 pairs56_0 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 64 pairs40_0 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 64 pairs24_0 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 64 pairs8_0 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 64 pairs0_1 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 64 pairs120_0 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 64 pairs104_0 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 64 pairs88_0 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 64 pairs72_0 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 64))
private def rows72 := ([
    shiftX 72 pairs72_1 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 72 pairs64_0 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 72 pairs48_0 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 72 pairs32_0 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 72 pairs16_0 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 72 pairs8_1 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 72 pairs0_0 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 72 pairs112_0 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 72 pairs96_0 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 72 pairs80_0 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 72))
private def rows80 := ([
    shiftX 80 pairs80_1 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 80 pairs72_0 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 80 pairs56_0 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 80 pairs40_0 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 80 pairs24_0 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 80 pairs16_1 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 80 pairs8_0 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 80 pairs120_0 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 80 pairs104_0 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 80 pairs88_0 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 80))
private def rows88 := ([
    shiftX 88 pairs88_1 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 88 pairs80_0 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 88 pairs64_0 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 88 pairs48_0 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 88 pairs32_0 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 88 pairs24_1 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 88 pairs16_0 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 88 pairs0_0 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 88 pairs112_0 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 88 pairs96_0 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 88))
private def rows96 := ([
    shiftX 96 pairs96_1 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 96 pairs88_0 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 96 pairs72_0 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 96 pairs56_0 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 96 pairs40_0 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 96 pairs32_1 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 96 pairs24_0 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 96 pairs8_0 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 96 pairs120_0 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 96 pairs104_0 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 96))
private def rows104 := ([
    shiftX 104 pairs104_1 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 104 pairs96_0 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 104 pairs80_0 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 104 pairs64_0 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 104 pairs48_0 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 104 pairs40_1 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 104 pairs32_0 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 104 pairs16_0 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 104 pairs0_0 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 104 pairs112_0 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 104))
private def rows112 := ([
    shiftX 112 pairs112_1 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 112 pairs104_0 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 112 pairs88_0 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 112 pairs72_0 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 112 pairs56_0 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 112 pairs48_1 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 112 pairs40_0 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 112 pairs24_0 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 112 pairs8_0 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 112 pairs120_0 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 112))
private def rows120 := ([
    shiftX 120 pairs120_1 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 120 pairs112_0 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 120 pairs96_0 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 120 pairs80_0 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 120 pairs64_0 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 120 pairs56_1 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 120 pairs48_0 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 120 pairs32_0 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 120 pairs16_0 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 120 pairs0_0 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 120))
private def patch0 := 0x308d698b001b1064aa02f975c3d8078bf441800edff04608e06e87a03c74d2f000be1d7c0407b5e127606eac316502bd73c34849e3e80801071370801128e09fd02db25d5e802e1bfbe40f8034c36059489e8802621dd6e00518ddc2011883c828161aa162f03c12250a818621f9680b418fb1c26debb8a30b7a4010205d51eb75000a5cf2aa013eb326b04381222d00533a03640059d194201acc0e1103145e43101f01a82d4047815d8e18061649300b1644e60458b772c00b017b20005c06ca2c03eb0ae0600de3364bc0d512b19a37ac23ca0095e67086019ba6203402359f1340226cb8dd0a3a5d47f0005a658a8005d7f2fe01c63fa83117353aef8074b310680cbd01a3c004633a81039a17a3685372cc0f00d00e621e032ca89b200c4528e58069af5460059d65abc06147d50d03701b85e814f0bb7dc8b04bbb744432799e90a005902b058f9d91bc0d24b901205628ccd601394f2cc04d32c710008294e948017cb400102f42a88e01559a35780ae4cda88008263612
private def patch8 := 0x2580d82280695fc28015f0e5d680c3f45ac982320377640b99e00460088f4dd909065dd6285dca269280089f3350005c6bf25017f7b2c50538bc54940840d9e0c1426fa84113746ba440094bfc34412506797a080e9b5720bf73510784683f72804821ec95408f25b83913c45ec60819080ab0001fdbbc484640b4a1909c266728823284e52800814ed8e07fa1961802aa3b16082311a90302451b744404c4736d5041e2aee484693bf61411d41816807bca891f00dc7c81e8039b4d9000815e1052010edf1ff10b97b06c81841e5a24240d944ae14d6d25d90451302200dda26869c108d0b11c011c53b0004540fc7705523685002ca868522026673ee401853fd698a2c8782680d40accda0532e049210380757d80fa39b33411204e0621054cbe2702d621f4e00d11b8b2c03edc43040248eb8a600e35f926021d0b402c094972c280670ba13900a175a55020f18b1841030e10f077cc4959e010173c518e100b338c50948089a12e041ad3022f6e81301b899e81c022dc6254077e95c16029b626c200272fd8c003c1c7206038ce180c02396d20109acaca0a80b399381a08242848f087f55b2d817495b970013d564b402b889a8f041107434080333c70c10108788207947f83402bf2a3340079b565b80fd88797807cc6300f02d2349238082b7a0e00e9c1f37207f41b49b03ec2465380d9aa28b007199baae07ae570dc00c66b696042b30a77c08a127472179c03146006b6c27d05cfa032c00614ec50402e8d609e192b6c42d01a6a086282755a2812178c4e4c302c05d20481d09d526823f5a919c0248d580201c666e6384d7131a280830fbc8e17a01142c029f5d04901d501450c0c8926a8a07962404e03c90f82080b7820a504411a4860038e932240180650790105ab56c029844d4b21752214fd00bf67c3c84190eda400ebc7110e00becfc16011364a8100a2b203f00bccedb6c0166c613a03aa1c8288033a219200c4d3112e03a07fa34015964c2f003db320900e6c171ae03eeab9970b2f46811892a29f5b00a5435c58074203835032a3f49184eda0d86c08ed592a206a06d90809fa3711801961de4c022890048206c66d83e027955879813ba755c00b8d2920a0044be94a0b2a4007380fea736f80e242a19006208e80002c446caf88442c56882b90df34202c41526a099a5de7e04172c966806b84dcba14ccaccb8033539c6880992ca5cc03e008cd603fa40e3e097a1dd2c0077af14680dd8780d204e20021c02cc45e9981802291a80dd07585a0652225820ab24e63281a504a51001397c9d0128abb4dd02b24948b896f185668029909c2e167e668970b310c2b381b08ed2e02951528a4149a6f5dd01e056e7b0493a417942d54051c400a0bd43f03093b85e813617b76c05196d19003246661c132233252017519454c06d9638f813e68e9a200555ce2601819ca2a005696892a01201ae4602ee3c032000d1ce8380d101006a25800ada809340fd1a84f99f16f42bdcafa2005ce2a56a
private def patch16 := 0xe0988e94032dc3d0341584e21ce0baf6a20784cfc0d284073533dec092a4d93e019f3499301cdb5e20c27219a51615fcee08203f3179348064c1a1c00eed8c2c0028442739038a6b48281d58f2a702281725a4066ae60ba018b7d2c10a5900d19824647b674173ecfd28018b5bd6382471cc18c0ff8d646e07ac93e1d09e56cd2905be04cae808b9f896013650203803f160e3a0209ade11c6df5ada2e08aa9b4720bbb564f70150110c1806a5f8a940910704d50ab07a21e0466822cf8046527e0c2828b6c1114780dcd2853e3ac6842ef966b9416bad696300968049f824e808488068c5766215e2ed48c0b7268eb58159b9868010413c33605f0972a701a27c2be814a3d6044318109a50173051a9700ec80c820554bcc2180ee47fd0c02a09faef02697bc488108103c7809a9ef8b008ac549c1081253775814db378f00a186de1224ccf392501735e15b0a4a0a249c11c86b330010702cce04931da8c021fa851a00df9b106218ac1a9da0ca002c6b84f3ad5ad40fe872c9a07b08462a041d52c9701373c351c0cadc90ce01feec9fc012e1b998817105fbc011e40bb0c14fc96ac9031d6dcb9822f92c6ac0bf9cf1c016f8d50e601877ea8401663bb0a42d20b1570194216084033c4bf3d0650050248072c0b64c19343a4a8036a6d02e81a4b7d1400cb1c3992057ae795d08747deaf02098048c011608ab6e0548f10890c6940a53824013f4b80719ddb720780c805e03d7307270cc13e454012781987838ce32d990c060311d0438bca71011a0e2a4405e0e9808044e3fea58a3f94148400e58155819343084b00318046180e2260b8c21ba001b0072427a96045a3ea8e84fc3ea15031d4e887a09103c4fd01567b0bc01663b008c02e9a54de24a83470802347b82c024a0df15c32500816c092a348140b1f48d4400b3bf90881159138e8036cfc05c02c039b68864711b1600389ff10805c2e78d1030d6f09c05c71fb9782f91760b6073ccc85c01927e05401e6068998082511dcc08466b1d314653dc40861ca4540c0765f390c00540e72c248e1ea1704473fe17cb1e4c017a0622de51a026d758aa81ea1b78cc11c8dc07a13121ef20048825027822722f02c0280b363c087c615a8028d18f7b017e36b5b40b1dd5020116cf2da00c51392a281d93083ec05e1ee27606a049aa803de48eee001abcf65806a94d58a190631ce813264913d04fe092c44310d151b80652de07a03ef59c42822d1fe1701118a63420706b51c812cc6b8dd051a0b6c1811cc99a1c01fcdea28026e51751816639f2c408c9d4afa1572e94bf099f61b4080ed8e2c4410414e8aa10defccc803ab4790c81e815e908121c6d8b8007a68b13031a6fc070066bf22c40d0d47c7801dcc6e83048512a51022d9ed0280ff95615e03b8f6ca50c772b64405189caba4111c96336189c83879040551c8100deb9f7100fc15b9bc08380bdfd02b97425c01638acb7c2e918c0e403d0f054d04454206e00cf929c400ea9890d006d03ca96027134b70063d1331d412181201c12eced1a203670b94d01410abbc048a9db272070e61a6e08ac7a6b201fba9248c11909026e17ceb2857082e7ca85017538a2702259cc3e2171e3d27902356092f01a73205f00b59ca0cc08e45249d017c14f8a80ea3d62840515f119605f0b32350049768db00293957cc0da8d44ea0520ea89210b97da2681cd3180cc0fa55f0fa006a956e209ac780ab048ab6d88c0261e4aea08c459cf000c575cdd821c9e14e00df98e9f003d67e6e2132f4433881cfaac6bc11dc16196082a749a508c47c66e09d608f98810852f8681456b927203ac568c680fb37b77410d01db7e07b238e3404700907c859a33b5300ed57a8e001da55b0e046629e64851b2cd9f00f515f9e6036ed8a1102db71221020823950c11a8851b806288fe6f03e257a2381ba2d36bc11b04d1e828e04680f03b20032c822899c3c82d695fbca18c034d280b38686890193806ab80d39a1172153ce78470c0c4c07a020c0e2770306901aba08e4194ab0a072757a81bcb0f45024d8bee0402f8e69b601b15fb38023987c19026a929d9207d0ab0450ac26ec98823589c3540b11adb040646d44f2002a754d7822c05e5100b619d36405b40a2c9046123c7081012d19f40a9dae3340314622f901707928782370512c06555eb91e071c94201044f2dc8484c9bb159c10cd090d618dc0e09b0458312328233925068051d165b627e0a60450c054ba76063708909c051503dc807a8a9cfb087f7ba3c81c62d75840d819781c08ce3fc2e02ee6e4378148219a9c27f99446208d03b837098e31b7a08ce3c635c2821de03c0328c9e4713304532c82350622002a31c99881734bd4a60007772b800be35785410e8f706c1206f54a5118377a9100773c051c0b3caf56e00e6e71ba02dc2ad59801d3d829c3160b00c415bcddc080bfd3bacf821a1b049411985391207d48a98712d22ab5b0136b3c79c3144a41ce05a2dec540c4736a0a02209cc0740470b3dfa1796851cd04280fad380f6bbd0002cd99c9ca08ac3dcf4132961ac689d791c8ec51945789c01d8dba0001487985884a8ab5a6c03a5e69c4087e0816c044d24486056cae084030e45caea27f29550a0bd93f0e286251802e40e597796807ea0f9f90ad55691b81f6982770088d83c7814d4b6e490a2c7583d02280d045851708d81e2080d223200356bf0b022f0fe1084909c7a74085e2498c023d63d0d00d73c302c09557e466012e3230803c855a698470bd121025ade504605e4d9810007c7a82681b1b1a2600738eadb01632bc5c101756092f0032b5886850e4e607627e0635cb01ae736b785b9afd3e40fcd2d1f00164f1503044628c7b02271472ac4ced9c02a01f8e75960b7a4baf805e0a5564c507c3ab4e067e8ca3c0b4e5dabe81c52377e0106d0e0f406e8c2c5b00ea3cb7200a0268ae4227cf6dc8076c831dd0c5721a00802c226b581104cf09408108f8a903281794981ac19697841c5c4b8e017ef348a0b0a68c7886290b938001641be0c183265167010979050062380f4a007d98fc4a02585c2f20c570225b80123618180d51433de03d8dc1b200c6796420a0d89c68c0f4496408076aaad0404441cc8b80b32e39c47140179da0736b78770085768a308e83b51701168108a605a8da854038927f2304debb80440449e406606d03a26703c43c4ec017436001808cdd003c071cb3d1700e453751057d848a94510cba8060022f14d20b736042302090f568c070d91452087a3b92700a636575057db5126c1144778e803fed31e2018c710cb01253656240fe8313ac08a00dcbe01c865f0b01be99f8d82e795d21a02ba1e2f8098d77224855536b3a811500a06e089e378530a9b6d08c81b1b0a08010f4a21b001c4ea94a0b961dd1e007d0ddbe410a4e604a02d0cee1603730e72e01110c8b700789ba32e08725ec74043c1688c857622298c10c8a620c000471ae2031067852862802a0b006c8225da047650acd03845cc25803328ba9030e06723c47709118c042c356450e141c21442c3d25476073e769f8007765d1881f980275010010b1cc17cc9847402f53514000323c20204115e08e4062ccccb500425354d81ea2800bc1070a32a805cc2eea103a43a4f908bba8ca500fd921046083203d8604422303a81660dbaa40d4d68ae417b8491de096e74a8880bbbac35c22e947d3a0856624c20330602a10008bb73980d2d3f3c40112d8de603e94528d090036a6342f20da39808207d491024f7141005f325a0ec058556d0418624110d04123ea0d816baa88600e3155a7205b876e7a037e5c4108134a7e9940169da1d4159a96a4f028d610f101fe21633c08c9c41ae0632b4db40ac85b6f801e8a6d3080d717f85a0862279210c1017ac306148a750010d065a0e05542aab203ad53c6681f1a0d528103477306044cd4da1038b5886b013b37725010c43e23805aacf91901680f97609972b270406e1d289617a6998b802e633740820b19c41c2a3cead2a08684ccab04033e66e01e39a27240961bd98c063c3ae7c03774ded7017181ba700c414e3e2187a2a8a41bc249e9f01f01a8664001dd2a50084645926028256919013fb3c6240ea4b93fa0520db40d00a26eed801cd0c58942fb51c888085e32900041e1e0a088fd39600410b4911b6017aeb0e502da3034384f3319824493161474007ced85600b87587082190cb3802349d9806019aec4880433244348146b2c6500c699200e07e28946003d139cc9807239651427a18ebfc031abe6380bba50e0e81482ed7b404e9ba332038cbae39015774e3e0048ba14600089d88ea121cb5661042b29c12814cacf8180f5c043b4027ae513004381622502161410b810d85b8ea0796978ab101175a52821a0e306c0525d388c165ec386603096347800d633b784100c912d2060a222820b665c21e81eb9586c809209b570335eccde9001474e6b89d687181c6d515aaca0466c85d200b62ad6f021096b05006219c3d227f27f837026e6d63981c6aac2d43014c423820ae162ea02d60c74a00e6b930580cc0e047c07dc80cc704340b6078074b5e7042f88fe23007ee7f43808506aaeb00c03586c84f2c80ba208660e05003e2370b0848798ab482d5d6a1f40598c9d310acc42f2b09e2a1852c103cb39f8014432ae500a25933201d710c7c80134fa58000906bacf03773bcf980773a325c025dce1f406a8b8c92007d5eb21051c057b0010a0808ba073691d6e24251a063812e35e3f82569ce8ac1298e5cd6036a5925b805d3a51d030b05e08e150ed50d509575b1258032b8c5104981753ea07f63bd6e0b3f5b48c81a99ed8280479d00ae029ce5cc303f63a26c01c994a8004abd92aa4158a9363b02556d822820a9533100bb45f5020692bac3403424d8e3010a224a240fd4ef15a0542d14e000bb6b0e004850c4b780fc4f88f006b8939c0026869894893caae8740b4175b3c1356422cd033027d278158b4422001dd2f52e064abe0d801295b92380dd385334669dc690c15c68464304152c42582049713604cd57a8ba02fee4c4e011c0bf6e81f89ad44000d9c229c1038d35d00a6b2cb4e81c22a90580925b509003eca8e4d01565a9230192aff1904c757d1b415aaca8c4040d07a9900a91d4adc0375375161392e148702f561a8001a31cb8640c798202c075c6f5a80265624d6860f0373380f8034342059ccbca300c1678f105d325f3d806d52f4fa103e9169d0406084a10020b983280a893246a014c56ed103535966708f1377368303ca892e1284c5a050804688eb017617499430448a1a40668a29a4023c3ef4280102c196c0cec97482066a871fc03cf358b385a59d18300155cc930010c5f2cb0396510100003232a8406e96d454173a1e5f901e84f5310059b8f3b8104c9490407c47f40701437166705e185b7204da05fc50078e6f16a01ab66ede016eb124140605c5828080e5e42203ce298c981f21f40b02cfd7085806e46020003ca3fa8a800e8eeb5c0531bfa221250e3ca2019535d5910163972202c655930c00c2e48c9123d6bc5f89b11f07880a6da105a081057c560a6e620cb05033554f00fb8d59a605e09b9f412a166c63060d8350d409cda70f4065e23a4d01ef658d580453834600795b024c16067d22a035158c4301662308bc07a5863ba016e8b29b13ae3ecaf01fd94f3b82fc8d903616da725e10bc13f28e851a98da5c40e19a3b402942e6cc081b70684013734335c22c1b82a40616b792703f71009e044fb900800531b7a620272bde14006b3bd57852213ba7004e80a59a0588b997f0b854ec6c01f599235c0449c48ca176e669810b874f84b01b69ab7900de54986817ca634fb02876588601f712b48c0219963ba0120e345a03c613ed2051f145a682179abb1c2716471e703f43043c05699dd9100719b1a1208220300509323ef4f80d2b495e00b198f0f400e6a8e5c037813f0301892ec2584fec5aa16162c48e46034358e1e05c280a7e82e5d08aae036010ebe014e7003380e9338614089989b4207dc4cd070066628fb016a0649c4302c328e802928f68203435842e81388eda402d994e8de0166336ca02ab321330d52275828031891d8807b03396b011a6f26e01f78514c80b751ac20336adbc7709a9684bc0487b8211828918734a1538c512002c320f3701c806e7940311c20b21550c84a6026b67e1e00d9144ab40a84894f205b8bd50601e56c63b05c2a6d01c03819439208080986c0096704118135889a400e10f9b0405f8bb89003b0192d584379c7aa00d413c27e125ada5110bf82303b04b13702e429f96fb5026d2a341a0afa3271a81e89ce14c0ef0d9a5a409407ac70bbb3b07f82000960980fe42e18e013677a9f03b412cd08005a5e9cc0b298583021d2de47f0abc4e4f68597a865680211be87c0600979c7038c39ec081b19527b00ff04b076059e4d2580335376fb04f5ad67c82c04fac0e06fa8794d02d428d2904be36b098007db126217b85c8b503e229260809f9e9a4002008ed72062849e2f02c35bca3816c2f81f42c4d6882617288ec2c014245b3b81f690e188257dad2120600b78330bf11aa3b8031942ad00f3434ab007ea0ec76032653c8d0102b4c1282b1d7c978154eb616b0bd82a86381cb229220494d911f840fedc820027a63465048bb6c0780f8c9a874076a235800a172b14380f6b4d1802f48602560400cf8dc01d33ab3d012a2a778c0fbc0785c4136d9ccb03de2820000adb5b33808c19c0ce07dc0182c03ed09c21001522b9e00a78b54ac06fc025d0021d67839019590285400cd9e2f205ca23249035947aa101dc90e54c0fb013872014cdac5100466ae9081b4a0c574098d4a3d002c0c49ac1ba040c0480b435e0140b58c046807705712b035b132f8009907aabc0da054bc205b2b311501d065a9e85ef87132c09696a33a02de84a6f029a60064014d2eb4a007c5a201015c6a497e022a6682a85082ba79008359e0ae06680921103ae280a600f62f668c2e98f40e415caa019009db5a2ed81f18741e00e0088b5e140ebd59402686343005f20320700ea0ef0ca050ab795a0212608b68081b4b4704ec8c81e0107e536a4014c5aef885cb17957408bc0150a041c5de7703a610ebc81910b18540da914a16077c3c1290182588fc80113611f424c5ad078157e3c64b01a1654a4003a32b60c0d35388f40084c45b418ea6b84185ef80d1040e5815b2813b8aa5fa03bf17a9504309f99f408d106480179406d0a0b2b51a58852d09b9d02e74f488207725f8b50375244d609b01e55bc48153343c0312d305503d30ea6401c2a151c00ea0b2a4400840f6ac004e0275609d41c60200cf00b3f604acc4ca5018e694080910b281d40365ab92805ca931b101836787c81328f19a00dfcf82080190d644103ad2a88810eb33b0282f446a0f6032eb79cb0385224c685e90c01cc2f28449bc07360557a03c109a8800653394fc0da91c0f620a0d680b01d22534285ae17f698067ccbcf807a82084a03973c41081d90854ec2f502a0b005b42063701d1538fd81dc0464980411a90240168d051613a732a5d812a30f1cc09c502c4022aa41695096368a4680c792ca2c05b9a210c07606243b0b972ba9c8409b551140c1d5285007146812802dc58c0a80cfad57200a2c1e4b20430c64cd01880034a88a32738b82319a887a04d6b893108226a24311d697e22001e43e544071e7841213324ec0381e105636847b57e2c215549cdaa00f769a0c01aa8f3710032d26c94054c66228008967c86814aa876900f182a96007902e029000b69c4281e30472900c890eaee3484c3839001f5e2e004bdb3139c0a197595205f69e13001985d0d101551298dc204901cce040a7ae4408033ff3400d730b53c0ef03999a068c52db902b32851685d18b14bc01d58332c052c6722700426942e8008b491e8097cc6484069891067026959ea301dc8fe2140c706a3ea12c86727403c01562701829437d823f998a180556a51680197407270468040a600d510222816069e4fc021c60c6e8072a409102c6d2c21802926967209936622381da9090e000a19f194175e394cd039b31c0e8166aba1402dd818b1406922f1c203bb16200016c2b10e40be1411d800105ea8202cf2190e005c931a2809018082411a4cf88003b41884a00bf3301440ee036112138ab718e02d15049f8128af906821397ab4204fab94300ab9023188013122a302dece5166034803e8201fd5e29d00153383300a1d6f0360296ccc5c029937d0681ae01b6940bf0c1bba175c0a4c7098a4e70501db06e0082ed44683e0758010cf0baa10a680143ad91880c893083a125046e82002067a08803db3c0e40e389ba0e05c2a6c8601bb0913d01d988c07000fd9e092059243a1700cc66c4b80a730058c003d961f620a8cec2102d651284013d8e490006c5891d206da64d2400d22694100bcad36980d707bb1a0090cdc9601ec6222701cc09544c02d95f3b4068a6c9640b8403ca905cc1273480aa886c4a24dab807e0a076120e01b31844f82e30aa9c40450bf8190309458a8818226e2f80ca92783006243dde0033d380b2007d828a2840819a1441288cb05f02c15387780c63230a800219897a166e7c53b03324646001949f55480145961b2075a0f04c032f4862701502b73382e6c8d14816963b19e0ae951049817019c7740ea0568a417522940b033a4620b803e066a2809d53bb2c06b67e430011e2613c81d20a027c05a4124fc074e2f0040ada52c178007b2a3400dd825aba359c0d61403743465f81d407305826298e88c159c2261200686620a8073b2c14c061d8e07416745d1840b872f01e0117af11000a6946a8806fe6483300e62a53a0066a7f8100181970d215367c5df03553e43c80c42d163404ed8e18a065e8c47202a44c4bc0000b2b250261964b320204c68eb0ba015a020096ac56c0083149b5201be80a4501fd13d2e81900a171c0da8b4a261582a743c031420ee380748be9f426b18786c04c4af507132d34eb70495ae45ec230975af804f0b244d0368142ae804d30a4c807856fa6806967b8aa09d50fd3201cd8132380e2434204069c1bd8c02fe384cd01ac9d72180e3c7795c03ca911f801f60572e81b01c918807818001c0038c88b00a5e3030f84ec21086026b98197c0250c74530a850d11609c592c064232532c1806407854702a853c5a005ab231100bc932916046e6b21f0851475138514a716c406558609203d49d5c9001f2093b0025aaa740052d8913606c06e0620169291300c602578440934d142e05e49941b037a2347200ffa936700e54088b40648699670b9509c170419b0c4380320f6c8616f01391e089753aec85c987c15807ad7599c06dc6302b01cd5fa1901c90641e4063985060069a0797d09034eafa84fe06795000c19001c012cc74700361164a681be1422000ce1008d200c087a2f01f839b110125acf1b805558809c207cc78510b4f2a29f81bc94d1c00bf92806a00b28fa1d0320202d1813c1588440c3877374107e7e63c118760c13019e9f112006a4f5c4c04bc70dfc038e0740f0154a7e3e80c7834b6004d2af402009663214006bad06180e2c2c08006f24c8550ad94aa76010005e9302bdd250f60644824b101a25fa09801ab004582b952f8a023b2a898612ce4e04609a207f5d0059d8015c041c91dcf09d8574ad808c8fb9982e145c072057a7b99f03611b29401b393b3700c6d0e00a059e9a0aa025649ece81859de4fc2e14150d406447052d00ab61c4d012eab91a806915331e00cec4867200c3e31b81aa99b21008a4f9be8322e0ae6a11b13b91080bcaf434003cd5635623306b63508e561a25815528904c6148afcb81706150050ae94727280c48be96828f534318059891d111b5b1889584690839ac49855714a13fca995802ae4f852885b9b391806056928203f0b780102fc4367681c00051740744a647a348a2fe2b007861c0d817515e6b82de8690421354b1944023458a2f0421b0d14401f515c2c04d44aa0f03602626901998c25d0287d619900224bd4f3008c3cd1a01551087c40dd0718ee05b877576008420f310849a6f7980588bcc8805a8851470350032a180302ed4a82dc86512c062881c8f22a346cae8c2a1169802098ad4ae06e836c4b027545cc980428d79900c3c8132815ce351c50b790922681529fd6480ca8d89f830f8bd1000aca2e0dd806c2f8368092d5419406ee14046004a29d2b0111ac21f42a714180c051628a040a45554620575a3a0942da05898c05469f01113481029f8175a2c2dc0c90c8a4c055a9d00600212392d810d95e86c09505bc36121c9e5cb0a2c43ee201531a26fc2d48b886c23f03a23519ec532ae81b685329008d54ca3016b453c251acd48c6185110908b40bd02c36c036a3fa4102d02fcd3812923a64c0d1c8da1c067a4892703700182f80daa2e78c0a448e3de06b84dc4d01f45806f81b30f80e00c8ca6a9405e08a45b00493d31405b603a24002717e8ec068c6280e034d2dc2b80142fe1a80c20fc16200f0bf07c0135558be81b090219c4a3123a8406c0274ca036d0461200c52e50e40d887a056160680c88035025a5e843a05797820009a4a206d41205900e23f10c8045afb07005c112be2041cafc370b661422e859d10549829cd2d27206403356900f55e24d016d2283240ce0cf0080316b807e11c65aa14013182383802b8b94860360825f201233791481ab01c3bc0208bd48406283fd6f02035820900282f901c00516ba5e25828d4ea02b64ae0a817484d6c02d301a20c058a90c8408ac5e4408098a0d8082cd03628401dca0daf197355ea8812fa920cc40395f2c214dca243209ad51eb8006602595844317687c05c659186012a5d409016c22e17009252e2a6067c05926034e2503401269c8740491400c2613ce9c57b09cb4f4be806904995027ed5d0ea21f6a858102534fa7c00f3a9250c09d5400ac044ea64e2034f1166e0197056510019d7888011e89fdac12cf104df040624c784083937abe24a0a447a19a0526b208842e810447815c96a14ba9d0f300615de1a001a9249202d6c188ae10549bdc109be5922e01642064580d6c2105a012c9f5b0003d2192500962c84580c18d6a000016ba0aa02624f264859a9760280d447505005b66516803511c40e017e1ef0d42a0c6c3ce0102ba8680854498ed9ca62dd0d006455e1f836a829858028a354d60137a7b0380614574761146ba06901b25648001531fc5480b7455b4804889c910025a46cb1017d1055d0054d6d07024ee9092c01d93daf101a300738407755b13c130eb440f035313a15013c0117c42d186996c1606770260b073aa0a819d14819447355f0b806426701f01e35586585a20e82a809293c1ce059242da60232530148997172124063d432dc0468a584103380f08280d8ac025041716622415828bc2022d842432807723377c0a98b9b4805a0838b9024c3f2cf01a801910c026950ade060a41d5602304d0968146a591a805454a2cc0224b647d02f93a65305a608c0a809953a86006245fce011803aafd8165a03370483150880035c88dc311cc56e01017a8a95e001d45348c00ecb804101f4446d3800fad92c06b08aeb1000743b64103451840e0958225308052d609c0167c3f404007159e730127a7c1840b60fc95a14aa9e06411a957a0a816591264c008d6f01e0250975ab02b74560701899852a00b98f3912249e3c1ee10bf3910781401966982d181087405fe6a4c2034603e00807faac4dc0970113e003169dd6e088f5b4020113a842c007250c3700538541a7034302421802f9688a821502f48405367d13e192b44ee885809b503c07a824c2e04a69ac9c02993d8a2059591126c05c95f0e8060e6489b0aee31088805805d8f40ce85881e0204aecf00b252504b81162821400cd06a0ee0264a614402570baf5019503a3a4207d6890e11b6afce80012506c000dd24563420616a02e065a230d10aca336a0818a17019407513e25000d2b4844020c51e2080a4abe2746a90f724a007eae908012c58c2880de2a91b80c883c1f22006b389302c24024a84a92c1040049d6094013f0a506f1a4c2f0e280a82ae3b4029c8fc5c3420919540137586270d758465a40c60a590c05548745d03350783604a52be16002995f9b2062238d0600213150c043922f72c0299658a200603a632013700f170cf48748302b8c98a8e14865adc8018754270019885f1d020a140ae80298adc91121c056fd80762c0284050940aaa056e6f52a0a5b4b41c84d2aa80ec0ae0fd94c15de6c82e03300ba2d01868894602bd812a980146a494f02ce21eb5810401a8000cb02b912062647cbc02fb10e9e0110a155c80c509394e05267354a0af730e540125a5e1cc269d4d18206420d8ce020e21ef788dc87e84c03656105e0622414d2
private def patch24 := 0x86c98d7f0a5947b7682560103940395cbc7813a2e9df802327ba8e81ae37726c2635e437a21dcf09dd03f22e91e84af3f93d0519092b30260ce703b03e85d857815b3bb04c0920f8dd605c6d85b8048a29a1b824b0471ec3210849d014f00a6fe004139389060d25b52c1194c325c0014b7ab401dc6014186379a508c2019fb06029003e073033b67cae81cd31e19004e98f4ec0672be9d808582d18a01399ccb5401ddf788c06ce94a390819752e380f63a85f8035df09d438f80e81d09227ca20023203f4b407a06ee020028f9c21094f774b606388632600c8daf0a2186674531040948a8c00168bcc441074ce31a25565e2c301c279401863381e2d80fc117aec045a102ee0a3111376003b2e3a2c2021eb14614ce0aadd1b2865a9301fd2690b40ec1649620738aa566037e26f2a01e8aa00b806559643607f0595a1044812c53021c1631f81064de1e8048ae381d0aeb694508156356474016566cf405c2d349a02851655e047397ab8c0885c806c05b8cfcf212a86a08c01c71f27a8272dc7a00067469647026e6e03f84e036d5f00ce977238356c176a404141daa30162b274f00b31882da07dc0a99e0a8b626d00153188a200f4870b78082a5942800b0692e8821080208403b9cb87207ce7b01913454f2cd05c98578000541c410406eea3cc60376380e981d22531140e6ccf35207a878c5913482ab0981de1106440141bc1c207f44203702303f13485fa1240b80a05919bc22b2dbc9603911aee604c129c8c80e18f12c8022a7429403b63847201a124a59c01bdae2160532b25720b96050ce85ba9ca57c6f5c6f08003167ee6601a967c5584fe2ac78802fc35d4c2320d143a0278592b580ffa7982027dca94e0278634c1e01832b93f800232455c09797f86814d2911ef015b4fd0a809433d0840a19700fe05f876dbb02165f28001b818c4c40ec86488612de51677003c38d35801333c08400d59999c17640d86b036c266b101951f5570237d9910c0494935cb08ba5deb780512248c865058c85c37282f80d009a62a43805ab1221c0df88201c12dc975eb01f458c920491afa3ec04a0e0c7e030a8ba01014f5fc4a85bc8c81e4050d808d4020ac186e03323945e01b50bd37c03217921c040ab20c8210746f00816d2490d421c1263ec04eca4c0c09245d66a01801ff31805294d32605929343a029f4809301ad8a03100afc0fba806c60583e029222af080f5a9e4a4040966a4801764f24202924728d80dc2c61e00ce8a2916060c2417402993b6bf00c92895b009793b968168437cbd027a4dc0e00ce1148ac04656d8fc01922da4602303c2de8d9815b11c09d93293012be0a23c18985b05c01829bf1b80c4cba9c0051a9541a027e358d0804e9c28540d0c5a8c01004955c003003723d059b90519c2b7c32b1823b0a8c961ae83a44d05011d571809c518a20238c1ca150a91228d508a8a3c69c0b046f30405667091f
private def patch32 := 0xa110067c40ed4f941a12c0c6a5d01497780601af10f92c10c0990b80424e1802041422681053335738010708788202969a68003c0166df00c185cb040bf9058e613acb1c10
private def patch40 := 0x100505ce401a445f850430c1a228256551dd007aec942208b282c4782479ae248001d91d48012cffd3c02f96b8ea00718efcd8059a0390e02d2907000bf41312c0a2da1d0e40fb16f8860634e18820b2a5272b89ff1ee7a431251d06802c82032103a75cebb0a1c2591940239a74c0036ef493d0488092358499b9d79c120489036154288ab601577d02001923087580661ed89c13b8c865202c67186581023b84780439f203c081c24df400de69b2004fb3b04d810192f1e007b609a26014e766b68062b2e9540fd12728c037cef0ef0c2d2aab8863181d27c0e0c72cc406127b27b01a00a37e85eea9a1d031647d850077689dc4043838a1d01353685f008e1b632e08aa324b2143533c7286298a33400f753720a0200f189601c176647058da7c87822481ae001714b981c033d2833801e296e7b4108c1e2c6053ed2d56026c18f6182049fd060300907862067231a6e11767561302089da1e000d9a6bf0087c2881b19ea2736800f2b932f80ea1499bc1036e7d300c2e0747b85808eda0424edd21343776968fc125866ac780283a91742e742cc1e013ce1956114771c7e81cc01a8280fbc772f607ec7488302e363e6202108c20f41038a913214787f28402176a4a6820605447c2dd5578b01694a018c01cd6fc3381ab22e7281038619e805cec6c5601211d36801e322910007e1b7122034a522b802ba5a4d001e9149570053165c5e150aca8f303c023cc684a037d0f80ad18b97a156c93e0e096c684bc81f613f26c201c7ed7e024ab960a083f6c29a017305795c0d35470521200da85912ed0bb2384042b18b82aa4854b604aea1df603c83120b807131d69488656c36c0596ba00003953d86e01bf1f349000b1af86e141a1828812c75bc43819b8d97e008e557392240ccb88301c8622b10c5fb4048c02d579b9807227c00400e96927100572d27c406459e188067882576020c6367189181b8930072cb74e406a08e0bd036a42a25897ca1a6880095a38d806ac4b1a309e2636520199256248016196236006acf803010d60ab510473372600e08d48a6173c46863009a65071817020c66408956e22215900aa0f02ac40cdf81c28f73b02c304b3ac16fc5a4710218522cd8039b2223c0d74cb1ec04d8b1c3b03961042281b01ae20c2dacba17604f48f5a7032b136d2012c21c75025ad850fa05409fd1601e05da59043c3122600b64733bc1248c2c0400e660c3f00efacf3d80b4d1e20606cc4fc4c136f2060705a79910d42cac9b2b00122bf0ca025255a1201859ee39c0c6039b1c05129d4e801e6504c0819804e59c0d7877140261c780ce001b5f438050f8108a0017941b72039eb34600a9e48a81004c2d14ac0ce8b882a02f273a0d091f4e8d7883027d6c40d0c291fa014c9ddb309565a267853893178c2a3117a580188851f903352b61f112c20063c2c04caa0a05988781002d142a24008d2ca3740c8cbb86c12a2b20a5009c5b62100782117a82b98f702a02ccb1c0f0a4a2e6e9004d22876c67d94a8c81324a2d251a224d474012c25e17c0cc43a810157e0f58f
private def patch48 := 0xbfd5e28688fe3ec54010d15b94e11163ab42002c7a6f4807238c94031bcb7348057cf44a013d836b3084fcbf546c1029622a60756bf1b901fe8042e80d4b4e9ec052d81d782496de62500cc4418d0a3ba2721800220e85e0554f6417081f83a08825386c43c0ae5784f8060ea9688007461f5d81e0337338004c99e7823fb0041f03b530f420029bf86080599d9c120902481840ada77087003341926003f4aa66c01fb0350002ed5a73b08bec0e1d40da1bc962092e5acee007383228024918a3a44586041d217b2c54e7044434ceb8206ae31d82b39df1c606e88028b00a87fca88232a3c2ac2eb17eb4001b905055014c81e04820aad701010995e8c005f0e713b04273eeee01cab580e829c482e1e19142d96301677fe87025603a0d81059671240048ea21e02c563f220595b981fc1100eab7a0556f384d006a2f19782309f05380adde48c419541cc21043636cee0029b988c80239f9ade092e59c8e04941569581dfa778380372031f405fec7a1f01936893b11cab1f5d4051451666092c1291e04971ca7d023d000620098dee128163e61ac8042e0ad0b05c335a0ec01d9a1d0a011e54f2e03fc09327011183fc7023798455a075e912361c9f1d406006a40b13c12784017805ccec03f04a303a0501b22da83011d0f494c014c8af09049d1d23500e0bf90e832843d0be1264fad5b01ce7e46380b3ab1b48314922970018220f340c0d5688185822a99c0087045e3404eeee55009ed7d274924d849318105481c48085e671dd046f3fa0c0557b4f8201158e02e8047ce81bf043e262f0020da8f47004ade834c0422ed5a0049d05c0d815a3975bc0981e89760614e250f049c048238a08abc05030c101b3008ea0817404663609b85fb1028f80f9d7613617b4b7530000c80a1b04e9b947d40c453ccf41844a6c3c046e072c0024a0d31dc8a295dd1c040ebb29304174f89c81eeaf80280f8168a6607f0839ec112f7f25d021ca603102ae598c320842496000bb863052023e09b5143208ba0fc08849600503204514892488772840c4c0cda0166a112c104772f86c8c5ea96b640ddd53c1c187e95820026959d43818409ab48b2288d858091a3c80903d45d47302478c60b82fa126b981812ac4690c1553a3d823a9a3090910cd5b0e02aaeb1d400674857a889a3a878032346086a017eea1ea048717865009407ec900505ee296064a05ec401377e82c006eb519680411fb0c80194cf66d048c07840016739344c0afca7db82648a025d0a9161f2001d92f54ac00f1fc85c029cf6d3f04860fa60017838a38806e1c4bea1140c6e8802f66fc8d08f8bdd114108d3e09238e660c910c8a0d03300a7283b4c11ecaa0dc089c7ece70331688b70194b750c831ec30a1e01bcf8931047c07c8404fa3ae63410907b3d42844725ae13a8630098093257b9009ade007801aa8f2ef03d63d507021a04f75c22a4cc62212c6f84f704702f24f81d4b083802058efe0c1434f3c9a11071d38e8406bed37c204c00e46278c2da56024a78a288995b6c2240bc0bcd7e04ec566e8013d333850802346974008da8ca40538ded8d244c41a020159128b70040cbce200044fb4c3039a54ae688f2bd80cc4c85b714a04eee019c0425426ab05e0ad848412083d078008057315030f6f40404fc35487c04e5f48900820a240f0350652af816c3912042725df2a80730c686202a95992e817d10ab0c32041c82a1014f90fc023f738ba001d3a57541110a230818fa2f05e03e25922c8032bee01c0ccdad1b007d2b0046035a59af20017bec2304309e62d00600da52209687c43c023498206c0015025f002b69f6ca0c4e2dca681a42409580cb091d52074a83a22085b1838d80d0bdc0ac2d31a41a006cca6e040119752dd041fbc85d002a5a1ca808b46a0b102ce6c6bd80b0bde2842b209ed980758b991a03cd2531c0514a41b0402d55157e0510092e8005b4a56f8144ba13600979da890021af940203e74d8b7822107866404649861c03c4f28b4042748a24017db5257c05a93d58811aaf057404364265a89a4b1c5a40871d1ab428d450c0210903318280c537e7b00f81529fa08e61d49a020f6c2f90a330194400621c938c1778b5ce6040d356db01543981142221ceb9818a4670ca04300c4da0a0f1b263405c1eb1201122d164700fd3a97b093b38c50c06bde781c08dc10899037a6286a8006be10201009152c236be7ee5112350f978861c9e13845140d6876142e386f30b4c592ec01edaae2a827c9dd9ae08da14c7603ec5360481ff0b67d80f5cd73f227aa3e22210277bc00823388c2f026d9babbe18c64a0190433276be007dbc948804e1d6b0417bea84c309755cd4001553794ac312cc29ca0316eed2e01307a45e06279a20400369a3474119a0b70f04490f8ae014e05ab580015ec1740152e09eb01067ae34810d2b1a0c07b5d4a7007725722c00367a27c01d1a287e00fb937a2602648e2d4044914aa90204a592a0032d5755208b454403045d0c47980c5a3db28119c5200014b08faa6097e1738108f40f5bd0062d17d9c0572e00b404103bab68053b6783810c865312089865c4902b26d6a0015b193ad44e0d8487a202e3170b0c29002d202249a11280f2d5d85c069e8ae3c1b7a5fc7c81f719774c0ed16a0580596b761802f72d94f81fc27201809b135d1205daa6e3614482c26901e21be7d810b0db22e076a1e23803dd52848022597904030c8e19ae28be2444a04343ae338090bc23dc5100252a218428441102e669c9801fd8a97880aa9bc9a61076f38a6005f7a20912290df35810c8e990015948c27b041345c2c81d4815900aef45bc5404a8e4ce3044b22a740165a2b9f009ecbc584137abda58001679e128048b5286408e9d00f01092c5a58026072261861f19d18401d1e703008b40d475193e78c2501a4b270d006056e4e428a04348f118b41d660202a3c26c2805bfb00171662235022b4f94484afbba374109cf18f800b8f2c3d14500426a81dcaa7398080d8f43608646e853098e6371c00f7356758072db6376185e71022036161a38062485e3d80f215085a078a5b9fb029d618f4860897a5cc0135e2170134cd65e411023c96d815a0efadc026d88ca4073a5f620015577846060802b6a862a1df9a6002804eff02e66967c81af22a85801698dc90059ed902004273a40784343a05c80c483cd2803cae5130044e1a609800ebbb3d810111809212aeb067f03e44ce510129952b1c4229e209201f4f04370b1b25b42019d2c86b40775be2fe0134cb6310292411478104965b480c392e4621320e75340af069e15013b3820fc2b19ad9a0021a436f203276447205fb1d15a40eed510e2020aef07f044a03e4c006090bbd00e5d08bc00310ae67903675f815021898e0ec2d9cf2c4a0880260e71bb74ccaa815da9e8c821d9cf2c218367782c03a456c5205c3ada1c4309c80a7e01ac31ef5022a7088781e52881840f59398fa04f4a065f03f846c040c3ebbe08007dd4f4e62470782ae01a03e361813e35656c0695d414005fecb90903f83ec9405ca1fd7a0027dce2ba05087fa901c4516410021598c1f004017b4ac12fee5145033c60c7e82200fd044104c0730a0462e28b802e56982481dc9747c0305ce09980800828c0007b6dce501943221b008158e404117491eb5043a04873844cba847000cddd050087a3d06001e5686eb019daa47002649d391612c8e1d6e1bf04663a861d8fa1941098c88500588c7d8203c050a3d00f236a6100d6552b2404f4d216d0075698fc80ebb923b01080a6a1410a8ea900095d19b73856f2598f002ddb637e0558c99850418198aa80a5aa1a002a2db585004d6d257004302740c09ea25926010d8101820596c896100ee75e1181a0a3182843ddd612204d2dbca609f36aace80171a7b5c02bdabbb808480792608087622304eab89404295d5a4724838568ed0a3e6dc8881842e861c1050dc00c07e07f0f40bd246e8381ce2963ac0800a0d8e01c643ae503b14b89985f62033d8306825a8a04f0406b104191e89805b0ae604010e02f84c07b078d660b4a470fc020f8ce4740f2d1625804bc1bebc00ad65d0782141410d425018b43e113e32ee802a85031a80a7073b8c0aac64d442550d3cc80a89670b285779e196c4db05047e06d6a4d6e18fa718a501e38a27840ab5a908a0814710230076680fa8040a6ca6408c06ad820572cc92d01696f2b40068b6d6880c498d840351ad781001dd6f88b81eba410c804e536d201848370da089c48d530063a88a202e45292ec0104e74f30b435da5c80e1031b5020a5d21421424aca4301b267ce301cc29901408397841a178894887098072842818c98d9402cad808461016e904310ad1c36f8029b1e84c80502d5c603ace1886019a644f806138981ac06614dccc0074e847f01a91fd66819c2f12240fa0f61aa118ee788c10306bad9854f3443402e5822c16078e91c5c01b165eea0008b9e2640f3c5337c184e01415026f43737021303d180007dc99f80294e508a0c231143d81c92940cc22e51155003c283e940adc598da804db9e01c011dc7a1c24aeac62101aa6d4a782108a81c029f9aa868132abd61c040813a99020c81f3980fd4de964083e1b8a102624d525001d36167c10844908202b0e24dd0a99688528175b0e3e80b395db9e073e9b0cf02561a5550018a5da403064810700082e251a02336d23101741ae95c08a110cf4162a9edd0006c68ee5054531f5900f51019a60318d657e01b22b55e01ea152608232580440125ae389c03be4407d84593960c40fc8052c800aae0d240c0c0fa8001323561142dc95584e18180bd04026c3374480dab5e554097d73bb807544d1cd01a060afe809a1f7a9c086998b162436d94b3212771c2f012235a2b00ecd2707a0446d491f04131de2709763141700fb8e105405548e63b0acb64257805e38f2742e0cb93d007dc37d53008e7260b8164afe5340be80d4d2225e23acf095670c4002008c74182df5352480448ac2210c1016c3d80bd28a97c0329a6b4a16e87f9b30a9b530ff819825d6e80581be1a211fae248902ad5070200dbb604b00bc98482a03cadb8630ae26204280e4b740d80fd8b914a081c010a602c263a5b860809803803ec37d9c0220e201104101120b8d03b660540ff45da0806e8a3ca3040615e64846f975af44c509dc88026c76ea50383450b5010b2938d00239bda1604647fa74011170c030029b4e67410147613a4632b5101026e6746f01d823a028056cfad3417847ecdc140b14633015ca458802964cd50408122e46803f61428c00ad3515cc0dad0734a1086e207503824fa17800f3586000dd9391f4027625ac602b3644408077b48668081183b8417d850cf60056658e880133822f0245d96b8814a22529b03ff0787081fd1410dc0f84752900130e1463021d618d501e39e236426f1b704406c00c21600d5678d7841bb6a5080c240e4a604b6c993e13904b25881fd1261e00c157709e05e48261500746fe5d849936b44c05b8d9546280a24c4e02ca5d2a601ef19233c05407757a036c9ca550303438fe8017b6d4a826599f2fa1794718e90ab236d2a11b60fe7f006e1b490a07e45501b0c020c445018899b8980b0cc74aa0620b885401b35b90281fa1142dc2124aad7617a6734090b535483581580bc9d40fb4a9128044aaf1ff03d93107001f891230428f578b6814cace47903aa4345a01e514952c01513c4cc03b0d70ab0aaf6147981fd09227809f987274073a04dc402046aa170826b565800b318385207907604500486dc7f80481e8a680d650833c16a0a649e02543473985c1251318059cf3d1c0528b5d9203ca39a02859bab51740dbcd337c07041f5df01556dc238107b4e0340800e0cfe07da088ec08f26c48a81d81a84f42fac8414a03dc9aa400390298d6013baa27840cf13da740688a807702283433d01642fa2c00f64979e814e6c70e603d703c9b811131a56c0d804abf4260ab44a7030e518b589af215600059d8c3640136ac23612f25a87500833376242ad90cc3407a85ec9f0a4a66c1181ea8bc4ac0f603f24a05a27522603204b0c78147a428540c90cebfc07dc29c0302a62c52b89f28fc2440f78a08c007b8490bb125b61c9780a6033ac40e24a734604e0a31ec00226b29081ec8d83e00d68de36c1678a703b19126d01c0594a645a409e07ace607be384c0030f5840a01aaa076100e78d12880578792230318492cd01e403d4fc2e8cf09ae1388d385d003539b4900f2b115e80c909ac1c071c6ed530b7d348c288c2b552540ee8de02c1632ad43b03994182281f307c13c0695244a004467626003cb27071087cab1888012cff50401ca90e6401c311f4e013a9819680b7476c8021b8ce16603af2969e01610b894402a42956207c809c220373140e605e692d31c0ec0e5004079c4b8ba0b23548318955ad84c40571a1a3407a02f8f2020e65671852a30747806892149c04c82927413014d4c009c421f0b823f4e950c130ad10f100016a48481c1a113480d6d310b204e0c14ea0bd42302100cc3413a80f701212612ecd2cc00055644c98888b5b07803658a34c021cd6c0c1375306c705e193c35825ed70bae17540896b0801113568442b5d23c2ae16a21e05aa979b50b6a0e2e70142090994225dae8a2065e07a0703c9238598144b0217c0f5c241340624a7cc0039b0b2c1047a3591000ab8d345c06b48f0f60164620c680b1ac97c02085aa1a407465054022003cb2c00aead17a02d3c443ca14e2c208f02026621281a426e09c27b5941de0176c89810b7a27eca051f31e04c09197ca7002a27327a02d05a25100b83452e428d9443d80084d6823004469c7401ab87c7640ce8313ec047630a7503b0332238093b4b2f00d049c3b407165496703524b23281ea0700340e60db1d001c4cb55700e415f5100a7b1b5b80f4c2088016ea87c70029d39d110157a6c6dc2f045c1da05ccb006913643aead01c89e51000cd93b868071e7947a096b5150d845635311009213c3d2044ec744a08c860ed109b01a16044299a903e05ea34a1d08cd6629e80f903aa0c0d210aa8407960207a0b0f3d2de01380ed9680e74d90c2229c066980b923825800d0b2247002a84253e07840d8ca02b75927100c42a17f423511f49e12cab4dd000f469432012a30328c0dc50a00006fc5e150006a610cc80d7b330b80c05481980622a380301122714680d23340b02d48ffa64033ccd05e01b765e2e09b01f544c0948fd446038ec5d0e01454132c011402e9bc0bbcb9bf807642d4eb03bb1065e04ce9c69880e60b29ee0304b59ba103250d10807eb412200ad96700004ec7ce140223546de0511a1d8840e4007abc0086b49db09956620a01c59953a04a49699b0011496e38097e63e870061aec6bc0c513d88604a4be83b00604432901d510e2d82dc8f98360356ca4300b544385481b68456402005a087247543b8c10312420bc01c504756007a98c8063158cf85d002e1df4785591e37bc0e9c3d9dc0374c8816027a41afc81bc0ce5ac02785651e46e22ed7903b50120c056929041007016733420e89ae24026e1e12288903312240cf0ebab406828b0a40b8533a4f85571a58102d3086b400372c689002f919cfd81732036a40700f1488007ace078085567224819d23a1680ba14a0200152cc4b8005c12746813dacf3380e9c0818c04125965201206368705b90935ac0e688698200decc89c00935f8bc819b8dc6e8059975af20306c88240324258e0000a31b48c06511844a1236c610b02090d13100ae2e06280100ce4da044c52e490ae2254fb006cb1f3d02ced120fe12deba17101f4604450095015a0429cd49ad005cca1c410b783483885ad1e329403f53dc0817304701801cf5fe6e00d33023f0218580ab223786ce47037711ca2812708c91c04559112606764c59203912601e05870af7604e70638a6063a6d18002f5478990086b231d840603cd061710568130368132b080eb306118244d9204e03fe44254002b64e4e01b80cc51c6d90e38bc101cca83702c4336f105a59bc4580dcc9ca2005409358a026a49ada004d2f55940c60f22b006508a878011f47111059b21903442ad8722e067c6d9360b3104cd809001e3880044d8f0c6025c9aa0000ad4371b08e92a46880c99150f003286ba48139a0021201910cd6dc0e60388c203dab752001862253281ba9821700015772de02065c26411cd60219800031e2bc0e442696014166862f0b792b24e80002f55680874dec400564a6c40030c3eca5852999885c4d94d28da03e4b90ea01135f69700a83130f8a080f2c90164a6a56101463b52001622265ec002d9007c041ab312103663125c01b491c46c4e3c62836043eb70b5026f0e7170033ae25e40e30601020492b482400f26340e01579ec6ec2bd490b9a0520a351500764f6fa80e32ce54028e96b0d8128ac44650a7657236816a81f7d82e3066824000ac4cd6013910537856fa6f02041058e86a14a0821e4014360279056f2484500d28622de0106c44d20b770488585bd0c239c2bd126156153038210032241a5b81649ce6bc0b686c3ce00eec2cee036d0a4928077b15068066d7e1321376b195a03352dcab813c1f574c046d13c3800e8bfd1b02be4d879002dae25a40cc4c229c0264a6dc000dc5fc8701b98ab3f00c1d1c8a004f67f5ca003f17938804614699004ad0744a02ba58a530357238968122ac91282b453297602701466a12964c0a7019a9c73d8047143baa00aa82230120a5bc3301bb8dd3282b113d09001a0c30b303760d4770490a8e7300bfcc7b1c164a5a16b01505b2a900272428440c511184e021cb25800ab950208814e8f281007f86148a06826390f010d32127019020d1840b549f3a206f83d8222b2041e0e010d2b549402e8c54a613e8a259200ad6220d011f9eb7b8089043478062c7592c01942672784013023d408bd5f9b845ee5d99d00235cea708ea28768400bd4f38613a2acd6000d761c0a81959cb3f021bd8516602a26964000ea4d4f5810cad219023b024cd4004ac2ca4105f61455019615b5642c1d1094615689f80303760c06481b016323800a57da0c0314b59300b6719a7c80a617092c0c388e33206e83c08503720746d801930e07821ed8511e06647884800305e68f019a19445c2d84a097206f42d05900e15acaf016b89f7700d08d6958065614987000857ac980f3021920098138aae16ee090ab036e1b85c843f28175c2dec218d000f61f269032c3c04681769dc5700ca005310146e9858c00d507933811a8058c0266cd8c580064a91b101a95d05104bd22b7f420f5848d20370ad5570a295706a840f2f541409155c094068057115008f5baa5016aa551080d643e2380014c200100763d51700f71fa7e02b81238d025869940b008e6064784310f198009b8efb9600f003e6601095fe1a05aa0dc44422e98187a461e4418a00ff594b0042619f91047249d470047cab8b8034e3060600558e69780d18bf170157e9050702b646e9680e115a8cc09095713c01148a60c026249ab980b08609582ac9358c606287ec5b029215cfe09a398e1300c00f3a1c06420b181025c5482391b107c3700330bec8c016ebf08900365ca9000282f53640dc02603613ba869e322f245010019e9a3110076d37b3805ea521901a7251c528c720d59640c3cfe092207ebf8650b4e15c8a01b08e72502da40512204123c62a029e4d45b00e6a2e75c0b45210fe0172bd0b00b552841709851fd0b0044164292113a0465d11145e62c816d23129c054d7608e01a4be014096e1cd2400592f12e401d0334b8363a75c47008d5c486040e0d89600c5099abe02b4ba0690ad24645d804629f66428e829c3a001abd0a603611843388929b18ac04903a4a604fea08341245322f785a710d31407d14ba7603fcafc5c18935ec0b80e527463402a57a800164e4294300d35ae8e015226415429c4ecb6a02ccb7ca100cc5ba83051e25d58807f55f0520054ae16c01d157c6d00e11e47e80a09351b203ee10e2e00e75d84981831cc3a82d6c630d014e69dcc801ba36b0684fd29f4500c4ce19780444ab40c08525d067044b2f1004295539a20036eb347802ba494160176a012e80ce8b093e04ee545e000ec4e6dc8165a341f828755683626aa3706d022620f08803a2ef12c037d51af8053e6a5a201b619f1a10231bb8a001857782830bc4aa47035204a5f84252a95e02d642a0de063c690a6001d55cb781640bc6ec0aa82cbae0676478db0a2922b058058adc39c08cd4f08e00d8b80da00c75c260007c2b156409ad0131a0026bb03203073a44b8153a5200c0214ddc480438a9859095a2171d00a12187b401b93e35a11e2b941b03461fe4c807e2d637c01694035006a825821023c476ba817120921004685d48a05da5c55a0ab345a6c806022d7a80629668ea4376b0c5300de524c381732070040ad91b91a058273155005b5ce0e0d710466782a293101e22bc5f62209e450e9e00f91dc7782c3cdc0f8012cb905e0a125481b0118a960f807d94f9ba111caf937024a49ca201a78821340d205992c0078b8c7a028747a8509769f60402cb811a3c057c8c0040aa738aba81562410380c0488ab00290af10b0a05430d684379ef8200c9cb5120246c6f9cb031831c5381a682e15c09f532820112ab7886029d234e0051526d4802b59048fa24c68f934007f46eee005480291c0221661f2069223c3402055423400270289200bacf60be21146d21b00f55ae3b0517a2160c07213f2920168b6c120287408a805a30740002ca8a58e2118caf517033a06a6688c925e638049d163a4035ca7d07098f430e6016610364428ed408f6103e3d63d0a7d1c2ea81109fe69409410e2d202e0895c9011032b0c812a0237cc0c509820a03828cda603421220a043d1338d02d0c3a81a119816a4000ca52ab4815b1cb51403ed5aa34035e23a25031630626855a1bc55001816b8dc01bc3a23809265924c817c85f5982cac451e41264b2c0302e43c03b816f9ec04c4cdc71078160c6787403381424890a9a9650404fd638b805de0e17002f53446b8164a0122828bd408be1542884c9024d4c467858798a07c4ce05c858062854cbf03112fc22813d1826986c30a51d41186b308e084657e7b00ea1c676c0828d53a606385386612b03f87600998e08b0291d341420376a84b200ec596048105a822f46b4cf410c045a9e08a027d160e601052733e00a2c5e382038c3ae11021051219007d2c12bc0cdc0486000a4a256d031f16a74004d21177c0a34de2d8166808c6c032e06056814388e71401f9063c414fe429bb017256a1b817c97e3340421618ac028caf01b02fb332280cc1ab01480ca47384c14181b9ff0a27354de0c8328955007e021c0c029caacd700d758a1d00a180d8a806515195e161a5844522274c66f853884573c21f16211c030e6a5f00b191a46b000a26b62c08bd3884002f68dd9c
private def patch56 := 0x15c959c0011f8d1aaa01470093b0c12408f600e3aceafc27e9f909e0154ff9160007804538565875bac0110a1e4a1458e55c8023c34f7b849f3c862c30550eb2219122047c01ee7b45004593f602c03fdf61a218ae7a85a0bc40372a018a37029c105536970006ae79db01a03b17885ec972878304d2a20e085e6717703016e44182368de27c2201bb41a06e6a65e804622406c01aa33b0281120762b6388026d7c034d572f10a2c16a1446a49a6374260ac958b01582917c80a7bbe3d40c28eccf20778a9cbf03506146d05b381598c0cf5891ae02c8ecc4d043d2560700a8a72a7c04d9a83e208564b10400877587c80f3b990a00ce14cb861602a260301686a6e7086c96cb740665644b007f82198f03735a4288007ba23f002756e4b401a6066e801ff67eda0030a15ae00c09920d627d2818b00b724e0c18023988b4810b03407c06c00524003fa2ea97819f20283005c50654e0848090a702fa63052020c8e434004adc79cc08142e91c041e0c64e84ffb316a42a644252e1824398bd01dc696bb9483b9020c201185c2828260b4c5011e3155f05b6aaa0082ff47f1f84696ab10802f93b319000b3406fc300c7918c02ceb76221ad00073981303411e40bed3ab8017f6318b201221bd5f0969303188a04dbb18407667e49a026a534f9815a1bf9042e510621426da9b82208e26e0110110a449000ccd312b800c8292b7033d35aec0515a6a8744741a5810079804d2203b001aaf819aa0f6380b29661ec27267b47a097768a5601e411d1c408fc7a4e004e2c082902e15822104d033c1202cb83dbec0018cbd420bb12be2c01d08c04f8227458d360338b29c40b7823cb7006434121c0cec043a422b28564203b204a2c89322e713c0bfd3f84c05067fdf409180414400878fca080b61449de14d8b780f09705f0ab01ba1b026c04810747e07343949302b619d0c00ea26d7980ab133ac4143abc4630a3e4d2dd059ba191b4217512c6806745d968032b204d1989e3190e80e48630d4072c1746800256443089a99c92bc0941631ac16026b59508fa6381c0161a8824821356a32a1012c7c3801da490f601608467f84e005197000b8c2cd708e20b337059a9e6028019d7e20407001541b011e29f2a80b816d91c01c941bb000a8c342613002d2c7813f21c66c06997506026de0b8b5137114c4000432767580c14ee22826546510501bc4ced90018adf4b005992b3a806d00c49303401f49001b38531506d50631800088b80f903253602200bda8263c26e5658b00580898d008ba476f184ac2d917825d166182013835a4903520fa0681a20fb1542c5ccf0ac008e0ce46001702723012a2434c407d80bc2e050c7f95001705823a856a96a570032d07bcc01a2af8ef01a65584d810ba7c3082ba0b2256045e1c9f502654a40b84230c18c8013d55a28041e779a9
private def patch64 := 0x4bb9d820115d058d8091e0f03504061cf0e863f12128830b4c0af208ac355101aa826152020b13c36c0749b91ac0280df4a510316ec7b09672c262c0b897a104018cd554002fb4c4d685e11821e4063199a7407963f8a700446ae038574a811d405456caf0211ec748f11422f923019f13649845cd7417604fe771b909265ca0b814ea5c00c28ccda3ba25b218dae00f05bc4b806dacc08c0ae9020e6053c32dab
private def patch72 := 0x2fe2b77480cfbf05b011c11c92a095e3cc7602b16871702441da0e810187548c0610e98280aaf4f758020a8b28cc0761b647e075e18a8f14045be0e00a54051b02d55bc04e03d6f416e0460078d991b62019f40dd44755418ae2b5bf09622d58f052fbb15740ea58922619242804913056d4b502438443f80f5c23cac046ef091c02b75b92e0c9d17ec4c47a1ed9600118fdc5b0347666bb023305b5ac32041084e08c26b829039360c8b00eab9071045c9dd2d6054ee50d600373a17e01213b41742421ef01c08ac64094244d002b301d3ae33d82004c0e064190d522e037e3b9210071bd82681134c618e08d00f80b001465f2686300cb2402c81a198425a6512b00810649250092b438780509dc9e612c0cb62c043133c5d81929f5960024574ce01066ea14c02863ef4b8521b893100d9d243e007b69a89813e628ae102228b20dc0069db194084e6105e03a25542581928259e00aeda31ec04a8c9dbd0318592d10144b474f0309058a10008c9fe9309e27125c02150f11c40740e456600d0e74ed042b03c5289eaa38228011073dc208520f07902956a03205ab814908108082070083c07cd9028630d46055a055a48213dcc9224410d216e041325c0d840235d6800ea932062056cc691e03ab4984081e20f46740ed118144373c095de0af653ed401482f561c50047c12a068eab4b203fc1f03b01fe09627403f1b81d40598b5d5f0b684cc86812f32243c0afd21c08068aa705103db2945404989a4a5c09a59181c07bc014f0010466eb881003313f409093d4080302d488702e9285168135b170900d790ba9200fcd74a001df5d2d5007d2e678003c9723c6172e7b477018d56afc05c81e41e448a890cdc00d0d3884009e67887859296576407511346212c0aa1ec02dc54c4f80b433108805c59705423ee3226d1af43d0d9805e80aa40013d9c93007385301003ac1243804133370600c8d1c1d403ca0326c036b3883c0043b1a4000ad53e25a173c12885038f05c7780722797f80378024fc02b08562d01d61d92d805eb220d027096d28c1594a2c03000e60c9301322097782db8bd0fe3100116780a3d5aa02016727b1d42be52a02a0190c091601c75f20501a304f5ec06516f27003e8879f8020c3b5070108a7d660008904c5e0208afd91010660e5781b49521b00c890400223a807a5003731c45784c9aed30c0b612e82206f03780301451c12e019e06758824547ccae01c8b4d4a0a5b53463805993d9480b904db8206bc48c110abe01aef81b406d19402b4f7c3c009eb752003521ea6689979aa1880aa0ff2d82190b6d10035016a6d817081e6cc007d711e6030e9e598031d37c178ca02d73300795539fc036e7c1ec01a02c50f010b83986008994d8ce14a69b4f3023952013019e91c1a809693d0f80478369fe00ca5bc0200bb1da7e02b8cf6926229252227033e17438047e2ac4cc2c0490a6e04c26b9aa0a194c296015422d0d421856716803f88599a01c20a30e017e06054c0044cf42605c4111720b2b1924480692606602bd851a9006185a42600b957e5700b32b309c02196303c022ca98fe
private def patch80 := 0x11d07c13010178103059f17ab342c95d410e07aecb82103ae6808601cc3156bc086def2d6082025651049b35803813d3d847c0c0d96446096a1fc560bc866a570224a7444062b0fee4402e476321008082a72804ec1b190105571076078a6ba6f024b73af50159b6f7f00f5cb3cdc04bc25f1c038c6be6889133dc56804fc1be780956288c902267ee14862ea224f80db1bb95412defa18921d976ef08223a2c5dc4ab972d0413e0ffc18098832d92804140d40c2a6d28d9e13e6f45970c633a2bb80d60bbcc423d5fd2b821c4fe95d02787c21c820da087a02dd54d4861452e260d04a61985c8050c150c804e6078a804c6f4532041f5766700a23b97d830c87bc2632ba17b36008e7fea18155bcf0b825f9ecb44067004ad60957263978c71174cb811014706809561440004504da0d01da2c675c0769fe0ec0664e500b04504ce3f08174044780ff17800404705db0e0b9f696240099b6b97010f9401780180e961a002b7c4d0802a186cac0715fe0e616d2dc00803926a428054f3cd1a8123ca91d8085e6b1e30c403acd78d1c1f8bd8065a000fa08da8540202a575ca7824297e3c42329fb2860524ed5470c932b03f8098ad3b18115505a6c163ab125102fc61f12860e95d8300bc9d487a003f0249001b505d9385ea2fd3e82e057db8007c0a15c50c783b032023e9be2280e3d8aaf4083eaac4e03a26488d010d3359740815a9c88011d01c0b0383600d702451552c41099479880005010a113775730684093a382c01b2028ec181a59215043f110f4021e93b7580581b9478078cb7d64043e4d20805f723e77c0651e830222cc5af1c02dd1d772092c8ccc1c2049f5a9e060e4a6d002287bc0a82490f708011d437ac80782606580b4446b3d00763f047c003d8f524391054024048d1e450824392c2c81220a088a190c4a0ab00ea5a35e06468f91642fad6e8f2169cd65070c8c0f865806a212c0800adfa1fc08689ac2b045c40e2d061f24d2844885ed03402aaeedb603126170002288576d00559fa800126af656403cf0592f80dbb907d028b9daad2191241c8003c543f0b005e35a95827c8ffdde2324ea9cc01724117d81aa8e2aac063d49598279cbec56001b4597d80953299ec31482bb58075ab15a209aa3c17e80c524eb9003c5dfb6807cab70820c4e2eebf0183b5463804e5f223c08ae824100a527961585bd931a300d41144da08ae8202812407906b819285cb08aac1ac3ac06b4d6811048c0d21f01e02f8388233ced612190e0f4b910547d6888114270af80e9d8c12409142202901b87ca1381a425f958642950d940430de5ed01536d51801ba18b9fc0b2dcf8f808d24214003014474a01c72e26680d0849d6006d00629d02247a02e8015b4b9700c505bd8618ae3458301e77968e00023f418c270d56d6215ac156db02317981e81193ca228264915dce068ed783302581c97c06340b652811310788218fe0f8ce0c0b1190702139c26741110d3ac418d4505080a8b694f98139b766d80af8a85a804048a2d70b313714a80463eb32404d03de3601aad325102ff6bcad8016b3c98c0471f584a02c6313160c284a05d0191874ae00f457006c28229950a01297b88580b3be4100020896e2e06d43f68d048000818017102ab4427bd65526059a0aad80451104c181faaae14c065def07e05a0e38b901f87a00f05bab340c80e8933be0041a96ac0034169c6f849e3df35011d8860ba03c635b06035c2a54509363a04b00cb9a1a8e029e0c31603d63a103813d33183c0811d9a8406709625101ee0f98281073c722c0d819c98403dad3620036c5a0e10107aa0a782671125bc08e44443100437c2700182ab38d8113843aee18ee21c6804730bc5f84a3bd34201114fc0300028f9c5b01b42a97f800a3e712c113ca4a84168c412980a8270cae05dd8a59340ce144c5a0134f84b3147414c2a0065259b5c0e3d8981c166acd147042a44c640c4918ec140ed1758e402d02f30c0c394123e812b3af2342f4d6404a039a9deb604363769e8082bd63b80529ed0ea02def600000d226b86042abad69c0b75b6a400586db94904403ea12801dbdf2b807cc63df815e0d951602d470802806b3df1b409b815dce180a3f5ec00975056280393dc2f8518404a1e057ae248a01817a60a01a3b430380ab5c49b0085c8589610847be0e823604a27002d9ef0140668a7a162299601108cb8bd3188441183ce80148f782003c54a8d800b43c840807ddae3e807f4a140d137f339298209a154e825494fd5808c8280cf08310438881ee2ae1580a51bb2aa089e5a0ea022c7680e8135989b4011985015a05a4df82601f577c350126bab09010651f11a041c4feeb02245f5270488bd52302939acb9800e6f54c80b9d5d06d81a91959bc2191e91c6158edfc6803f748e9e19fe1bd6c44a61c88c408047b18600d665f2688cc2a9a6c2c40b5d3007e06f9c308c45874e01c71df8ac0e987848e156423ecb03f106b0000533b35c40931d38140710b992603336589180473d704c09f1cb8f406bec54fa090d5155a04ec38768021d54dd6008328aca604164148c0066bc4478212c5a614022a4b700038a4170c05e3ab52d40801c2b1a087a72002031b1155000843ab5d80ef4294680024f540c0bca39ef50403bd50145034c2b3a01caec961096332377810a39452c0f88e8b8a078cae07808432a37f81fba710000fd93907a01bab7a8502ce2bf578c583c246c1154970ce038ceec8902ce6de5b80393c543010946eb2418726210304600381e81b0b1c0c80f2010c4a0680ab1e7087e7a23181e217482c0fb929a3608bc26838034a0f542022814b1780789db014077694d9c0be54f06881e621c6c02e9531b6025c0316b2039b2911d05913450b80bf197aca18786bc540bc456a0404b7ba854410dce181c13245ceeb02da6d04880debb826000a99548e1246cfe28038a5d46381cd24a7480e6130b82017e522fa03ee4e60d813d2fa8683120b502203d8c622e042a27aae862d09606c50650c8361242f2053008d7983c89123a41f8087589c4800de2b30300bc4c75e8131933b3801410edaa012479ae209fa74a7000b3a4caf00b3165c322542b7221036a2db2a89452e688c11482a19e013ae897f03f84b23a862810a1f02c21a612002e6eb921041b3fa5c01d3ac43402fc43abce0724b58ea091575aa3806c243b180f604dc0c064a746680c4d2542880712c1a342f494b0c8052496279007a7847000f83a633811443f96803d8eac8a014c58f408101b676b82df97a8aa00d4f245312eb6a860018db36358279181c7816607da520a115a32c821a14046c0e85670c623b2de19703ee02cf2004e3478680ea8a243e02aeec500014f77a35021b1872940e0d6f1c614b0b7a360ba90b1188075bc307010350e0381462e6064001d3497402031406644d5d2a40001067bad913a925510008094ebbc0bec49d380506d814c08c255949021a18b1ec0c117a35605e0ca5570b136627182128ae59c0b15a4a7005c0b99de02fa4952381faa254082fb4ad376088a340bc09ff7109e804ab2e8bc0f254613a150a9e2640138720bf018a29f7ec0031d3a9402beec8bc1376564b58028b9c5bc4e0d708e2187c4c48b03c15047b82031c2508226566cf80654ca80f10d777c0a00933a54c01050c327e17aa529dd041c3a04b84c6801bb40230a55dc05f8b7dc503334591581083894480d1965b120706b781b03795ce2a007439a5800dbd75160187c1d4e500507725d860e1255481080d995c013890eba01054156400b7bb100007653052c08843b43308be5913d00d3a7ca440cc0b84cc0704b58a801ff7246f81a821a8680ba9a2176082e5194e02a86d02d852537645c01050dd8c05e8b19e304420b04e861a80d4300261c92ec0204e951c03b051a7a821a05b42c05391157407889d0e302e75f8d2016724f93c0c8d920c007be9508e019f6051a81e28c17e80521d615a18386f03c03c3404ca00163b33042095dc09204f0d950b03b152462013db6d3284f8d0c24200a6eb8e10a556a6b80e100805240309da02e17ec4159f040f30492810ab8d1c80278fd59016fca5960042d2a42e893527a970092d0dd1c07a897c47004e0037800bcb9c3b0254dce20c0792719a603b73b4dc017b30c57404846cdd000b6ec0a4141535c550097bac08c693db89dc08541490e132c5d2a806080805a80101d618e1494df0600ab70a95281c785d8a80ea40942206e89ed8f0b145fca182041734d82c5d6a32a080a7789a29173c363021c8321140fac4136a01ecea4a8032b62417821a0c31fc0384c55b005dcce000080c7585682198c8220073dadb380190ea8aa0c08268a985d1a9d1640fb82d35c0126eb087042702a8400303984c8070c115b2148a81291032e616398049bac17c0b799e0a20562d389b035f58a8d053eb612b410d008002029a232e102520fb5e0418af19244895bf81c082467864113b738660006ba13a027f41259a27fc794120c2b09c6301eba3c2100d357396c151692a5b08ec71e9b092c3692fc25994bcec01f0e940b00fd4495704f338a16830b42f1281494d454e03d447e37847eb9d32c2629434f2085a2882b0016676fa81741ee94c0a8188b2403aadc939040f3243f8067b7c5c400dc415ca081416954041928a590016293a040bad960262486d395312e8562eb8066b497600d3565a2c07b2131ba0ba14c88c810837c0d00dd13f2c001d8e292e037e344fc80a2b65640299538c9a079a888f704280ba3b819faa26100aad57402184c2f45302226b49f8167b2343850707699004d87ae8103e34221905bda4a64c0f31022580200e7075041426c5e84213a014c28ada8a9803fcdd4c801fd6f62b02100632b8082d843d0074c76da1000a6f2b380de870b3001400cdbe15064169d0aa454903050eb6839c0fa0fb07c12dcd25b300df0076e01e612c6a02df9489f604dcb69ee00297207f011536a2b0038dcc8c423e0512b801fe1ef5e01ad8f88c00f890081a03fcd4d5c0a71333468104b6b3982b3d9702c08401246203a2030fa013c3453dc0299cb91206d69817e09f700560020e8ac0544571bda3627f4660a400b0670ed80d036850402f8b1594007ed719d02e85b8be052985aaa80469c88581584c8ce2024b6ba3500542ee8bc8a7d8baa60712a30740be73aa4a011db620c40fb8e18e601dcd41a902fc1df32855cb311446abd2ec4c066aaed3604121924a84abb655740e9d2f03606c8ad01b02f613d3505cf88f7a007818bb9c253cc455801d53195501601fd9240ab5998c80374416bd041319c128d223315884a4d8ca9a01f8e18d501941cf6185702e35a00799b908207dc6b8880230652c18563ac56d02dd54d10606283be530a4a6aa4b00899deaac4ef9149102526cd4c704101aa2881f91a20200699bb17c17ee1a13900ef593210000b0284c10344815c0054e1cd802f932f23016a30445400b131d0217628ccc000466ee98814433e0e44ca137b5c07b074cc60126662e40175afc3c44429b32ae03dad750010e337559010b35d2c010400c8b60384da0ec03250e524851d20f9b40fb889a4617e631d280b4f3daf0803f187af02c7d7287a03e0372b11c062140489ce2433ac09e59622207668cc4e0bd23a66b81653034600ea92203e262aba08a03fb25e57057aacd56c0ed1158e41466d507503ba4027601422b679005d49c57007b41897001cf6d80901c126d31c405c5ad9607dc60c3302ab6386a00353861600ebd0c1c006060da5613305944d097f9958dc0c5ce742a0242df47002781534689a52b31084ffc738cc05f65d23e033c0531701ba0a37ec2818cbd2000fc3c2c400b270204803eb7d2c80dad449040056df4b8003c5272d09fa92123c0fe42e1b617e63a4dc0bd023aaa0119b443400f50b3a3e07b22bd5402b46265b81fc0a23380facb08c016baa4c9001a93914905b72811700ec0dc28e061ab748009474bf34018f2d201c0621b680607f03947303fc07848006b3077b44d54f637e036ed84a003fe0581780d4b106f80b6c6f4b64010dc8e50383426a70058b7235008104fd4406be8219a029c5d6b281da0c76480cb8c9c0e46744ca1308e24df3105eb90e49829e1901c417821657d02ec508d5819a95e834224da230437f20581d08976ec3801bba690080a3d891d605e2b311d01266e00601e29cf05800b979bfe053800e7502376784c81f012535403c056d7407dc28cb303a5298c0800237417c0ba97505806a6a3c2e096f2db5080b8b266580069ba04210c8d494f12036923a85e41b700800c1a72b21594bacf102c042b0a84972239e00de09fb8c06b685d7c03900dedf0434b6f2000be4a2c6420aa23aba017408d57850397da100069b712c075022d96082e47d3981ba0c376c2130b155607305218f005e6e008843d3525040c48a3c4007dc20c3b03ed0bc3d01f708308c2295b29b804f41f67908016b0948060882adc01f94fc7815320ba6e03eb1601200913661c80e09149d2235e226a503e02422f85d59eb2200c810c37e07bc148ef00086da1585f585811c07f97db3801f0d154f00bc6cc5205ec9450fc2fa81d06c25aaba84213c3060a70158aff0980e2d039f8070a8c08c029a6141d84ebb4a17c222079d6005b04d63f08e569a9781ae11f7740b65710f815385965202456367b01eb85c3d00add7719207aa0d8fe033d2f6f201cb0086800f4ca107a14b2c8419032e5265b8c7a083ab80f58930480268ccd5f0b1f450d085bf20543446e9a48a81536b753903ca18a84852530c4600df5178ec0512c0cb400a52b550016d2c144c0bd16488c131a84665015c6ac1b81f00450940a38224cc15c68c5d30bae012b389d11e400c2e68733021018d19360ba92e29080e9b411480c2d5a0300594b80880bb535021814f11695026499826a01fc6f28903d51f813805fb5e02c056d972a203b6c495f00134972e01862a6314025585b6c0490ab5c7020821d4101ee0420800bf55e096078a25110019668662811db230702f50189840030d7809030356c0b08ce3480f86e58f215a07a23f84d02471253b819da7828808d58d98807b21741000764373680f33342980e84dd98c1034ac61801ab1d94908d32558e823d992ae6060a3721c183732948812eac96282f002a22a07a604c9c0383422190536b0b0400ad87fc8a0624a8c40039f178b48189aa11804f0c8998c319cd586f026d43d0d01dd0b84700da11e87e04b64b263107c5f2e301d293a4c00f4c0a0dc008a65a8e0abb0a72409b616065c0f10051e8120083e6800a368e7e081d8d5a8c0a016d27003fcc09550ba631a69046fb48394004d224ac076a5e01803c523c1280e5034a3404f59f1e2072c27172034b014f00192a783602f345e8460234d14d403cd16224016d28559407f192166071c52956032c486a085a92462ac28ad8c8f816a09444e020c4271c89aba45148070c6451005bcae8a800e047b288513afa4d00780fbc9c1412c50f308375a2f589c79d521c2ee8a008a03c0c313c01dc0754301c79d32380aa954ab607564091409e14eb0581d896a0a00bcd5700207863588618dd3e1368d7faa30e40d70e7aba075e2891902f60190e8119b043c00e44482d804a8c1c270b970dab0803a34338c226d7a37205d89d1550bc900a060154adc1cc0494ea4e0046ab159000af1574e015aad60b84af96318c07900340309b740b26806631d59828bceb480012ed24900b0f2c2f604ed25e8600b553f2c202b4ad5ed099066e1c0068ae17284ef06f91807346a019039d2448d8093b420b40601862b816ce834b103bf10647012984c988453d9a996026e57a83036240c71019d1f15ac2eac1aa28035ac095c02036360701db0dc2cc08d477cc80332af5d00af55324880839c79b8058cafcf803a6c84920b82092bb00553440fc0a516e0f0026eba1aa0b723ce5f8c0ba808844b807243020fecf8ba0347326c70023a0c9700d710b93a176e128af038c2609780362469040e383b2a81144c416d13ab2682801db8ca1002a516b12c01609a62b02ef366ee0445b3d2a44ca43cbc61052d08380988031430137a8c67000e996a22076e2b013001168205015421d75c0dd061af614e6b291f0a361f52d81bb9de11c2ed454026153ead1110b703d03a017c9d96e80501990dc05f46c5cc03514186a8433931a1c0c810c29e05a09218a00a65c6d885c28f85040ea42c1b0075a3b4120a044dcf5019387277008bc494be050eaa14a02485da5f85d68862882bc0ac3dc0338c8870035f35c98809fb300900da8f48de0176c891919712713b009aa7e82824d59419817503f8360192407200475b3128c00b13bc3200161ee8e00cf66c0b01869c16a022356fb60021ccc80f00e921d4180db31234405b59402437185e8930a0d6083501b39435700b407f41e0152c950001692653a855f2116fc0c5819bca03dcc302b012d2733c05d588c03828617e11003207324f03683ba39889c2ba7286aa55d8040118b4db90af84a29201260a1938651d1dc541290c9c500b6f3940980fba587c80ddcbf9dc071c59c1b13882d2510086b1e3b40e747613406ae7f02101611933d01860687980cd4f5a6c06cc4a55802285b68b0541acd00406fd89018065889cd903982224485ad8d15fc01a86750811ecc253d036c3900b05cc8f92500ce838b6606f06807601416443e0117ae3370294d6f1180164c214702bc54839891981594c2e841711c07060fd2e023236d1405d201c0d0072550b70061697c2e0a96574458017b1844805cd84a0406b22f97d0afb0caf6897e0037b005b503c6c12cac68830ab237ef181a815957c0e682296a066c88c3402a7524878154aae0880e603897214da791fa039414464085630f4880e0806a46005c82e43025f49ede085194e9c82de48422e00c29f2020374054a3054898c81802c44e4fe172c1c4b900685faab81bc8414e00299134680720104e2002f64e37016626a4780d90e10900226c841202ae54c07018a94c6c40d18ff0b011ac93a1b0a5258083857a90e7700a9d4f97804be2723a010d5e6ab003631c3400e64010d802dc9ddec036f2948001c48053c82e487600417300506c09ff3cb0e81c59190c00c4d169b010a4c8c320abb52a2a09be9581ac0e407009c32846ca4f01396301c01bb0df4542dfc22a1a06ec5dc3500c96049600bf9bc9100ab4d6bc00688780c302773caf40126ad21344b3ccab9e069c0c97b02945580801619317c822658b98006e85cc03104d622778177a621842e08958c406ea5b8120ac633ee8005ba9a7600b5466be401e867a56019430f2585748d87840cad0890007183383001c35f62e0489b1604800dd2043803e4b94cc036524e8b04d82fa290053187882032abf0bf01e04cee7044eb1a1482c309f3540410a6980034e320820dbe8bb36c085d0cbe0048e8a5d002035ce17051c1fa7cc0dd04da0e0284c345f13503882508b5a797680b713587402a2c08c70ad923aee01bc91d240006539be806647110d003e5b4bc01ac8705382c1cfaa6a02cabc9040b6e2be0c0186a252c00719602b205a29ac940ad6452a28007b160982ba442bb611d62966d030f22cd305389d578c2c58e229004345b6290b26326a800129ec8e80df47c8540074c20dd029c06f0681351fa7440c25170c415a2121eb009560e6b0084a1588004117029e0000a21da01795fc0a81a20705a40e0c30824055a9cce4038209a3185b39482940ca888af8014e01e6e004f6222001bf0402700b712b13e16b64a90203194280301c102d0dc2158784d00092c20c003363846b807291d98028356b86026487d89c03731046a81a891c48c266d7a8282574859710024247310d6ba5e0b80c2c4fb5c13dab74770378002550503aca34c01257c21044e641a0f01be538c285ad85849c082d689000130ad59b09513d31280f89ce83c0b3c3c3c4052e7a9b0013402531018a2100e40af44f3da069a6743200ff4e4ee01411997900d8c89198201ec04ca03383923685b68f2258062d780ec02e0bd45901945de2580750059900ddc2f0a611c21066401755e4348138840850637511c1e06ae498de03741261d846e30200c224d7f950027cbc4c001825d452001724e7e00c74e39ec06dc258960b10306ac010c2994f406004c4a403d8b10ec00224a2fa80ca2e724c0a0c3ac1013c4b4c9c00fd3591d00602f13c80cf080a7c149c7a1d402b84b06505849fa30c077d6991c11e4bf40808b1574bf81012ad45c0ae4783b81102ba90d02d1066ea00d08ac924037c59cb820c4ba50e01b109324017321f3644b988a35c011cb7d2b0349270740194915548291d46a2201f02225b02214eeb300711dd89c234d42b7a00bebbcee036b0bc3b811faa134807015628e03ea919b608ed5ae9800102fd10401ed7e06204d6a487b031c0c8bd856a2024c400117a1760250bc43502324c4b709a5129358035969a6a0294bb02e01d448adf015d82c76c055d26bb00040b8513094659496818c1a14280c28fa8c204300462901ea5921180662e63b40d209719e06746441f00c0542c904530219682348f1c3e102cb8d0602a64a46e807b2048380b6020b8205840b5d302db20ed701a98ff2b808095c9420540575ca00dd5e60b00832ef1840a693688805e48388c01e20c91a8d7517e5d40c78b0258047e65dee032a01eac00518289600cd896214130eb1908034129c5b80bda107d025f96f00e13a0915b6034729a2504daa5a6b00781599dc0104bb4a7032b33e3e007d2ed0044808e8bd804bc6b1d20b3e16a8a01861bd39801495c2ca1470a7c80082d4c6e8001a84795801b53239c06bc0485200b713d2901250b982c0d780804a06441f557086b5dc3b012d8be8080acd0128a11728a9f4021d3a4ee8089ae70b825254a2fe04f4239f400605da3504bdad812c063c59478053a9783a00285dc1905a61120f40d089c10800a48a5f502cb282d00cd82af4540174174a402c87420d01902391885651da5180d50161200286b4cce00cb11d2680f99758200b2c3eb7006164155a03372a04a050ba9539401b15ea8c14c09751602824b86701568d87200d4037128043aa8857035407804012a1f767c0aa91c19605ce8141a080e5d00a098c0fd4f40cec8f95c00f047642034a10c5501419e46180445063ea10c8b80ac0aaf47a42085ca3977c0d00311c8333c4ba2601cf5760e005121f7c00ca8889f81452a604900c93990a85891b302c06595f97a15f42ed75190c0d92208ae2c03bc0c8060a5e05c27f87d022f5241b8025a56718011825c9205981c9aa032c1f678814724236426ad589b612a4b4044007f5b64e047eabd45c4c00e4086107055e3200ce53cb10d831ba0b00d18498720090b745200e529118019810b2f80b010897e04c08057b0b2a29c38008f01a8f803296c8ae063a3851a019258212014822d3f40b38e7a3e13c2a54f713172ea598060a207902b05009c82614628cd032c14e7c80a827d5e80501668c205de59d3c0a804787b01089327f4057450468064059485020a15907047fac83500c94af84801a48e9cf031416e99859d0f30e822c00848403c623a1a030b2d876015918060007595603200d8b40c20278112ee85a107008486d90339401beb4c5c0228512250006ad812000dd6a91005c07b04f02a3094e000f5a8e3b426595c0f4161a604ad106f5728d00a1a8c5700454a944a037c871b50a04434cc0cd3ab50d80ce06c88a050e9207a03071ae9e018a97c14c0cbc5e18803a4a48f600ab5a4360cd100489801f4e4c1405628788100a358476859d0b50184501620f4010463a1c00c84b0d680c68cb890250561900014e975aa02f238a1188b71fc76c411d609e200b0b08ec023a4949581801544200ca47f14a06742340102ca4021e05449b160407a536272016cb309502b143045002ea2e74803354fa88064a4409c09b153078859706b2f80ce41f034126a815dc02544ce1780d8aab0500ce01483a138e5d1f9002e4f6c180332bc3c80a211f0b22096b385f032e1c61b858616c2540190bd43820629c98c008f3faf501978b91880b38f782e02b02d627001e0db1c0499aa840408853f01a04e29341000c159204050627735807fd429500656388210022530a680ff2714000914fdaec15068f449033208c290487ab63402b64ec8a814a478d7f10d5528a401968ba0400358cbc1a063c4089d00a1508b4018f91b07023592cb340314765db02e90e0ae006724c69c0988393ac055c8380a11be49cb580fb2862502851311fa062623cfc0a3b20aee856c9d10902bf49f9e005ba72050
private def patch88 := 0x17571605d71b8a040815fb9f81872a251f023c68131823d99755040f60621a0294f9d90023d7d8458475bc579c307d571dc12a8fdd240c7b112be818b0ffb5c0dcd2bca8049aef5580c813320780520a7cb403583be560554ea51108667fa50811d31d97031acb526a08de7084f03286f834824490c14c09ad9c450130cfb411018f7b88580013f40a40a95d581c0656062b8047f0f25d023f0901fc1164612c8084a96462028575833841fb957b011805d2800236e55e003086da68811cac1a080cc15044c1024bfe8900cf1998a809a37083c02d5f208c02b41230f013179a8d016133172c0aa156cb218c64200700d75f13d015033474001e1e98fc041cec0730b422e73a8d411fca9c05915f51018a63e054091e78e13003b2f39bc31501794800ec7eedb009577a7500b0bb03980cc17f2b2025809af7084a78422822105d2642aa549c700400e15130412132b989da8ac82446fc25dbc062c1ea7e00796c6e60a1394e2281098a906e183c2bd260c140c4a601dea6c27c0ab80d54016c8809f3041e2a01191be2ad3480214915b215fec500303792c502817e1d290805ad594a808022393903984f241858a2fe0c42e1c9c3e808041b5240c180d4138174a777b00a519e8cc07f45a87a008070a6d8190ada320101c2c19405aac1cee13a83caad81ef10d5402da94c0cc1080a4e6002e148eff00dfb5c3dc06bdb6008052ec9876021667a84004b079b00065d67c0c13aad5800015058f0b01c6a1e3c80fa44a95406d0485db08bd6c65400ef19f9f467893745602e0b29fa02c830d17047611ea8c2dec423740488c3906017b580fa01b922a1cc03c505cd800409e23d036e39ca10018a8d8a00af50f3be06f25c957002a0494d0001aac80403358131a07485ac2509ff60a81814024e74805516f35c01d69a62809f914b38813baa95a00289989d8016acd4c803a32842f80603382680b015c03a15ee2060403ad112510036b2248408211e412158aab47103044e8408967a784cc03cd9902816e63155f0b420dcd8052485a9342e14b30f007382147e03792c666056604d828027400d0006da68480031c4089281bb80e4ac0859709602384a49b00247478e104d8af925c01e8724e215be3ade003760568185b3958244002088cce06d61710c031c3cc81019c9da0a0056950b4226d44f44403682901685508558040da894842063e4ad74032a19eb809881ae4a407d955a360212989d502e744e4304f3a2573c0755313420430ae40b02cf43a8101ab8fe1e829e54202416c20e46300684030784fe27958047c15c1041242b9419034616c72017420d1a820ad7491a065e0393302a846a7681a21270d4223c8a486067c108cc19bb460d880ee2af05c06e1549ae02b6b245a008e2271c81849aa0002b64862fc1312841d001365865d846f0198f42c143a29200dab3c9c02523febc01978e02580868f0b6215848186d019a4a8c181768ff5382115650ae1626420d7
private def patch96 := 0x1170e02541524ed849042c14ce8811caee88c065955cf202b4c96190c360b60b02071803f00050d85a2029e706c202566968481fa9340c006748fd4c14ce12e7810bf6a24e852322581c0418484f600f0c94220aeb280dc01791bd44c23bc2a492054e8a480
private def patch104 := 0x23325700c32548aa8818a6191fa13a86a22a80063958f82b70ce5ca0185048a8039c68273024a15f1942601fa19e06d0be1d3026b0fb8001f61b785c0cc1af27220aaff03b01683b982018638911811fcad82c08e8564ee03553a142011f3cb0c40329ecaaa086820dd50bc35e05c00ba982c242fe54e9c803fcb4a8d00d87bc87960f0c87900ea176a340428e19ba01447989c001038d7cc065dec0740292e5dce01ec70ce1822b09253c10b8d62b20324ef1360bb54aae4821a0d36540ed16b18e0718bad1f03fc436b1059fa8a83410690d1ae08c811c410c5d1f01580763c73dc0a7dc217008a21251008c16a30f84eab6973c2ecd650a8075228e3c237d1a12e81ad31a0cc0f7c483f80044f2041012177a5c0a1f16a1c02791cda08084274480014f17b7901cd8688c82df8b4466145891e8c0383490e100123b52d80d1935bce20dc0e2f2034119d3280d431287009e1b29ca12946fecb02896a48f81c229451029311e4fa079a95c4c0a7e00158000c3676b80fdc7caf007041362502f33612f0532a159e40fb06fb0e01f4e746f0b625924c0102340628105c161aa276826dd703a448e888132b541f82379c904c15eaa19d800f13395d01fb98916000b1c78c6260a959e801754df3606070c10640b2d891aa14e88e24801196c0af01f81841a00f4cf28e01154e10a608256e47f00110cab086e551b94a00a0c15e70b4652e4f01e29215080c2d5b9ec04347366b0bcd2f25181ec95210c4079b60a637b016d0900286989f80c59dc9f003b90dcea01147ea8301a76788981d599245002d9763ce05d46121d082b6c22685e79370c00b6158a5e153ebd03702c35aa61015628667c06453645807506b41a0b1453816018ea0b6780e8841ab006d88ac120b5b4823e84e03332402b20ec3f802c868275026e5e6528839a5c8f40e2474ac406e26c532001369008009f95da0008618694206e860d4512e54ceab016c25160c0749889ee229c1de8c203b0ff4a8144ad234c2afd5c832076420467037e36a4800c9b1f21000c59b87825549e96102a005d17816529b2800c885439a0464bb48903872ec1f014e16084c2a554f2380118cac77004464e2c88b88759c806298711802f22ee6e019420f32801518a9840261889de1066c7c70031d0d0dd00a430c2ec0d648828c0090bb95d029e5167480880c99b445fd6c29601ca7823c01a8598a588fcadc2ac46704bcb40352bc096085c61c2e84a53000ec04ad789f416ce338dc0b5e03a8905b387d38c28715621626b2494c70344026a085412832a405001c4a2065c08d5500685e44f00e22cf1e404992fb980440ab00d018d5709001a60ae33804096e1ac04ea9c0a600a85ce3f019119d09427e9509c000f262630008f422fd00b129b560093c613f815e218d8801405748100fea972f8046d690ba0400a050d022e5045981070ff81407792f2d00210aa13a032e25e2680cfab22a4019d6b88800d48d5d31a035264b81512340f4085d222bc0658040d9009f279158113a7b2580615539bc00d6b2c56019e55622019884d1602c78269b6051e888a7
private def patch112 := 0x1bfb227040f1d9e8b0178ecf4510b026e8df0631170704453a00a90195c4747a00783df93011b3f23500e9d45c5c001a00f44035b6ceae02499933f00afde9086085aa01640a8f7c20b84870e8cf4090162d7408f87811903e9606830077b9091812988b19c095a3f07301ba09d9a024c9a019012b07f8e2108d0609a02887bc42860114e9200d39c60e40810bb81b01df7e88c01e01e498005e9e7b9008c00b1db030b1517505a82749d000ea0c03e09464a0aa03b51eb4800ecb00a9807fcb7e3809404b4c1110d79aec85e9ac16dc122ce603803bcec9e20ca813a56009b3c77740cd9c913219087707a045d256e20532bda3c845b20584401a904c17042045ce0888fc0839c2a65ea07e08969b4b804700dad680db4020ec0f295c38e030adb65203e7075340023bee6040f898681e0582eb14101a37c2b900adb2fa380b0d39d5c193e4744101668065c823f8e35b805f9e835a092c55c950c5430ed60921bde3840e755c3f003b8f4d7d04a313c398619a92278286dba442078692a20036c6a6950121a9caf43230c90a819442984f04551fce480d9bec48c03893cde20662e305a025c748d581903950940d0da92f607c09a9e202fe4e14886032cc3102afdc0b56059a7f2cb0c972244c01da32929820953edde0510bbe7602924256b00c0b449b80021fca520370922ef14400f4f7810d068c6429e5e51b2066ee1056003e7d8b18229a3c2840f842b4bc18f671415036d5c8f7063512c5e80d69a52a608e46551f02e87387e060da9a3a80305ff9a80268f5d8b088f6b532011e3c2548032c9765211bef8577184e7d4ae00cb3f70540d49a4aba03f260b0b0c8c2046e01183059e40df5a88340432f885c0a1d754d5015025eacc11bce9156278a94603037f16f4e05a40fead840f5d33fc00a8f5d921b34620f304953f635c114cc53000426f68d800db68d3706498c103c2da93b47e109eff89c025e5cf3e02399bc19012387f0a40494ea583124377aa1012a38b70c0499fb948152aef4630b26700280017b419c802fc5765200065b31f143d37ac880203dc5d471a4722da134ee95d4040354883018aa3ea280f1d6caa007dcafd0f02ad7680300b4270b780251225ea0102f716f01fe7c01604a61e0c1830b0ed34009065282003bb5beae061f24231807a82ee2a02a0d1e5e007419f9380173c76ac09d9b93aa080cabc9911157ec3b020d011830314412b5e03aa68b03041343ccf81fd07d8c41218511ae06fca0a1d09e93478000ca25bb7c12287288209142a48f148a1b01a023999e04c01e5ba46c08f63950801967ae9a85c8054a24212dfa1940492f304d0c8914048022618b5c45125049de28262260d03144f73382450920b83208261c417d01f23e043436ec982450290dc63895cd800900150e8044a35eac006a37e8802fe0d040409100447504142f2f300333938100300a4634090219cd4011a2958b823911541c104d3d9dc06d8d1c0a03235ab0d06290e263431490185818a68000802227a014017e32b75400a5f990c0152a0ad7026977c22857d1cbab40cb9a7a8604f6c723400d47c68b8108bd20e40d4da719a05509a69901946a71d86192500a405a1f40a41664b4e0c00d20b7900621a2414c2fc482c460518eb8a60360616c700cb3d34740a3954d0017c20a23c037466e538178b0681801fde92c628b064d18035b3693f0539279a800de0b4cf40778a8d9503754791d823914921404f5d736616280fabf0c680689f8447087c784d19124cc0872009bf08545fd4902152521b8240d40d9e18aa7784619554577381d6ae14e803058950203b6846e0046423c9002131626ec5029460e001540d31d004d7a2ad063004855007f5e6148185e6b58404533bc290e231fb2c8432da2ca6083e7758a040d45cb582258a06300621ee91617aaa217c131a2f153054fba408c49e06a5d40636db04f04104ec500dcb93a9900ab4d9d8800b2e060a00e2703028422bdd43030b424b9208269b4aa08d27be7581dd15a90411c88092202f496ad100b5764d480893e505c0a114f50008109453a1bd05788801df2ea1581174cc11005d0292c809947869f05d72f91dc11dc5903807ba9619a01b478c8905eca5568c0e098c19a11d4dc217041b17eee0d13970bac045543d8808c85b8380b3f5b4f085bd005a000c2db70c20338cca4810587c64f009c065c480bd1bb14a01d88dee100347c840822c96e3882441db30e08cc1ed0904394045b88303d546c0aa942cf21368f34a808c460340012cb7b65009b93fd1e188a4996004322d0be0158a5fa1822445d624089e37d4e0bf81eaff061a20e1e431b422152089870c2103a33fb0c0471bde0782109185c208946c4bc03e32dd00812ca27ad00fa14b19c148e5fadc02d81e36085e4acb100061594c9407ba1562200d412787880312ec280c919fa4408208255312732536d02191f53300c55ab19c217eb269d1434052cc04ab84dc2410d0d825a007a58f04095747b6882140ad6ac2769d9234059cd019b03ef0290404a4bc44540f115a1fe00e8b7a90012b75cbc80ad3717cc2839d997c0044ea19b035263094817ba0aa00098958cda282c8e4b202691f96e09f3a8e2ec0bddae1ea0862790d80be5430ce8520818ba40b31bb97211322570c094d24180023100a2d403a536d8400eeaa2aa037461e53899d808a4c0c1da81e824d653ad2033467c530924b2484029d884daa0610cb96c020a75a6a081d3d424809f9c321c145cea0ad00f876aab817c05aac00f511db2608663017c244d2f61d0464ac9a500aa9c283281c4063080c491ac950510b845d41168271a81632d20c304532644e01832729040059e1a3a01d8f0d0903566444e022b91c1684cf06051603b6ee45003ca5129786159f41c46a2151cbe08406e1420bae59a5680fe3b21a000755f5320684b11ca0acf0555e048c37a76c02801660e1550e0082024072884015e940ad830304fb8804f4a626712a76b8ad81139bdb28095dca19008921391f03af09b1c022d0711ec0401e504004220e2e801ab1d97901eca8236c07adcf24618667145503d40e70781ea2902c40c5101cc605e8d58a112086331100163b25280655de07e082a7c9010c420cc9585ff23937025d52557405ac10ab3143c32a1f0175b5c014049dcdaf807c88118403f13cac001f820d56830d4d582008a61f882013477e518e17126504029de389c15b055aa1145313c0488b9bb82b40ead5e162005cdbde300b8784560571ade7b010a8e28b208840750b027844d4801c796b8b828c1c81c408a20bc14009771ece0063bc30f06929c8118029eeb909088077a6b01c69ac8740b053b49c115ee9555044a0b65c05da24c62c1098e5808024eef45800f5742ad059b2f558ccca193994186458ce3043a2a85685e09857bc0c958fa0818147ad0400b97726d007c3ba2c8111446194288c0f0c4040b238c6818413da1c10900f2cc22ccbe2500bc25244b8a0e9bf3380b3991b0e04363c2d604421a25a85d49d17a404addc8040594d689d0c3c0e07e0019bbe1882fa1298e0172662a1701214615e02218a928811145d8c8024aea11201bc70cae8620050348060dd70d404acdad3d08657744e019c0159dc0695a83b808546641b04103ea0c819da138b80691b7b44171c5de1e00d17607700bdae296471103410a21deee05d03f12feca00d2b9c40830f8111ac0052df9ad04282da6d84dbb0d8a425e1be31c1594b79e80c2f2746e820d1bc2d80c119d0780686c3c5c02b827b5100be3a040430cc741e2308cedca0031a568e8893637b0f00695d116e02b0e296a007e2ab7400e33208340f50e9b2e0338e909f010775c6485b112093021b1d61fa07ca89d040c3c1d82502009d54482fd11585823b0c9dfe02d967c7d021c85c34807314a4f223e03aed60a301e765019bb130f00e15678080574d682403eb060e2061f08117c0231d3a124852484ee040b3388e816c1a59fc30b426a1e0450ddd16036a5b26b821c89b25010f41586c05d6ce8a8019d29f6b0098b5c73003c8025da0654a95c401ae73e05821307d4800451c7aa417649d4fe14341325c0838b5d75401a1d88ba083e63835014b7328805fb1f93742ca921c220172172ec01c77301905f51b3584007515d6c17549555003462672880bdb606b00730da57a0428a6a5c02736d823819131602023193ed2612620fae60120750250155aee74408193d4e006d4b645f035230b1b818e99795810ac8011c2280e80b002f46600d01e026e0040d2c6f4a403ec31ecd04281da5d86168f10b410a48e02e0722a9c9409f2135670005b7c6100aa4965321338e34f0099a70a9005ce8868400e5c2942e080412975021c6baab001b211ae00df532b0403a2cc9d402d84112985d4a1561c25b07cdb025b08664c00206fabc85a8a018100fdcf015800d4a3a840428104570c12ba61080b0190a860442d5160136f52ea3051f31e6fc054c675b4062cc00f502dc2db3b00183a40c04935b604e03586eab601b74c34001e417d68c0f4cf5a78022cd999602c667821820d1480500a0dac0c01528d481c033c48cf284099adb240d3023494177a964640bd445c3285093614c0224cfe56c100ce840d018166eea059f97c8d84ff887a8c06ccaf0d2196d71e5b8053327804262dba28206f2ac82d04220684f89769089d422eda937c16de5921204201bc1381caa8f0d80bdcab4cc181e285170bee3c047006a39b1ac0889ac26808343f09602fb2ff2e06120050a00479315140508cc94203c71e6de020498205c108c0707400f2dc97503ec10ec08067052b700ff8712881058b664a033c538c0001ab8b4580cc8154a8083a330610310518e38083a1ea8c0cb91fbd603b26c6aa03ef3b20101f718747c0cb97804a01dae48b400d972e1a05479a19fc0585c68c40098012db03b44ac088166afc58c0d08d044005329de2611e56e26b81c7a7d3280cd14a316048c88a6f0afd6145285f4141550027dbd29008362086d0c1d05618010634e5402439c49c6155cce44c03ea06ebc0871b616240a393146a06669b1b728fa7242389c4a8d0d40fb8df90e1216d21b409863535880ed942ad42ee11d15e181a49075040d15c6f818e99b8d823c5c88220832030540a07686b4008021ca740f5c7431424988ca62035f572210094b8c1540ed5111fe0568c9cd302346be39041538e2c02af19605407d46fc7801ad6f82385be2941980a659b94c023ee10d003ff2d42809f813149409e1a31000048aa25e03bc44e5681671339bc062110d1a026831ecb1b9d4ac650ddfa1f2a40ea12986c023ca6a5e041109842813634a0b80ec8ff268065630a4509676f46a053331a5bc00352dd08282412024031b5d80d81e51286140745b61720068192d1040e09a44050a36205421c9b9a6e124ee144501a43a94e00e1b147380db8ff36407b66f0d1010e644ee8017b596080dfce93660646b801e0a9066c198a068520f806bda8aa43310bca0303824fc02000538916c30303902207508252a00437121801b41827b828ed8ab1a26787ede704032042e8958b250e40be97d0ca07dc3bd1f0be02589c01e99e01b00fd846a20106ca665d02da3bb1c81cf24a2002b4d8516607f05201308c97005005c0a633800f7c712921548a01fc035d53c3d017e0bb954078494d5004962569a03ff19c4d0d4b814a100929a482e0000df4ca133258c4481d180572004d033d860054e0c5801076ee67002a900b1001dcb2d74239ad88b60a863213701759ec88c2c356f16807069ac6e03204d4d105471959a40e30e531c5620941ca0bf32780b0419b5a5840b897f820065879df103f91385f816129d70c2f346b2d00502a39fb03ee0dc84019d9f57682f7c8aa3a07309144f2be90d68e81e71be2c80ccd571d413be12aac032215b1b8421b4165c0ffc1e0220656adcdc01fc2a54c01d713763029a989a821318cb992036f4f824806e2ce8984f88bf81007ee2dc9c02956442f81bb1537542b78a8c98063ab347203081fb1f81c11d6620069dae1aa14941c29201276e61e04a5b286a40cc4b442015c64624f007a5e900854ab1d21c0e445cb90270c5c5b200196e85b05a028a45c0e4110a04036678a8403065b04400569d8a6860290cd10131ed945413261071700cea5f9580d70cbbaa0138d117c00a22b75805ee83449c2b597c82a00e82c2bd0b674ea469cc53484e00f8c8f17e0026d95080b1e584330151164974089da08e404bcbd17e03cc2ec778592ab92240ea81a33a10b6d057f0b0a59e4501f50ea26c00055946a0214b121f024a51303808036c20c8a059004a172c5e58501ae3df3d817e2da0d8019d0451007e20d46000b06da4e849332d64c042db607e071c60d8b0015678c1889384cad407c1a609e06da99c2408096c8750060034ae003c0b754a1278b520603c8030a685439929600f00bc20402506a29700ee6ce4b89f681e05c0351b581600d0db44702605eab288ee2bc7e80fb00f010175e728d203e90424509f48a90ec01b04ad6c07ba4b83f038927ad101f507d0500cf829418177c0d55a135e304e184c59b2a20227d054fe0622ab4e203be040ab81a125a4dc2f945089a02ead643800736d00c08d721299468819b06e071810db10ab23b71381e60d84384ea4f10a8161caccb809cf42b2e85b31a1694af746194201eed883900965c2fc012a3230bc01f5a8a340524c200301f61ef46854f2897084cf93620800987fa7e029c56ec28173a037b8219db08fe2700824f40077660bb01ca99e4f405c0face2014ed6cae00006c21901612e804c0ef0b01b206240ce20027d6104801dc9981280b8d6901e0386c3578031c1ad0905ea8ec1980321ab19002c6d481b03dc0680c805dae07b003edab91c1244d5c1c0b3351407819c27534c0f442c194065696d3c00c66b04400a49a3a18006040d5407725ec860bce1a855055d24276c03519da76068e679b70a96538cf01bd0166c8011c6854c060a7b9d300206b0458159ae71702ad17387c2682974e50a1f514f9816bad00d009d90c43006f86396621b9590eb05e50cb2a803655941a0238d3c65035f41c92805681ea944b556702800cabb5d200bb4852a81dd92033005b995a58055cb70b900064a526804532a56c0ef0401fa0296d08b50331384d7810a2d465c0c1cadbf8269a135d90b3c4d41400a6b125d02085154ba05ec43215014d499208170a9e4640831910641280bb1b803b32c61704eaad96a44dac28b6215b45f2100b3b46894810ab1e03403b8f3cde0700784cf004768e6700ec32c1840ed0a98240504a05b4115b2b34281c79c82680bc42e43e01bececfc03a13303504d8094a240d048739e0292c0d86039f33806800cb2f4d00c7d30a000654621c4030550a7105b9a0805423219aa1c0348a2e020bb722a3a01bf1c23d401957737613b4c9c2d02c0510b285ca1af1b006e98c21e0272cfc340b793249b05452d43d800c480528070c73882009050f0f01241dd8bc081c894d803f4c58b20af553a2f819013177c0ed43e1a40252a720302965b837809c1d799847ad84a1a350034e4a0a6b54ac281cb9523dc0065a093005a2ac49808c066c7109dc8751e409157f0b20776188290a5e5d06c8101adb5b80c912f944047e9f5ca181d5e0d285be07d5c00774914d80572a6528039129a7808ca3252400148d8ce204ccb3121099a3832c09d20273d00b84fc3741320c9c180a34598ab814322f7644e30be97001dccdc2f12154aafa81d303f3842e5c40a360012c713702e507907803f31850007d57328c017ebc59201e658ac801c70b34ac093d253c003348ca2801f25e0940174a81360057c874f400b4cdc2801fe2a52b8192a520342c991a1e407464105602d112f0a040f33515401903a5161632954a3086760ab280deab56c022292d44c0430a959b01516425c09d482e1e80c8800baa1250c610609d260c6980a1009a04253851cfc04220d66003a90241481d28bc02c0909223c2110cb69ab09233752e807db1e3bc0e40ab83c0688189aa083d6620e80183310080c452f022149aa6581027b2dd1085272e41880e944704427364240d03761ec9e003bb2e16425796eb0805a08f174032f29cce818e95e6b46d090613e0268c1d2b11c55a2b9002d1ad990460d871b6035e5d2580b882b43b806532a0c843758c1f6065c43dab01d85b8a580eaaff3102679869620216c70cd01cf5fa6c00af31c1546bdd2820405d29ec54014263a41810c2b959400ad82a9002b4b956d01c761211019a9b35580de45ea60116cc9c60034d3ca6100f52f534407458300c01668ce2e029c320ff80a219497029482fc8602de1427402ce4f67580ee16b93402d59114e062a8b0f5033942c2f051cae4064438101c80072a3845a021f5d823855904085c064ce947e04444a64419266286980932e25dc297155a68151cae03b012a40d1c05cd0371682e586501405e29b0390007588db0134a9b5182e5c20906043825a4f0b5b2dc920029ad566808e439c8c02681c275032b372a801c68fa1400d00a32dc068a7c86401c66002485700f47a807f16f1fc05e0621b9009a1b13b80dd2ed42407814a35011c0c54c6013a04939858e8966e840f936408104475a4d0b8e11e4f05c80c401c2d3ce09960430b946b033702ece01c50fa0c42e44440be05d69985e02df2f8e481c291d10003e18d004011665e5c01096302c01a69ab3d80b990b2b8066e48580021d09925006a31b08c0dc45e2380268c3ca303483c22d00f306295c2161224340024c44e40b900a824811d1518b00c4cc43101132aa9c500de6321801b38a84e009ed5a8b404c4ae0c908fd6225685bf92119c2c0ce42e8041cb8c7301996041f804e30641405ec8fcb800c8c682c124c2451501928a369002449c4d0067c17185038a0b63c00353190bc0d6c6128a0262c385b08cc1d93681c508903069755f8d604963063211466180e01ba14719c03958a06c01929d9ee089860a7f01ac15c41c224d8220406e851c57011438d2181b611b3a80acc86bf0022a0926e006e4bd01000c8829cc2ba46abae36048f84f00d44870781ba93c04c01758718405f68a4f0030044677019f0265f80c4101208138abcc10036c16e85009d1a491c2a914906e05088c199028053866818fa032f007d117bce14dc7b9d50027624360856ae156c0df03216e316e7823a016f3851a81a790d4e00dec0518006a83cd32038302209002a07d9b806557b0fc04fc9f12908d260e5984452b768403a58602814e2a94a7028753c23802fafc4102108534d811166b64900c260864844630b25828956512a0106c385502225489d01a419e2f4644d801720184be8fc03363906001b196211002411742a0082ba142119043d02814229e0000270d349204c6ab87900003f71701a106959020e87accc1522671de023922f1305991e30300a992aa60066a0457a131d3c27780c6ae83802c710382806fc088210a1c59c090484af53cc00d112432013c64a4c11405f45580c6ae23dc092c17452326469a3e20bc5b4aa88fb06c9082d9c9292a2072c0cbe00546085a01a09a42e009812c2ee06bc3c0f9026c2f6fc85a98a44bc002124c02048c3ca2109ad135278185a180c82d44c507216ec1388b017057ab281322a9058204d8292a146aaf864021a20b1685b300d3cc095cd9bdc057a9ac36101761007804723382c0da08c8e205243a5fd01c559c8101919d930808996189205f68050001f42e1128128a595e80c0d0717405088898a00141f72f80291e98b40664b8c70065c3bd6301ba3bb0885b90b303c01f55cb142380b50e002ce276e181b68552c0099151804122aae579035c17e7a84e02736a029cd451ae05ea88897097e39311008818890425b9542fa0226981de002d594b408ba2e72e42c580731e1510591e501f459e07816b19765007816617815d88bc2408b10573001479e26a40aa0c0b8a54e05adef10104f8e6053713d7e806c96a19e160c7f4af01314f8de005f15093405886e49c05c68cc7c11795ba6e801b2bf5d02a852c9ea06b84488a032e3007f840b2fe0544a453f046169e5840703040c8ce852fa9d00403896c25a02d634a4c01935b65e01a90e53ac2cf4542760450a5d1601425d2588568a4510c00ac9cca00032bf002032d2749809b500a1340d9c5783801161fe5c03522325a81818fc6240b9863b622438a88fa127050c5801542612540d00be0f2000e8520e0a8d4f42e01b40290a423354934c05389bc4500653cb110050af42400d7c3716206b40e8d502ed43245009c0459480bc4d62a216cc1383c028d080fb01759ec44c6c0ca7ad4208c64a3b011f59a950125a9e14c09414e01206446e0990ad11d4dd01831ec268083546272001abc0ac01b8522b4819918a2900cb0d585202f462e2800795e442818c1a53c80aa92c916015cbcc2c00824baeb818f1af2f00d34970d605d47d0f508dc5969a082516c9000675619ec01a4ba8a502af09ced05521c964042ad7809c0108a519c08025be7e01ae87c18c0bf0ef9ba0534669b102f73d867812f9e96c00aecff28405b0848d6024f478b881aa0e5178085809442022ab9c4400c35d81d818a1c322c0c20ee8e60446a908601981fd1a804d2c84d40a6d03ab813e2a90f902ec4140e01a80682f42d682000a01ea3264a02714ee4a00c9ad20bc27c15c818128ab250109db3dcf2019492544806608446401eab7cb602ce066db899588e4c80a612e0060282b704f010f5c404816522a17c09590bb0a00cc46e440b4d0485a8401ae819001dd74014143a4360b03192c0820018ae520024c15c2580040b74c903301708901a905100402856f162057c0d1be034715c548916a980ac05386dc7611209d1ad019458061859f1290f02aa906a4c053845dc508bb5c2318154a421b008b13b22400486be2201754d2cc04562e208c0bf4572e4069e0604000d95b8490da20e71e006f15e0e00400a947502734d81b81829c518828d4a4be205d27c4780afa3b40b058a95a3ec0639462ae161203d6002634de4701a20302a4075c9e422068c26c6120d65b61c08682d528828ad478100648458ed0238314ec003b00b91407a94c9ae0214b50390ae5132c2012b8017c820295b25e041898145015b582590406ad91842cc87914e25780f5ae034308200018295444028a450c023078b640103181a08f018619d0180a090ba60012e0064009564cac7857186860401d96b09810d0b546e01692c30c058698d1dc0cb0581b602200d639009a3cafe81698e261029491ba66155a8789402c40d0cf0052a2e74805185e45e05ac64d3409e9374ed81921400080af8a92f604629710f00e34a6d7017a86d5800bbcb7a38043094541000557e7b010024559403e1650d403f69714500dd1db190046240704066520b3006663182e02cb2f2a800a1ac10c80cc42a14c0096b385a02ec38817858f8623d80159660ea166c1081e01ca26902809a2bf1cc0ae1048f41604604a002ef3465e00062c72a80b38d9a1e05687192c030132418807dac41c06b70e496214fc269c9195b301048c6ea8758c03b923b5e06642381e08271911a057d18031449412f11a002cad8fc13320ee05009e9688480a98c8ad004ca9486d019453673812018c6f007250a34c03c29e50809935347500d99068380c4ca78b8148a1d1e702c237a87898281e4b026c87941e15248b01000a24a8d1007b2c106020195c1c2063e43c1c116b56205017098e3cc29c819b98007e1b233
private def patch120 := 0x24e86154806c10a62026905e6c5040d5ca4d008b40c37c300803caa19581803e030939d650168a7daa03260ba07a0492f980e0c29468cd01fb2347b803383766408e02d978021d7c4088093227bf0098858e06092610014047333065007dbe15280a50c85c418ac8247300317a8bf00e4b7085010d1201d201c6fc4aa0c890220e0491847c8011d4a916e1906228a10090740f30210a6b23026c5e2aa208f82bc6703cc4c8da01f5a4b6500045e72b20606db8e20c771664001f12b501402f1e7a3608d03149a04393f20004bd2d0a24049de906202628facf03b24f0cb822309c534116c401cc07804022603f14e44d81252dd92c2d1954bc40478dfd63008379e13011f919b680989c29ba08a415019001171ecf004e3a75480aac2f5720732a7141092652b4a8491b547c821419b442083671cb4030554afd09502359c40d1105c4a08764182603550633004d53a029c0ed0e7b94034ee883c002276a0a85ea13c7300d994931e0134eb8bc043919819001d1beb502f811e89c0534d7c0001f06ccb302100cf41824b1bd2d007f253153001e7483f04003a21a00875bc0600554cc916000473c4f00043a100c0301cf0e2084c2403403695646601738899e80dd15780208143d0ef03bf47c1a85ec9d93ec08f8b053211f4e24860170702128137b344400fb8a3a0216bc98d6603de3841d85f413d410094c5a52c030ebbdf4005264ce404a5b711a42fe015914054ac3c8e031149cd48090af278c0c284ec5e273470d1802185d2cd801fb2a6206a3081cbc02dacdd2e08a76a86781bd9ac56403e02ed4a174c3794b093969018816eab92c04460df4f204ea47a53026a3bb160803b0c65c4df49c2ea167284d5802d80fb16817e11082407dd2741e06a88907c09e854ce081d19192a00ec0448b20388c3ccd125158c9800ed8909b02e102627a04e42d23d0a504c0e000283213b449ad3733405fc98c8503721da9a019b0406b00d28fb05403ca27a5b0b6e1669801021518f8494961190171e0d87a02fc34ec7818285970828e891c5614ce2ea23032813cc9017788d7400c750701a06e6348c100d061800803f1c890020a18581002b6b7909022420f128488a9a69400f4614ba06bc46c0d0aec45208015ea571b829194c1be26a4328ed01ae5b61481378ce80c0b092296a36207b05001ea57074889e2e72a80ce8b494a06585290600975d84510392ec23c0d702004604304e20b13322cc4781649fe41c0cf4501d806982d01f01d00fb1381799ab4180aac31b8c051a80d4e03461400f818b0d34bc086c6dc0c063a5b48a023b122fc018402d5240cdc410fe11260ea3b026d27ce1016517b54002096298a11beb202309102a90e01679b341801bd61158031e871af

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

private theorem cover (n : ℕ) (lo : 180000000 < n) (hi : n ≤ 590000000)
    (hr : n % 8 = 0) : represented n := by
  have hl : (List.range 16).map (fun j => 8*j) = residues := by decide
  have hm : n % 128 ∈ residues := by
    rw [← hl]
    exact List.mem_map.mpr ⟨n%128/8, List.mem_range.mpr (by omega), by omega⟩
  exact complete _ hm n lo hi hr rfl

end CubeStrips

theorem OMA.solution : OMA.R_oeis_a343411_R1_H2_R1_H1_R1_H1_R2_H1_R1.H1 := by
  intro n lo hi _ hr
  exact CubeStrips.cover n lo hi hr
