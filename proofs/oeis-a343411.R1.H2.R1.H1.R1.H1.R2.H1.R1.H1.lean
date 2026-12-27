import OMAReductions.R_oeis_a343411_R1_H2_R1_H1_R1_H1_R2_H1_R1

/-!
For each multiple of eight modulo 128 the bit numbered b certifies the value
590000000 + r - 128b. Combine the two floor terms first, shifting the longer
row by each member of the shorter one. For speed, skip row pairs in which
both rows have fewer than nine entries. Then add even cubes and powers of two
with exponent at least seven. The final 1749 tuples are packed in 37-bit
fields. A kernel check for each residue covers 3203126 consecutive quotients,
including the boundary on either side if the residue extends past the interval.

Source: https://oeis.org/A343411 (Zhi-Wei Sun, numerical verification by Giovanni Resta).
The checker is adapted from @para1lel's proof for residue 1 modulo 4, building on
the reversed bitsets of @Ho2ru and @teeverc and the packed tuples of @sunidhiashtekar.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a343411.R1.H2.R1.H1.R1.H2.lean
Credit: @Falcury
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
  let patches := tree extra 37 r 10 4609375 p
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
private def rowZ125 := mkRow Z 125 0x23ec1d7d0f99deb5d5faa753426647a774be91d1d03985e85d
private def y3 := 0x72ca58cb096
private def rowY4 := mkRow Y 4 0x20c401782e05a0b18602b0540a41430804e0981282460808c11021040c001
private def z124 := 0x10b15612c
private def rowZ120 := mkRow Z 120 0x9531261c3e9712ca564ab84d2824d49492703a444829
private def y8 := 0x760ac0d80b0
private def rowY12 := mkRow Y 12 0x7eaf21dab7566abd5642b54ea8d4fa9c836a5d49a8f51902d43a835
private def z116 := 0x948c90d2024
private def rowZ114 := mkRow Z 114 0x4a590d115f2b8564ac1962a6540a694c31451ca21412806
private def y14 := 0x7c8b90f20e4
private def rowZ109 := mkRow Z 109 0x238c11762d61ab3515e2a45189d83ac744b89111621602b051
private def y19 := 0x7ecbd8fb0f6
private def rowY20 := mkRow Y 20 0x7f2ee5bcb78672be55ca794f08e4fc9b92f25e09c8f91721e43c039
private def z108 := 0xe710e09c
private def rowZ106 := mkRow Z 106 0x4ab9271ee31c4b87d0ce0dc037d6f4dddba3716dcdadb43656c4d7dae3596af959a9b5069ad29a3b44682cf99db3866acc997b2c652c9f13323640c758d317628c458730b610c15813
private def y22 := 0x4146288508a014
private def rowZ104 := mkRow Z 104 0x11b606bad750d3576a8d45a8a0e696d21a2b45404d
private def y24 := 0x41062084088010
private def rowY28 := mkRow Y 28 0x7daeb5b6b2d650bb556a6d45a8a0f69ad2da4b4940ed15a1b416828
private def z100 := 0x10514a114
private def rowZ98 := mkRow Z 98 0x9330e5fb3d96f2c655ca764b27e4cc9391ec3643c819
private def y30 := 0x688910a2044
private def rowY32 := mkRow Y 32 0x209c037e6f8de9bc3780ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586b0159aa3526a0d39a634a690d19a2342680cf99e33a670ce01b334664cc19732c654ca193324644c818f31c634c618c016628c498830e618c2984306608c09803
private def z96 := 0xd80f0060
private def rowZ93 := mkRow Z 93 0x12562444686af55bab15590b195aa553ea654a414626a3543a815
private def y35 := 0x6ac958ab056
private def rowY36 := mkRow Y 36 0x7e2f61d8b71662bc56c2b14e28c4f89d83625c4988f11b02c438831
private def z92 := 0x918c30c600c
private def rowZ88 := mkRow Z 88 0x93118600ba1682c6170a81442704cc16120228420818
private def y40 := 0x6e09c0b8070
private def rowZ85 := mkRow Z 85 0x94f23e3bc5f88f0be0bc007feff9f3bcf76ee7dc3b6f6aecfd93b0f5eeb7d63aaf52ea013fa7e4ce93d1ba1f40e7bceb9bf34e63cbb95f28e4bc8b9001fe3f8738cf16e27c4386f0ae0fc1380f
private def y43 := 0x40660c81883006
private def rowY44 := mkRow Y 44 0x7cae95c436564ab9552a884ca894f29a5310594928e514a22032825
private def z84 := 0xe1102084
private def rowZ82 := mkRow Z 82 0x1175feb9d6cccf56ea7d43a798de95d1fa2743303d
private def y46 := 0x748a90d20a4
private def rowZ77 := mkRow Z 77 0x122614bc9770ed9b4b095529251c2363d2624948c91702d834809
private def y51 := 0x76cad8db0b6
private def rowY52 := mkRow Y 52 0x7d2ea5b4b38652ba554a694708a4f49a92d24e0948e91521a41c029
private def z76 := 0xff13e0fc
private def rowZ72 := mkRow Z 72 0x90b096043c56cac1552a8848a794c292521031432805
private def y56 := 0x7a0b40e80d0
private def rowY60 := mkRow Y 60 0x41d7d0f75ceb5d63aba16ea9d4ba874f41dd33a5748e8e81ba2742e81d
private def z68 := 0x11d17a174
private def rowZ66 := mkRow Z 66 0x96315a28bf1722cc56b2d14e2844d89562a23c448831
private def y62 := 0x40460881082004
private def rowZ64 := mkRow Z 64 0x4a39171ce2dc4385704dfdbe3796f01d9b9b706dada9b3b646c2d79adb586aad49a7b4c692d2023343680cf59d337668cc59732b650c959131f638c658c016626c4186b0a60ec1180b
private def y64 := 0x700a00c0080
private def rowZ61 := mkRow Z 61 0x4ad95129a26bed71acb59432659a9b5069ad350698a68ed11a0b414026
private def y67 := 0x41662c8588b016
private def rowY68 := mkRow Y 68 0x7c2e85cc361642b8550a984c2884f09a1330584908e114226030821
private def z60 := 0xdb0f606c
private def rowZ56 := mkRow Z 56 0x11e60cbb96f0d657ca994727e0ec9792322e43c059
private def y72 := 0x6608c098030
private def rowY76 := mkRow Y 76 0x4157aae55aab4862ab554aa55490854ea9952aa5208a8d512a15424015
private def z52 := 0xf91320e4
private def rowZ50 := mkRow Z 50 0x11d60abc676ad557aa9548c8d4ea97522a3185a855
private def y78 := 0x6c8990b2064
private def rowZ45 := mkRow Z 45 0x128620c1882cf85c0b21582a614b261402684a091822c38440821
private def y83 := 0x6ec9d8bb076
private def rowY84 := mkRow Y 84 0x4197f0f65ccb59632be16ca994b2864fc1d93325648c8f81b22642c819
private def z44 := 0x11716e15c
private def rowZ42 := mkRow Z 42 0x25bc9f90f1be2bc3f84f03dfbbdf78eebdcbb7f6fcd9da7b3763ec1d77ad757ea9d47a774be91d17a173fe7f8f39cf36e67cc396f2ae4fc9390f1ee37c638af12e1fc3f06709e0dc0f807
private def y86 := 0x728a50ca094
private def rowZ40 := mkRow Z 40 0x93b1a21ebdd6fac75742bd4ba7f4ce96827a3743e81d
private def y88 := 0x720a40c8090
private def rowY92 := mkRow Y 92 0x40d79aea1c6b4d61ab355428d49a834e69a831a534868cd1502342680d
private def z36 := 0xd50ea054
private def rowZ34 := mkRow Z 34 0x96d1a604ba9692cd974a89452724db1692122a424836
private def y94 := 0x788b10e20c4
private def rowY96 := mkRow Y 96 0x20dc0b7f6fadedbcb776eadcdb8b6f6dadadb4b680ced95b1b616bed75adb596aed55a9b5169ed35a5b4969011da2b43682cfd9eb3b672cdd9ab33662cbd96b2b652ca013b25646c858fb1d636c658bb15626c4587b0d616c258400760ac0d80b
private def z32 := 0x108150120
private def rowZ29 := mkRow Z 29 0x232c0574ae21c33455caa1512a0840c714b290514a22043045
private def y99 := 0x7acb58eb0d6
private def rowY100 := mkRow Y 100 0x4117a2e45ac351622b4548a584a2844e89912b0544888d112216028811
private def z28 := 0xf31260cc
private def rowZ24 := mkRow Z 24 0x9230c5ec3d16e2c4558a584a27c4c89311b034438811
private def y104 := 0x7e0bc0f80f0
private def rowZ21 := mkRow Z 21 0x4b393720e35c5387708e05bf37b6f0dd5b936f6d8da5b4067cccd8db035d6b4d5daa35169cd2da4345684cfd9e3396700df1b333660cb595327648c858f31b630c558930f618c2584007c0cc0d803
private def y107 := 0x70ca18c3086
private def rowY108 := mkRow Y 108 0x20440578ae15a2b0860ab1542a45410814e298528a420828c510a11404005
private def z20 := 0x111162144
private def rowZ18 := mkRow Z 18 0x91b0b6133cd6dac3556aa649a7b4c692d24c3343680d
private def y110 := 0x64889092024
private def rowZ13 := mkRow Z 13 0x23c4768b2fe5ccb395f0bd96ca794326e4bc1762b23e44c839
private def y115 := 0x66c8d89b036
private def rowY116 := mkRow Y 116 0x409792ee1c4b49612b255c289492824e49b8312524848c917022424809
private def z12 := 0xcf0de03c
private def rowZ8 := mkRow Z 8 0x96b155fab95690cd56aa7542a720da9551ea25424035
private def y120 := 0x6a0940a8050
private def rowY124 := mkRow Y 124 0x7faef5beb6867abf55ea7d4d08f4fe9bd2fa5a09e8fd17a1f43403d
private def z4 := 0xed11a0b4
private def rowZ2 := mkRow Z 2 0x903085e0b966c2c0550a4142c784c092118225830801
private def y126 := 0x708a10c2084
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
private def z8 := 0x96b155fab95690cd56aa7542a720da9551ea25424035
private def y6 := 0x768ad0da0b4
private def rowZ0 := mkRow Z 0 0x257c979011fe33c4f86f07e03bef7aeefdd3b8f6eed7da3b2f62ec017fae759eadd4fa874de95d1fa2741e7dcef9c735e65cc017f2ce53c9b91f20e3bc6b8bf14e23c3b85f08e0bc0b800
private def y11 := 0x68c918a3046
private def y16 := 0x6c0980b0060
private def y27 := 0x74ca98d30a6
private def z104 := 0x11b606bad750d3576a8d45a8a0e696d21a2b45404d
private def y38 := 0x6e89d0ba074
private def y48 := 0x64088090020
private def y54 := 0x7a8b50ea0d4
private def y59 := 0x6cc998b3066
private def y70 := 0x6688d09a034
private def y75 := 0x78cb18e30c6
private def y80 := 0x7c0b80f00e0
private def y91 := 0x64c89893026
private def z40 := 0x93b1a21ebdd6fac75742bd4ba7f4ce96827a3743e81d
private def y102 := 0x7e8bd0fa0f4
private def y112 := 0x740a80d00a0
private def y118 := 0x6a8950aa054
private def y123 := 0x7ccb98f30e6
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
private def z16 := 0xe4108090
private def z112 := 0xfc1380f0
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
private def z24 := 0x9230c5ec3d16e2c4558a584a27c4c89311b034438811
private def z120 := 0x9531261c3e9712ca564ab84d2824d49492703a444829
private def z56 := 0x11e60cbb96f0d657ca994727e0ec9792322e43c059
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
private def z64 := 0x4a39171ce2dc4385704dfdbe3796f01d9b9b706dada9b3b646c2d79adb586aad49a7b4c692d2023343680cf59d337668cc59732b650c959131f638c658c016626c4186b0a60ec1180b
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
private def z72 := 0x90b096043c56cac1552a8848a794c292521031432805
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
private def z88 := 0x93118600ba1682c6170a81442704cc16120228420818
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
    shiftX 0 pairs0 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 0 pairs120 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 0 pairs104 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 0 pairs88 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 0 pairs72 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 0 pairs64 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 0 pairs56 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 0 pairs40 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 0 pairs24 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 0 pairs8 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 0))
private def rows8 := ([
    shiftX 8 pairs8 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 8 pairs0 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 8 pairs112 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 8 pairs96 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 8 pairs80 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 8 pairs72 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 8 pairs64 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 8 pairs48 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 8 pairs32 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 8 pairs16 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 8))
private def rows16 := ([
    shiftX 16 pairs16 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 16 pairs8 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 16 pairs120 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 16 pairs104 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 16 pairs88 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 16 pairs80 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 16 pairs72 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 16 pairs56 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 16 pairs40 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 16 pairs24 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 16))
private def rows24 := ([
    shiftX 24 pairs24 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 24 pairs16 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 24 pairs0 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 24 pairs112 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 24 pairs96 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 24 pairs88 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 24 pairs80 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 24 pairs64 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 24 pairs48 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 24 pairs32 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 24))
private def rows32 := ([
    shiftX 32 pairs32 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 32 pairs24 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 32 pairs8 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 32 pairs120 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 32 pairs104 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 32 pairs96 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 32 pairs88 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 32 pairs72 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 32 pairs56 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 32 pairs40 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 32))
private def rows40 := ([
    shiftX 40 pairs40 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 40 pairs32 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 40 pairs16 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 40 pairs0 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 40 pairs112 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 40 pairs104 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 40 pairs96 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 40 pairs80 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 40 pairs64 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 40 pairs48 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 40))
private def rows48 := ([
    shiftX 48 pairs48 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 48 pairs40 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 48 pairs24 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 48 pairs8 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 48 pairs120 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 48 pairs112 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 48 pairs104 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 48 pairs88 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 48 pairs72 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 48 pairs56 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 48))
private def rows56 := ([
    shiftX 56 pairs56 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 56 pairs48 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 56 pairs32 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 56 pairs16 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 56 pairs0 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 56 pairs120 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 56 pairs112 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 56 pairs96 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 56 pairs80 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 56 pairs64 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 56))
private def rows64 := ([
    shiftX 64 pairs64 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 64 pairs56 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 64 pairs40 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 64 pairs24 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 64 pairs8 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 64 pairs0 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 64 pairs120 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 64 pairs104 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 64 pairs88 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 64 pairs72 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 64))
private def rows72 := ([
    shiftX 72 pairs72 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 72 pairs64 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 72 pairs48 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 72 pairs32 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 72 pairs16 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 72 pairs8 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 72 pairs0 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 72 pairs112 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 72 pairs96 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 72 pairs80 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 72))
private def rows80 := ([
    shiftX 80 pairs80 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 80 pairs72 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 80 pairs56 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 80 pairs40 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 80 pairs24 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 80 pairs16 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 80 pairs8 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 80 pairs120 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 80 pairs104 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 80 pairs88 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 80))
private def rows88 := ([
    shiftX 88 pairs88 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 88 pairs80 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 88 pairs64 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 88 pairs48 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 88 pairs32 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 88 pairs24 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 88 pairs16 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 88 pairs0 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 88 pairs112 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 88 pairs96 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 88))
private def rows96 := ([
    shiftX 96 pairs96 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 96 pairs88 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 96 pairs72 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 96 pairs56 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 96 pairs40 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 96 pairs32 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 96 pairs24 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 96 pairs8 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 96 pairs120 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 96 pairs104 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 96))
private def rows104 := ([
    shiftX 104 pairs104 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 104 pairs96 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 104 pairs80 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 104 pairs64 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 104 pairs48 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 104 pairs40 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 104 pairs32 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 104 pairs16 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 104 pairs0 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 104 pairs112 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 104))
private def rows112 := ([
    shiftX 112 pairs112 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 112 pairs104 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 112 pairs88 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 112 pairs72 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 112 pairs56 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 112 pairs48 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 112 pairs40 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 112 pairs24 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 112 pairs8 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 112 pairs120 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 112))
private def rows120 := ([
    shiftX 120 pairs120 0x67ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 120 pairs112 0xd0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 120 pairs96 0x19ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 120 pairs80 0x19cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 120 pairs64 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 120 pairs56 0x343676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 120 pairs48 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 120 pairs32 0xd1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 120 pairs16 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 120 pairs0 0x19eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 120))
private def patch0 := 0x17cbae1ec2251c13fa04c43badc02d063ec701f01a82d422c5bb96007d615c0c117353aef806229472c0a785dbee1400b2056
private def patch8 := 0x2e6780118538bc54942fdcd441e2410f64aa01853fd69821d0b402c094972c28059cc9c0d004f5592d080333c70c0fe836936045093a3909d568a0485e313930c23f5a919c0248d580209ae2634508823490c00515901f824a8a7d6c09db41b0d84512009040d8cdb07c0044be94a0a665665c0077af14680dd8780d215649cc65034a094a2096f1856682951528a416aa028e201923330e00db2c71f04b0015b5012681fa35
private def patch16 := 0x50884e720316fa582048e3983181ff1ac8dc08b9f896008aa9b4720ab07a21e053e3ac68412740424403462bb3102b3730d0014a3d604405413f5de24ccf3925008381667021fa851a00df9b106207b08462a026e786a3817105fbc0061dfaa10169058ab8048027e9701e03201780bc1d301010dd000d80c753a21e858fa46a200389ff108073ccc85c03cc0d1330a329ee20411c8dc07a087c615a802c775408001abcf6580fbd6710a088c531a10ab974a5f82438db17000f4d1626090a254a20c4e41c3c80f43c15341115081b80754c486808ac7a6b201fba9248c0751eb142028af88cb005272af981b51a89d40e698c06607d2af87d09ac780ab048ab6d88c07acfcdc4275823e62031447f37822899c3c83031301e80830389dc0a072757a823589c3540a9dae33402e0f250f19557ae478602a5d3b02638c6de800e6e71ba0c582c03101f522a61c1104e603a15b2b8210022360f1e0a2e11b03c11787f08402eac125e03f34b47c05a72ed5f4315c86802017ef348a01f663f1281aa2867bc1168108a605a8da8540afb6a24d80ffb4c7880631c432c0494d958903fa0c4eb01be99f8d811500a06e172c3ba3c02221916e057622298c10c8a620c0620cf0a50c500541602002163980191e101005cc2eea104422303a816baa88600b70edcf400b4ed0ea0acd4b52785642db7c010c44f242086832d070310538f881412b48c810b4911b6007ced85608d27660182199221a42ee94383a0520bb5ed013a6e8cc80abba71f0100c912d2335eccde913ad0e303821096b05006219c3d204dcdac7308506aaeb02198381400ddcef3e6073691d6e24251a063812ab6c1140d257586806849b1c6035c49ce0019813e93c0ac5a211015c6846430ad56546204e4b8521c0f80343420082e60ca033b25d20819aa1c7f00e5944040078e6f16a01817160a049438f2880185c91922542cd8c601e9618ee85f91b206c40e19a3b407ee2013c01127123281f712b48c0219963ba038cd8d0903ee26683816a0649c40d0d610ba16cca746f03ef0a2990cdab6f1dc243dc108c1538c512002c320f3702020261b00259c104610de71ea80a7e5bed4004d9dea7c0b298583021d2de47f02d428d2900a122d9dc0fd41d8ec40fedc82009176d80f014f16a9580299b58a206d28315d0263528f4016b1808d005bd094de075c5014c01ec5ecd18081b4b4702e58bcaba06d48a50b03be1e094855f8f192c0e5815b2813b8aa5fa02344192005e88d41ec2f48600e60194ce53f01d22534289d39952ec0951878e602dcd108603b03121d80c4001a542089a890c00f21f2a211ed5f8b0814aa876900f182a96005f69e13001ae616a785d18b14bc2590ce4e807802ac4e08d00814c00a49a59c8264d9888e07366381d03b41884a01db06e0080eb00219e0040cf411038e26e838170a9b2180b248742e01a44d282004866e4b005b2be76849b5700fc06128b15103121eef001d683c1302e6c8d148074e2f0040376096ae85670898482ce8ba308045ebc44000e62a53a003032e1a40d54f90f20310b458d013b6386281900a171c07856fa6806c0724620a5e3030f8464a65830012d553a006dc6302b083f3f31e08c3b0609806a4f5c4c04bc70dfc12ce4e046010724773c27615d2b6057a7b99f025649ece81911c14b4019d890ce40187c63711b13b91088cc1ad8d40aa94482630a457e5c007d4570b013512a83c0ccc612e8011879a3410934def301a801950c8a8d1b2ba010a35e64032a3627e054e2830184d2040a7e05d68b0b700212392d81b685329028884845a05e08a45b03612043381b009d3280db41184806c43d02b08002692880711f8864022d7d83801eabc49a00ae2e52181ab01c3bc22b179102019809656110c5da1f01719646180b61170b8069e22cdc11085d020852ea743cc00d49249016b60c457082a4dee080962c84582cd4bb014030a2ba3b025a46cb101a300738407755b13c03c6ab0cb03380f0828560a2f08003b919bbe2398adc02007514d23000fad92c00d14610382352af41502b74560701899852a00b98f3912168c0843a025c044f800b92be1d0095c2ebd403749158d01275825004a52be16003b160142056e6f52a00a3524a7816710f5ac0c4c8f97804428557209a753460819083633846e43f42601b2b082f
private def patch24 := 0x52ca3dbb42745d3bf0131af21bd03f22e91e8171b616e007a06ee020028f9c210c710c64c020e99c634299c155ba3650cb52603d1540170170b4d268239cbd5c60442e4036033a5dc8e01e90e16f01054b285008420082113454f2cd08acb6f2586f5c6f08003167ee6601a967c5580c195c9fc09797f86814d2911ef015b4fd0a81d90c910c25bca2cee007871a6b00356666701951f557065058c85c029ebf895010560c3701991ca2f00b692486a060c24174027a4dc0e008cadb1f862616c170060a6fc6e028d4aa0d0138a3144045451e34e058237982
private def patch32 := 0x5088033e208604c85c
private def patch40 := 0x123cd712405f2d71d40c494741a00dbbd24f40661ed89c080c978f003831cb3105eea9a1d0314c519a0067a50670026c18f6182089da1e010f85103600a0ea45d114771c7e81f78ee5ec0f1914880150aca8f30aa92152d81e418905c0b2d74000072a7b0dc00b55e6e601b521512c4be50d34406ac4b1a300586588d85cf11a18c08956e2220430a459b136f206070595936560006d7d0e00130b452b033a2e20a853893178c89610031e06621d408
private def patch48 := 0x21a2b729c06a5a74f6103f07411030754b4408fec0107c0599d9c1201fa5533602ed5a73b08bec0e1d4125cb59dc081ab8c7600a87fca880b3bff43812b01d06c082cb389200247510f024a0ab4ac11e80031004c6f709408de6115681d7a448d81274748d4018220f3409ed7d274924d849318105481c480422ed5a014115780a01fc20e7b02ae598c321770c60a404424b0028190228a4462f54b5b2182aa747b0c8d1821a824603c2000539eda7e23e2f7445044e3f6738198b445b82869e7934278c2da56024a78a288995b6c2240bc0bcd7e00805731510c2798b4023498206c0015025f002b69f6ca085b1838d80b0bde2840435f2804084e9144802fb6a4af821b2132d451980ca200550e6045088873ae600b83d624003f4ea5ec13e4eecd7046d0a63b023388c2f010cc9daf80270eb5820bdf54261814e05ab580e8d143f0089229552018b47b6502338a400010c86531236f4bf8f903b45a8160a241613480b99a726007f62a5e20254726718424b169600d2593868084e78c7c005c7961e8101b1e86c31242f1ec01f4f0437033a590d6804d32d8c42641cea68158cd6cd00327644720082bbc1fc0e5d08bc016ce796250c1b3bc1605c3ada1c4035863dea034aea0a00b943faf4019e3063f40b95a6092117491eb51bf04663a82131910a00d6552b2408405350a0418198aa80773af08c09a5b794c015ed5ddc03f03f87a060d04b51410647a26016948e1f80aef3c32d82051c408c0205365320460356c11a8d6bc0806120dc36822712354c00a6c7a1301985373300d48feb34309c0282a0724a50330adc598da8175b0e3e80105c4a34036456abc03d42a4c1060602f410097d73bb805548e63b0acb6425785c19727a02559c310016fa9a9240a9b530ff80b037c34406ddb0258026c76ea50383450b501191fe9d010245c8d00408c1dc203090392981792098540f78c919e036c9ca55002f6da9500dc36921408955e3fe07b2620e00a656723c81fd0922780e083ebbe07606a13d135e42ac009792d43a80c812c31e0648675fe13e51f848892db0e4bc09c1463d80044d65210b294c8b481aaa076100e78d128806309259a03c807a9f81921358382c655a87621f2ac62202dd1db2001f20270882f349698e26029a98008fd3a54301ada621640439ad81817540896b08856ba47855c2d443c2da838b9c06b48f0f60164620c691001e596008099884a0084d682303d40e00685e08b83b44d90ebab4071e7947a039d364308055084a7c0add649c411a88fa4f09655a6e8007a34a1900c0548198033ccd05e01b765e2e015b2ce00009d8f9c2814468762112925a66c004525b8e0030d7635e06289ec43002e1df4780dd32205809e906bf246e22ed7910744d71201370f0914448198912155c6960402f919cfd80ae2e06280898a5c920254056810a73526b4017328710403f53dc0810c2c05590b0e15eec09ce0c714c0c74da300021ac8c760368132b080eb306118244d9204e03fe44254002b64e4e01b80cc51c0c60f22b02156c3917012e4d500019322a1e00650d74900644335b701ed5ba900002aee5bc47358086614166862f021d37b1000f92e43a805418987c028c76a4002c444cbd8106acc484087d6e16a01e4c681c02af3d8dd857a9217342e3066824027220a6f0b770488581b685249403bd8a83400e8bfd1b005b5c4b4806e2fe4380dcc559f80238a1dd50055411180086990938ac8107838044821a3c08026047a8117abf370475143b4201d49a9eb0ab44fc0181b016323806296b2600060bcd1e03343288b85b09412e40de85a0b200f61f2690a374c2c600d4ae8288023d6ea9405aa9544200763d517118791062803fd652c023924ea3803462fc5c055fa4141c022914c1804c49357303143f62d812e2a411c0330bec8c006cb9520033d3462200882c8524054d7608e01a4be0141b1d3ae2385692322ec4494d8c56248a645ef00cc5ba8300feabe0a400a95c2d805049a8d900e75d84981831cc3a829cd3b99003746d60d0a554e6880176a012e80b2d1a0fc1094aa5780b590a83781839d225c05090c3da11e2b941b02b646e46854526203c2c3cdc0f803eca7cdd088e57c9b818091156005215e216064e5a890123637ce5803fa3777002a40148e21146d21b01c84fca4805a2db0480a1d022a0118caf51711924bcc704c7a1873029f470baa04a08716903163062680302d71b80378744701656228f203381424890a9a965040b250091404f4609a6084657e7b00ea1c676c4ac0fe1d80210b0c5619835602905139aa6f006515195e030e6a5f0
private def patch56 := 0x51c024ec27e9f909e008850f250c891023e007fbec3440dcd4cbd028b05a85103bc54e5f819eb1235c05453953e0670a65c30b01513018023988b480be98c14803b8d2d770bfb18c5909693031884741a58101340cf048019c594e2048c020a2029b16f01e06e86c09b0a3e4d2dd059ba191b44d4ce495e04a0b18d6080963e1c002e30b35c05c0b6c8e00a8c3426136f05c5a80b32567500b01131a006883ec550254486988065a0f798085d3e18404ca94817
private def patch64 := 0x20b13c36c0501be94a053a97003
private def patch72 := 0x460078d9823305b5ac45c9dd2d610026070320c86a9170092b438780d9d243e00744aa84b028968e9e021581e294011073dc2052ad406403b4460510a008f82540f78029e000fcd74a001686621108fb8c89b420999b830071e0b8ef00de0093f013220977803218122c06448200103781bc01800fae23cc0795539fc229252227026135cd5050ca614b02cac6491206185a426
private def patch80 := 0x101054e5024b73af504b7be862427c1ff8300836821e804a61985c8131bd14c80511dcbec12ae4c72f04504ce3f01fe2f00080301d2c34038aff07303926a42802479523b02c75624a20434cd65d13775730680364051d81234791420056fd0fe01567ea0006290576b00c1daa31c0272f911e2ab06b0eb01e02f83884151f5a2204509c2be01536d51801c72e26680d0849d601386ab6b102581c97c009a07bc6c0bfdaf2b60238fac2501677c820016682ab6011444130605a0e38b9093c7be6a023b10c1740d70a951406c0ce4c200437c27002229f806006d0aa5fe168c41298033851316821b1bb4f42bc1b2a2c180a3f5ec146101287815eb892288a658044202d0f210209117aa46006b32f9340fc0df386071c77e2b03a61e123813e3971e810651594c071482e18020070ac680843ab5d8210ca8dfe3160f091b045525c3381dda536702c89a285c0734929d2027a5f50d0490bc814c4a856e4422514b9a2303f84b23a858434c2402fc43abce07b026e0602924b13c803d3c2380080db3b5c16fcbd455031b66c6b0508ad19640271a3c34081a8701c00833dd6c817d893a70230956524086862c7b03045e8d581702e67782fb4ad376150a9e264015f7645e0028b9c5bc4e0d708e2083874097098d003768108389448069d3e52206605c26603504350d020b94653830d406a180130e497604340b6858191b24180067d8146a18386f03c027b6da65052ab535c00278fd59016fca5960126a4f52e01e49c669804846cdd008541490e132c5d2a801ba27b63c2c517f28607d6209b5032b6241784063ac2b4024dd610e00c0e613201c30456c8158b4e26c10d008002029a232e113fe3ca09061584e3180d357396c12cca5e7602e83dd298067b7c5c40335a4bb007b2131ba01456cac8021405d1dc5070769901084e80530a2b6a2a6000537959c06f43859815064169d0aa454903050eb6839c2df9489f60454da8ac00e37323101b5a605f827dc015800160ce1db00be2c565011db620c40fb8e18e608243249501ba20b5e807e386354065073d860460ca5830bf70d09c82068902b800a9c39b005a8c111503d83a663020801916c0fb889a46163eb943d1c062140481653034602bd566ab62660b289a03d915eaa05b72811700ec0dc28e063cb480701886da0181fc0e51cc0ff01e12007fc0b02f01a9620df01c1a135380a7175aca1126d1182002e5e6ff81f01253540ba97505806a6a3c2e08646a4a785e41b700824b911cf005f251632105511d5d041723e9cc2130b155607da1787a027a0fb3c88d7889a940f80908be071681cfc029a6141d84ebb4a17c2395a6a5e06b847ddd02456367b01e99420f40f58930482374d245402da5828980e9b411480c2d5a03001fc6f289030c54c62810410ea080f702104005faaf04b03c51288800cb3433140e84dd98c0624a8c4013c3226630c673561bc096c964c6074a4e93003c40147a00ff30255404f59f1e2079a2c4480a2b6323e01ae1cf5740e44482d805d89d15501253a93801e400d00c0efc4191c06c4818e2033a3e2b580d6b02570080d8d81c0332af5d001632bf3e05c10495d8011d064b8176e128af00b04d315801d32d4440edc5602606e830d7b0a361f52d817c9d96e80501990dc050eaa14a019c6443801b51e91bc02ed9123217503f836000b0f747018b0337942eac4601c2270ae9ca008c5a6dc81c716706c4e20b4944073a3b09a01611933d019a9eb4d82a0d6680200d433a8401416443e015e2a41cc2a595d11606a05655f03364461a0154aae0880e5051190005c82e4300614f901054898c81802c44e4fe00d0bf557036438424018a94c6c42bd4873b810a4c8c3200c96049601569ad7800d10f018604ee795e8029455808056319f7402ba46c3c20386bec5c014c61e20844eb1a1482c309f3540284c345f116b4f2ed056c91d7702c1cfaa6a061a894b00ad6452a2858b1c45200094f647405380de0d01045c0a78156a733900b712b13e35ae9782e0a075946981411997900d8c891980316bc07603741261d809f2f130000b9273f001fa6b23a00c05e2790168833750037c59cb820c4ba50e02214eeb3018e0645ec086008c5205b641dae00dd5e60b011f9977b80cd8962141470a7c80024a1730581af0100940c883eaae04b62fa0201135ce17014ea5e0e82b28ed28c06a80b09002cb0fadc01859055680a092e19c05067918608645c05601951113f028a54c09206403052f02e13fc3e814724236426ad589b612a4b40441b0637416059514e1c004780d47c0194b645702ef2ce9e01901652140c505ba6616841c02102e03d827815184a7002c34c095a065e2f0c4008231d0e00642586b4063465c4800b0b08ec03252204e012a2670bc412d670be059c7bc17015816b138110a7e0340cac7104203fc9c500
private def patch88 := 0x2eae2c014a7cec804aa3f749031ec44afa014829f2d02aa7528882379c213c0a95d581c084a9646203086da6884092ffa24033c6662a02b41230f016176073003cb637308df1569a406f258a05016b5652a058a2fe0c42e1c9c3e805aac1cee13a83caad81ef10d5402da94c0cc05c291dfe029764c3b045eb632a0000d56402019ac098d03a42d6128075a698a027e452ce20180ce09a0ac555a388079b320502b3026c14042cb84b0036a2521084f3a2573c47c15c1041056ba48d088f2292181849aa0000cbc7012c0434785b1
private def patch96 := 0x22e1c04a80050d85a204acd2d09
private def patch104 := 0x4942be3284c03f433c05d4c1612583c321e4021470cdd01da2d631c0e3175a3e145891e8c02896a48f800c3676b8105c161aa074891d1102656a83f057aa8676000b1c78c6181c3041903d33ca3804553842980f1490a84179a5e4a30bcf26e1801c48e95880dc4d8a640026d2010013f2bb4001ba1835140e1cbb07c02f22ee6e11f95b855842e30e17405001c4a2011e845fa02005028681070ff8140a891a07a00d6b2c56
private def patch112 := 0x631170704124cc99f8078079260017a79ee4023002c76c2d413a4e800750601f01ff2df8e0886bcd7642f4d60b6e066ce4899042045ce0888fc0839c2a65ea07e008efb98103e261a07864b9122600ed19494c06dab91ee0c1b534750447b5a99008f1e12a4309cfa95c103d74cff0109bda3602da93b47e091c3f85209a774aea018aa3ea280251225ea1858769a011157ec3b00ca25bb7c11cccf026032cf5d35084b7e8650a24a093bc1128d7ab00910044750066727020060148c681204339a8023452b1704134f67701b63470280bf195baa15f472ead00d47c68b8108bd20e40aa134d320328d4e3b028c75c5301baa3c8ec11c8a490a111c21f1e090350367863004855007f5e6148055a6cec4017a4b568805abb26a4102128a74175cbe47701b478c8905eca5568c045543d880616db86110587c64f009c065c481164b71c408cc1ed0902596f6ca06229265800ac52fd0c089e37d4e044c3861081d19fd8602109185c2217eb269d1434052cc021a1b04b40f115a1fe02b4dc5f3141647259019a33e29829d884daa0414eb4d40a2e75056a071018c20114c99138175cb34ad001d57d4c81a12c47282461bd3b618667145501957781f820a9f240470b89328215b055aa103ab578588571ade7b011441782805829da4e012777a2c061916338c10900f2cc04363c2d6044517632062005034810a8cc83607e25fd9401a5738810014b7e6b410a0b69b60686c3c5c184676e50003f155ba00f50e9b2e05d6ce8a8011471ea905d92753f82fd8fc9ba02f6d81ac02145352e010327a9c007d863d9a175285587096c1f36c096c2199300fdcf0158147cc79bf01ac3755b0141b581802849b0a600302cddd413fe21ea301b32bc348029993c021316dd14104201bc1381113584d00a119928408460383a00796e4ba80ec9b1aa80fbcec80407dc61d1f016171a31020d8821b42439c49c607d40dd780bb8474578094b8c15420a9c7160035adf047029966e5300122a8978062110d1a377e87ca904110984284b3b7a3500c6d760361428d8815092770a22899e1fb79c0b68eec72073c928800ad36145989992c62240e8c02b90020eddcce0bf32780b01712ff0400b094eb8617be4551d2be90d68e8199aae3a80ffc1e0221318cb99200dc59d13014ab2217c0e08eb31000f4bd2010391172e4000cb742d82b597c82a16ce9d48d00136ca840113b411c82c955c91200ce8228800b06da4e800ab3c60c0f00bc20402506a29700d46d605803436d11c47715e3f427d22a43b135e304e181df02055c05d5ac8703440cd837038c086d885b31a16940b9d01bdc2700824f413414ba72813b21886002b40f54a02dccad2c02ae5b85c804532a56c0c1cadbf8269a135d903b32c617056d17c8400e00f099e008ed1cce01d86583081412816d00e84cc0d4060aa14e208c866a87009c1d79980065a09301180cd8e202035b6b705be07d5c00a1917bb20012c713701f55cca30174a81360057c874f41632954a30322002ea81d48120a40e945e0160688189aa03a511c11018e95e6b407557f98802bcc705501443292e052905f90c0ce50b0bc043ebb04701265c4bb852e2ab4d02d6cb724806566e55001fc5bc7f05c888817c022ccbcb81720150490313310c4013dab516801918d058067c17185038a112060d2eabf1ac0dd0a38ce06d846cea02b321afc05748d575c0bed149e006d82dd0a031f4065e0013b121b00d3c86a7006a83cd32027e4f8948512aca2540a114f000013869a49026355c3c81a106959020e87accc031aba0e011405f4558c991a68f847d83648416cc034f303233b26100cc9718e00cb877ac62380b50e0035c17e7a84b72a85f4a9c0b5bde017c5424d0aa14b27a852fa9d00405ac69498167a2a13b022852e8b00159399400d9c5783806805f07900a15e848008facd4a8003578158015cbcc2c00824baeb80ceac33d820096f9f806ba1f063029a334d8817b9ec33c097cf4b6005b0848d601155ce2201841dd1cc064d6905e13e0ae40c02984b80180a0adc13c287486c16068e2b8a901945806180baa696600bf4572e4060a71462018e518ab80eb93c84443416a9441014ad92f009a3cafe8556a1e25005185e45e05de5bd1c02184a2a0807c2ca1a8050d608640096b385a00565983a809a2bf1cc03ed620e031baa1d6308271911a092825e2340995290da0328a6ce709935347504032b83840c7c8783822d6ac40a
private def patch120 := 0xc0200f2a86560600f80c24e759404c42c7030473330650018bd45f8038df895418ee2cc8001277a41881f8a7226c020de784c047e466da04520a80c815585eae4248daa3e41354e80a703f9298a981738899e82fa09ea08273470d18111837d3c8803b0c65c4df49c2ea17081313d02042a31f09292c23202e3c1b0f414ce2ea230911534d2852329837c6c40f60a003d4ae0e903161a697810d8db81809b49f3840104b14c5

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
