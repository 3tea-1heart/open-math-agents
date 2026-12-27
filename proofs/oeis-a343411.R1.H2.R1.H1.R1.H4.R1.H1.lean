import OMAReductions.R_oeis_a343411_R1_H2_R1_H1_R1_H4_R1

/-!
For each residue r modulo 128 with r % 4 = 3 the bit numbered b certifies the value
550000000 + r - 128b. Combine the two floor terms first, shifting the longer
row by each member of the shorter one. For speed, skip row pairs in which
both rows have fewer than 9 entries. Then add even cubes and powers of two
with exponent at least seven. The final 10122 tuples are packed in 37-bit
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
  sound : ∀ b, bits.testBit b = true → ∃ j, f j + 128*b = 550000000 + rem

private def mkRow (f : ℕ → ℕ) (r p : ℕ) : Row f where
  rem := r
  bits := tree f 11 r 8 4296875 p
  sound := by
    intro b h
    exact tree_sound h

private def moved (word s r v : ℕ) : ℕ :=
  if (v+s) % 128 = r then word >>> ((v+s) / 128) else 0

private theorem moved_sound {word s r v b : ℕ} (h : (moved word s r v).testBit b = true) :
    ∃ c, word.testBit c = true ∧ ∀ a, a + 128*c = 550000000 + s →
      a + v + 128*b = 550000000 + r := by
  unfold moved at h
  split at h
  · rw [Nat.testBit_shiftRight] at h
    exact ⟨_, h, by omega⟩
  · simp at h

private def joinRows {f : ℕ → ℕ} (g : ℕ → ℕ) (r : ℕ) (a : Row f) (p : ℕ) : ℕ :=
  collect (fun j => moved a.bits a.rem r (g j)) 2048 160 p

private theorem joinRows_sound {f g : ℕ → ℕ} {a : Row f} {r p b : ℕ}
    (h : (joinRows g r a p).testBit b = true) :
    ∃ i j, f i + g j + 128*b = 550000000 + r := by
  obtain ⟨j, hj⟩ := collect_sound h
  obtain ⟨c, hc, add⟩ := moved_sound hj
  obtain ⟨i, hi⟩ := a.sound c hc
  exact ⟨i, j, add _ hi⟩


private def powers : ℕ := 0x5ab49ca307b9ac5a928398a418820
private def pairRep (a : ℕ) : Prop := ∃ y z, Y y + Z z = a
private def sumRep (a : ℕ) : Prop := ∃ x y z, X x + Y y + Z z = a

private structure Strip (P : ℕ → Prop) (r : ℕ) where
  bits : ℕ
  sound : ∀ b, bits.testBit b = true → ∃ a, P a ∧ a + 128*b = 550000000 + r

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
    (h : (gather l).testBit b = true) : ∃ v, P v ∧ v + 128*b = 550000000 + r := by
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
    (he : n + 128*b = 550000000 + r) (h : (regular rows).testBit b = true) : represented n := by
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
  let patches := tree extra 37 r 10 4296875 p
  let mask := 2^3515626 - 1
  (regular rows ||| patches) &&& mask = mask

private def goal (r : ℕ) : Prop := ∀ n : ℕ, 100000000 < n → n ≤ 550000000 →
    n % 4 = 3 → n % 128 = r → represented n

private theorem of_checked {r : ℕ} (rows : List (Strip sumRep r)) (p : ℕ)
    (h : checked rows p) : goal r := by
  intro n lo hi hpos hr
  let b := 4296875 - n/128
  have he : n + 128*b = 550000000 + r := by dsimp [b]; omega
  have hb : b < 3515626 := by unfold b; omega
  have hm : ((2^3515626-1 : ℕ).testBit b) = true := by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact hb
  unfold checked at h
  have hbit := congrArg (fun w : ℕ => w.testBit b) h
  rw [Nat.testBit_and, hm, Bool.and_true, Nat.testBit_or, Bool.or_eq_true] at hbit
  rcases hbit with hit | hit
  · exact regular_sound he hit
  · obtain ⟨j, hval⟩ := tree_sound hit
    change extra j + 128*b = 550000000 + r at hval
    exact ⟨j%1024+1, j/1024%2048+1, j/2097152%2048+1, j/4294967296,
      Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, Nat.add_right_cancel (hval.trans he.symm)⟩

private def rowY0 := mkRow Y 0 0x203c007fefddf7be77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b07600bfd7baef5ceb7d6bacf58eafd5baaf54ea7d4ba8f50e9fd3ba6f4ce97d2ba4f48e8fd1ba2f44e87d0ba0f40e800ff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c800ff1ee3bc738df1ae33c638bf16e2bc5389f12e23c4387f0ee1bc3385f0ae13c2383f06e0bc1381f02e03c03800
private def z3 := 0x1cc3524307484c052
private def rowZ2 := mkRow Z 2 0x903085e0b966c2c0550a4142c784c092118225830801
private def y1 := 0x6f49e8bd07a
private def rowZ0 := mkRow Z 0 0x4979011fe33c4f86f07e03bef7aeefdd3b8f6eed7da3b2f62ec017fae759eadd4fa874de95d1fa2741e7dcef9c735e65cc017f2ce53c9b91f20e3bc6b8bf14e23c3b85f08e0bc0b800
private def y3 := 0x72ca58cb096
private def rowY4 := mkRow Y 4 0x401782e05a0b18602b0540a41430804e0981282460808c11021040c001
private def z127 := 0x23f4045fca10bf104
private def rowZ125 := mkRow Z 125 0x23ec1d7d0f99deb5d5faa753426647a774be91d1d03985e85d
private def y6 := 0x768ad0da0b4
private def rowZ120 := mkRow Z 120 0x11261c3e9712ca564ab84d2824d49492703a444829
private def y11 := 0x68c918a3046
private def rowY12 := mkRow Y 12 0x7eaf21dab7566abd5642b54ea8d4fa9c836a5d49a8f51902d43a835
private def z119 := 0x23e4365f8ad8be136
private def rowZ114 := mkRow Z 114 0x90d115f2b8564ac1962a6540a694c31451ca21412806
private def y17 := 0x7b4b68ed0da
private def rowY20 := mkRow Y 20 0x7f2ee5bcb78672be55ca794f08e4fc9b92f25e09c8f91721e43c039
private def z111 := 0x1f73744dc7d077074
private def rowZ109 := mkRow Z 109 0x238c11762d61ab3515e2a45189d83ac744b89111621602b051
private def y22 := 0x6288508a014
private def rowZ106 := mkRow Z 106 0x9271ee31c4b87d0ce0dc037d6f4dddba3716dcdadb43656c4d7dae3596af959a9b5069ad29a3b44682cf99db3866acc997b2c652c9f13323640c758d317628c458730b610c15813
private def y25 := 0x6148288500a
private def rowZ104 := mkRow Z 104 0x11b606bad750d3576a8d45a8a0e696d21a2b45404d
private def y27 := 0x74ca98d30a6
private def rowY28 := mkRow Y 28 0x7daeb5b6b2d650bb556a6d45a8a0f69ad2da4b4940ed15a1b416828
private def z103 := 0x1f63a64d8898760a6
private def rowY32 := mkRow Y 32 0x4037e6f8de9bc3780ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586b0159aa3526a0d39a634a690d19a2342680cf99e33a670ce01b334664cc19732c654ca193324644c818f31c634c618c016628c498830e618c2984306608c09803
private def z99 := 0x1fc3b24f08c87c0b2
private def rowZ98 := mkRow Z 98 0x9330e5fb3d96f2c655ca764b27e4cc9391ec3643c819
private def y33 := 0x6748e89d03a
private def rowY36 := mkRow Y 36 0x7e2f61d8b71662bc56c2b14e28c4f89d83625c4988f11b02c438831
private def z95 := 0x23235e5c8778b205e
private def rowZ93 := mkRow Z 93 0x12562444686af55bab15590b195aa553ea654a414626a3543a815
private def y38 := 0x6e89d0ba074
private def rowZ88 := mkRow Z 88 0x93118600ba1682c6170a81442704cc16120228420818
private def y43 := 0x40660c81883006
private def rowY44 := mkRow Y 44 0x7cae95c436564ab9552a884ca894f29a5310594928e514a22032825
private def z87 := 0x1259ae3163b86582e016
private def rowZ85 := mkRow Z 85 0x123e3bc5f88f0be0bc007feff9f3bcf76ee7dc3b6f6aecfd93b0f5eeb7d63aaf52ea013fa7e4ce93d1ba1f40e7bceb9bf34e63cbb95f28e4bc8b9001fe3f8738cf16e27c4386f0ae0fc1380f
private def y46 := 0x748a90d20a4
private def rowZ82 := mkRow Z 82 0x1175feb9d6cccf56ea7d43a798de95d1fa2743303d
private def y49 := 0x734a68cd09a
private def rowY52 := mkRow Y 52 0x7d2ea5b4b38652ba554a694708a4f49a92d24e0948e91521a41c029
private def z79 := 0x2273d459c950a70d4
private def rowZ77 := mkRow Z 77 0x122614bc9770ed9b4b095529251c2363d2624948c91702d834809
private def y54 := 0x7a8b50ea0d4
private def rowZ72 := mkRow Z 72 0x90b096043c56cac1552a8848a794c292521031432805
private def y59 := 0x6cc998b3066
private def rowY60 := mkRow Y 60 0x7d0f75ceb5d63aba16ea9d4ba874f41dd33a5748e8e81ba2742e81d
private def z71 := 0x226406598a18a6106
private def rowZ66 := mkRow Z 66 0x115a28bf1722cc56b2d14e2844d89562a23c448831
private def y65 := 0x7f4be8fd0fa
private def rowZ64 := mkRow Z 64 0x9171ce2dc4385704dfdbe3796f01d9b9b706dada9b3b646c2d79adb586aad49a7b4c692d2023343680cf59d337668cc59732b650c959131f638c658c016626c4186b0a60ec1180b
private def y67 := 0x62c8588b016
private def rowY68 := mkRow Y 68 0x7c2e85cc361642b8550a984c2884f09a1330584908e114226030821
private def z63 := 0x1df34447c7105f044
private def rowZ61 := mkRow Z 61 0x226bed71acb59432659a9b5069ad350698a68ed11a0b414026
private def y70 := 0x6688d09a034
private def rowZ56 := mkRow Z 56 0x11e60cbb96f0d657ca994727e0ec9792322e43c059
private def y75 := 0x78cb18e30c6
private def rowY76 := mkRow Y 76 0x7aae55aab4862ab554aa55490854ea9952aa5208a8d512a15424015
private def z55 := 0x1de3764787d85e076
private def rowZ50 := mkRow Z 50 0x11d60abc676ad557aa9548c8d4ea97522a3185a855
private def y81 := 0x6b4968ad05a
private def rowY84 := mkRow Y 84 0x7f0f65ccb59632be16ca994b2864fc1d93325648c8f81b22642c819
private def z47 := 0x21a32e5686b89a02e
private def rowZ45 := mkRow Z 45 0x220c1882cf85c0b21582a614b261402684a091822c38440821
private def y86 := 0x728a50ca094
private def rowZ42 := mkRow Z 42 0x90f1be2bc3f84f03dfbbdf78eebdcbb7f6fcd9da7b3763ec1d77ad757ea9d47a774be91d17a173fe7f8f39cf36e67cc396f2ae4fc9390f1ee37c638af12e1fc3f06709e0dc0f807
private def y89 := 0x714a28c508a
private def rowZ40 := mkRow Z 40 0x11a21ebdd6fac75742bd4ba7f4ce96827a3743e81d
private def y91 := 0x64c89893026
private def rowY92 := mkRow Y 92 0x79aea1c6b4d61ab355428d49a834e69a831a534868cd1502342680d
private def z39 := 0x23332c5cc6b0b302c
private def rowY96 := mkRow Y 96 0x7f6fadedbcb776eadcdb8b6f6dadadb4b680ced95b1b616bed75adb596aed55a9b5169ed35a5b4969011da2b43682cfd9eb3b672cdd9ab33662cbd96b2b652ca013b25646c858fb1d636c658bb15626c4587b0d616c258400760ac0d80b
private def z35 := 0x2393385e46e0b9038
private def rowZ34 := mkRow Z 34 0x11a604ba9692cd974a89452724db1692122a424836
private def y97 := 0x774ae8dd0ba
private def rowY100 := mkRow Y 100 0x7a2e45ac351622b4548a584a2844e89912b0544888d112216028811
private def z31 := 0x20f3a453c8908f0a4
private def rowZ29 := mkRow Z 29 0x232c0574ae21c33455caa1512a0840c714b290514a22043045
private def y102 := 0x7e8bd0fa0f4
private def rowZ24 := mkRow Z 24 0x9230c5ec3d16e2c4558a584a27c4c89311b034438811
private def y107 := 0x70ca18c3086
private def rowY108 := mkRow Y 108 0x40578ae15a2b0860ab1542a45410814e298528a420828c510a11404005
private def z23 := 0x20e3d65389588e0d6
private def rowZ21 := mkRow Z 21 0x93720e35c5387708e05bf37b6f0dd5b936f6d8da5b4067cccd8db035d6b4d5daa35169cd2da4345684cfd9e3396700df1b333660cb595327648c858f31b630c558930f618c2584007c0cc0d803
private def y110 := 0x64889092024
private def rowZ18 := mkRow Z 18 0x91b0b6133cd6dac3556aa649a7b4c692d24c3343680d
private def y113 := 0x6348688d01a
private def rowY116 := mkRow Y 116 0x792ee1c4b49612b255c289492824e49b8312524848c917022424809
private def z15 := 0x1251c731441c65047014
private def rowZ13 := mkRow Z 13 0x23c4768b2fe5ccb395f0bd96ca794326e4bc1762b23e44c839
private def y118 := 0x6a8950aa054
private def rowZ8 := mkRow Z 8 0x1155fab95690cd56aa7542a720da9551ea25424035
private def y123 := 0x7ccb98f30e6
private def rowY124 := mkRow Y 124 0x7faef5beb6867abf55ea7d4d08f4fe9bd2fa5a09e8fd17a1f43403d
private def z7 := 0x1c634641871846046
private def pairs3 := ([
    fromY 3 rowY0 z3,
    fromZ 3 rowZ2 y1,
    fromZ 3 rowZ0 y3,
    fromY 3 rowY4 z127,
    fromZ 3 rowZ125 y6,
    fromZ 3 rowZ120 y11,
    fromY 3 rowY12 z119,
    fromZ 3 rowZ114 y17,
    fromY 3 rowY20 z111,
    fromZ 3 rowZ109 y22,
    fromZ 3 rowZ106 y25,
    fromZ 3 rowZ104 y27,
    fromY 3 rowY28 z103,
    fromY 3 rowY32 z99,
    fromZ 3 rowZ98 y33,
    fromY 3 rowY36 z95,
    fromZ 3 rowZ93 y38,
    fromZ 3 rowZ88 y43,
    fromY 3 rowY44 z87,
    fromZ 3 rowZ85 y46,
    fromZ 3 rowZ82 y49,
    fromY 3 rowY52 z79,
    fromZ 3 rowZ77 y54,
    fromZ 3 rowZ72 y59,
    fromY 3 rowY60 z71,
    fromZ 3 rowZ66 y65,
    fromZ 3 rowZ64 y67,
    fromY 3 rowY68 z63,
    fromZ 3 rowZ61 y70,
    fromZ 3 rowZ56 y75,
    fromY 3 rowY76 z55,
    fromZ 3 rowZ50 y81,
    fromY 3 rowY84 z47,
    fromZ 3 rowZ45 y86,
    fromZ 3 rowZ42 y89,
    fromZ 3 rowZ40 y91,
    fromY 3 rowY92 z39,
    fromY 3 rowY96 z35,
    fromZ 3 rowZ34 y97,
    fromY 3 rowY100 z31,
    fromZ 3 rowZ29 y102,
    fromZ 3 rowZ24 y107,
    fromY 3 rowY108 z23,
    fromZ 3 rowZ21 y110,
    fromZ 3 rowZ18 y113,
    fromY 3 rowY116 z15,
    fromZ 3 rowZ13 y118,
    fromZ 3 rowZ8 y123,
    fromY 3 rowY124 z7] : List (Strip pairRep 3))
private def y5 := 0x7a4b48e90d2
private def y7 := 0x75cab8d70ae
private def y10 := 0x718a30c608c
private def z123 := 0x1e535049474065050
private def y15 := 0x6bc978af05e
private def z115 := 0x122221308584620a1008
private def y21 := 0x6648c899032
private def y26 := 0x7d8bb0f60ec
private def z107 := 0x22033a5806e8a003a
private def y29 := 0x6c4988b1062
private def y31 := 0x77caf8df0be
private def y37 := 0x724a48c9092
private def y42 := 0x698930a604c
private def z91 := 0x2153b05548c0950b0
private def y47 := 0x63c8788f01e
private def y50 := 0x6f89f0be07c
private def z83 := 0x1b43223d068834022
private def y53 := 0x7e4bc8f90f2
private def y58 := 0x758ab0d60ac
private def z75 := 0x1cd3204346804d020
private def y63 := 0x6fc9f8bf07e
private def z67 := 0x22c4125b0a48ac112
private def y69 := 0x6a4948a9052
private def y71 := 0x65c8b89702e
private def y74 := 0x6188308600c
private def z59 := 0x122a0830a5206288800a
private def y79 := 0x7bcb78ef0de
private def z51 := 0x1e438249080864082
private def y85 := 0x764ac8d90b2
private def y90 := 0x6d89b0b606c
private def z43 := 0x1fd3804f48007d080
private def y93 := 0x7c4b88f10e2
private def y95 := 0x67c8f89f03e
private def y101 := 0x62484889012
private def y106 := 0x798b30e60cc
private def z27 := 0x23836a5e07a8b806a
private def y111 := 0x73ca78cf09e
private def y114 := 0x7f8bf0fe0fc
private def z19 := 0x2143e2550988940e2
private def y117 := 0x6e49c8b9072
private def y122 := 0x6588b09602c
private def z11 := 0x22d3e05b4980ad0e0
private def y127 := 0x7fcbf8ff0fe
private def pairs7 := ([
    fromY 7 rowY0 z7,
    fromY 7 rowY4 z3,
    fromZ 7 rowZ2 y5,
    fromZ 7 rowZ0 y7,
    fromZ 7 rowZ125 y10,
    fromY 7 rowY12 z123,
    fromZ 7 rowZ120 y15,
    fromY 7 rowY20 z115,
    fromZ 7 rowZ114 y21,
    fromZ 7 rowZ109 y26,
    fromY 7 rowY28 z107,
    fromZ 7 rowZ106 y29,
    fromZ 7 rowZ104 y31,
    fromY 7 rowY32 z103,
    fromY 7 rowY36 z99,
    fromZ 7 rowZ98 y37,
    fromZ 7 rowZ93 y42,
    fromY 7 rowY44 z91,
    fromZ 7 rowZ88 y47,
    fromZ 7 rowZ85 y50,
    fromY 7 rowY52 z83,
    fromZ 7 rowZ82 y53,
    fromZ 7 rowZ77 y58,
    fromY 7 rowY60 z75,
    fromZ 7 rowZ72 y63,
    fromY 7 rowY68 z67,
    fromZ 7 rowZ66 y69,
    fromZ 7 rowZ64 y71,
    fromZ 7 rowZ61 y74,
    fromY 7 rowY76 z59,
    fromZ 7 rowZ56 y79,
    fromY 7 rowY84 z51,
    fromZ 7 rowZ50 y85,
    fromZ 7 rowZ45 y90,
    fromY 7 rowY92 z43,
    fromZ 7 rowZ42 y93,
    fromZ 7 rowZ40 y95,
    fromY 7 rowY96 z39,
    fromY 7 rowY100 z35,
    fromZ 7 rowZ34 y101,
    fromZ 7 rowZ29 y106,
    fromY 7 rowY108 z27,
    fromZ 7 rowZ24 y111,
    fromZ 7 rowZ21 y114,
    fromY 7 rowY116 z19,
    fromZ 7 rowZ18 y117,
    fromZ 7 rowZ13 y122,
    fromY 7 rowY124 z11,
    fromZ 7 rowZ8 y127] : List (Strip pairRep 7))
private def y9 := 0x754aa8d50aa
private def y14 := 0x7c8b90f20e4
private def y19 := 0x7ecbd8fb0f6
private def y30 := 0x688910a2044
private def y35 := 0x6ac958ab056
private def y41 := 0x6d49a8b506a
private def y51 := 0x76cad8db0b6
private def y57 := 0x794b28e50ca
private def y62 := 0x40460881082004
private def y73 := 0x6548a89502a
private def y78 := 0x6c8990b2064
private def y83 := 0x6ec9d8bb076
private def y94 := 0x788b10e20c4
private def y99 := 0x7acb58eb0d6
private def y105 := 0x7d4ba8f50ea
private def y115 := 0x66c8d89b036
private def y121 := 0x694928a504a
private def y126 := 0x708a10c2084
private def pairs11 := ([
    fromY 11 rowY0 z11,
    fromZ 11 rowZ8 y3,
    fromY 11 rowY4 z7,
    fromZ 11 rowZ2 y9,
    fromZ 11 rowZ0 y11,
    fromY 11 rowY12 z127,
    fromZ 11 rowZ125 y14,
    fromZ 11 rowZ120 y19,
    fromY 11 rowY20 z119,
    fromZ 11 rowZ114 y25,
    fromY 11 rowY28 z111,
    fromZ 11 rowZ109 y30,
    fromY 11 rowY32 z107,
    fromZ 11 rowZ106 y33,
    fromZ 11 rowZ104 y35,
    fromY 11 rowY36 z103,
    fromZ 11 rowZ98 y41,
    fromY 11 rowY44 z95,
    fromZ 11 rowZ93 y46,
    fromZ 11 rowZ88 y51,
    fromY 11 rowY52 z87,
    fromZ 11 rowZ85 y54,
    fromZ 11 rowZ82 y57,
    fromY 11 rowY60 z79,
    fromZ 11 rowZ77 y62,
    fromZ 11 rowZ72 y67,
    fromY 11 rowY68 z71,
    fromZ 11 rowZ66 y73,
    fromZ 11 rowZ64 y75,
    fromY 11 rowY76 z63,
    fromZ 11 rowZ61 y78,
    fromZ 11 rowZ56 y83,
    fromY 11 rowY84 z55,
    fromZ 11 rowZ50 y89,
    fromY 11 rowY92 z47,
    fromZ 11 rowZ45 y94,
    fromY 11 rowY96 z43,
    fromZ 11 rowZ42 y97,
    fromZ 11 rowZ40 y99,
    fromY 11 rowY100 z39,
    fromZ 11 rowZ34 y105,
    fromY 11 rowY108 z31,
    fromZ 11 rowZ29 y110,
    fromZ 11 rowZ24 y115,
    fromY 11 rowY116 z23,
    fromZ 11 rowZ21 y118,
    fromZ 11 rowZ18 y121,
    fromY 11 rowY124 z15,
    fromZ 11 rowZ13 y126] : List (Strip pairRep 11))
private def y2 := 0x6b8970ae05c
private def y13 := 0x40260480881002
private def y18 := 0x778af0de0bc
private def y23 := 0x61c8388700e
private def y34 := 0x6388708e01c
private def y39 := 0x6dc9b8b706e
private def y45 := 0x784b08e10c2
private def y55 := 0x79cb38e70ce
private def y61 := 0x64488891022
private def y66 := 0x7b8b70ee0dc
private def y77 := 0x704a08c1082
private def y82 := 0x6788f09e03c
private def y87 := 0x71ca38c708e
private def y98 := 0x738a70ce09c
private def y103 := 0x7dcbb8f70ee
private def y109 := 0x684908a1042
private def y119 := 0x69c938a704e
private def y125 := 0x744a88d10a2
private def pairs15 := ([
    fromY 15 rowY0 z15,
    fromZ 15 rowZ13 y2,
    fromY 15 rowY4 z11,
    fromZ 15 rowZ8 y7,
    fromY 15 rowY12 z3,
    fromZ 15 rowZ2 y13,
    fromZ 15 rowZ0 y15,
    fromZ 15 rowZ125 y18,
    fromY 15 rowY20 z123,
    fromZ 15 rowZ120 y23,
    fromY 15 rowY28 z115,
    fromZ 15 rowZ114 y29,
    fromY 15 rowY32 z111,
    fromZ 15 rowZ109 y34,
    fromY 15 rowY36 z107,
    fromZ 15 rowZ106 y37,
    fromZ 15 rowZ104 y39,
    fromY 15 rowY44 z99,
    fromZ 15 rowZ98 y45,
    fromZ 15 rowZ93 y50,
    fromY 15 rowY52 z91,
    fromZ 15 rowZ88 y55,
    fromZ 15 rowZ85 y58,
    fromY 15 rowY60 z83,
    fromZ 15 rowZ82 y61,
    fromZ 15 rowZ77 y66,
    fromY 15 rowY68 z75,
    fromZ 15 rowZ72 y71,
    fromY 15 rowY76 z67,
    fromZ 15 rowZ66 y77,
    fromZ 15 rowZ64 y79,
    fromZ 15 rowZ61 y82,
    fromY 15 rowY84 z59,
    fromZ 15 rowZ56 y87,
    fromY 15 rowY92 z51,
    fromZ 15 rowZ50 y93,
    fromY 15 rowY96 z47,
    fromZ 15 rowZ45 y98,
    fromY 15 rowY100 z43,
    fromZ 15 rowZ42 y101,
    fromZ 15 rowZ40 y103,
    fromY 15 rowY108 z35,
    fromZ 15 rowZ34 y109,
    fromZ 15 rowZ29 y114,
    fromY 15 rowY116 z27,
    fromZ 15 rowZ24 y119,
    fromZ 15 rowZ21 y122,
    fromY 15 rowY124 z19,
    fromZ 15 rowZ18 y125] : List (Strip pairRep 15))
private def pairs19 := ([
    fromY 19 rowY0 z19,
    fromZ 19 rowZ18 y1,
    fromY 19 rowY4 z15,
    fromZ 19 rowZ13 y6,
    fromZ 19 rowZ8 y11,
    fromY 19 rowY12 z7,
    fromZ 19 rowZ2 y17,
    fromZ 19 rowZ0 y19,
    fromY 19 rowY20 z127,
    fromZ 19 rowZ125 y22,
    fromZ 19 rowZ120 y27,
    fromY 19 rowY28 z119,
    fromY 19 rowY32 z115,
    fromZ 19 rowZ114 y33,
    fromY 19 rowY36 z111,
    fromZ 19 rowZ109 y38,
    fromZ 19 rowZ106 y41,
    fromZ 19 rowZ104 y43,
    fromY 19 rowY44 z103,
    fromZ 19 rowZ98 y49,
    fromY 19 rowY52 z95,
    fromZ 19 rowZ93 y54,
    fromZ 19 rowZ88 y59,
    fromY 19 rowY60 z87,
    fromZ 19 rowZ85 y62,
    fromZ 19 rowZ82 y65,
    fromY 19 rowY68 z79,
    fromZ 19 rowZ77 y70,
    fromZ 19 rowZ72 y75,
    fromY 19 rowY76 z71,
    fromZ 19 rowZ66 y81,
    fromZ 19 rowZ64 y83,
    fromY 19 rowY84 z63,
    fromZ 19 rowZ61 y86,
    fromZ 19 rowZ56 y91,
    fromY 19 rowY92 z55,
    fromY 19 rowY96 z51,
    fromZ 19 rowZ50 y97,
    fromY 19 rowY100 z47,
    fromZ 19 rowZ45 y102,
    fromZ 19 rowZ42 y105,
    fromZ 19 rowZ40 y107,
    fromY 19 rowY108 z39,
    fromZ 19 rowZ34 y113,
    fromY 19 rowY116 z31,
    fromZ 19 rowZ29 y118,
    fromZ 19 rowZ24 y123,
    fromY 19 rowY124 z23,
    fromZ 19 rowZ21 y126] : List (Strip pairRep 19))
private def pairs23 := ([
    fromY 23 rowY0 z23,
    fromZ 23 rowZ21 y2,
    fromY 23 rowY4 z19,
    fromZ 23 rowZ18 y5,
    fromZ 23 rowZ13 y10,
    fromY 23 rowY12 z11,
    fromZ 23 rowZ8 y15,
    fromY 23 rowY20 z3,
    fromZ 23 rowZ2 y21,
    fromZ 23 rowZ0 y23,
    fromZ 23 rowZ125 y26,
    fromY 23 rowY28 z123,
    fromZ 23 rowZ120 y31,
    fromY 23 rowY32 z119,
    fromY 23 rowY36 z115,
    fromZ 23 rowZ114 y37,
    fromZ 23 rowZ109 y42,
    fromY 23 rowY44 z107,
    fromZ 23 rowZ106 y45,
    fromZ 23 rowZ104 y47,
    fromY 23 rowY52 z99,
    fromZ 23 rowZ98 y53,
    fromZ 23 rowZ93 y58,
    fromY 23 rowY60 z91,
    fromZ 23 rowZ88 y63,
    fromZ 23 rowZ85 y66,
    fromY 23 rowY68 z83,
    fromZ 23 rowZ82 y69,
    fromZ 23 rowZ77 y74,
    fromY 23 rowY76 z75,
    fromZ 23 rowZ72 y79,
    fromY 23 rowY84 z67,
    fromZ 23 rowZ66 y85,
    fromZ 23 rowZ64 y87,
    fromZ 23 rowZ61 y90,
    fromY 23 rowY92 z59,
    fromZ 23 rowZ56 y95,
    fromY 23 rowY96 z55,
    fromY 23 rowY100 z51,
    fromZ 23 rowZ50 y101,
    fromZ 23 rowZ45 y106,
    fromY 23 rowY108 z43,
    fromZ 23 rowZ42 y109,
    fromZ 23 rowZ40 y111,
    fromY 23 rowY116 z35,
    fromZ 23 rowZ34 y117,
    fromZ 23 rowZ29 y122,
    fromY 23 rowY124 z27,
    fromZ 23 rowZ24 y127] : List (Strip pairRep 23))
private def pairs27 := ([
    fromY 27 rowY0 z27,
    fromZ 27 rowZ24 y3,
    fromY 27 rowY4 z23,
    fromZ 27 rowZ21 y6,
    fromZ 27 rowZ18 y9,
    fromY 27 rowY12 z15,
    fromZ 27 rowZ13 y14,
    fromZ 27 rowZ8 y19,
    fromY 27 rowY20 z7,
    fromZ 27 rowZ2 y25,
    fromZ 27 rowZ0 y27,
    fromY 27 rowY28 z127,
    fromZ 27 rowZ125 y30,
    fromY 27 rowY32 z123,
    fromZ 27 rowZ120 y35,
    fromY 27 rowY36 z119,
    fromZ 27 rowZ114 y41,
    fromY 27 rowY44 z111,
    fromZ 27 rowZ109 y46,
    fromZ 27 rowZ106 y49,
    fromZ 27 rowZ104 y51,
    fromY 27 rowY52 z103,
    fromZ 27 rowZ98 y57,
    fromY 27 rowY60 z95,
    fromZ 27 rowZ93 y62,
    fromZ 27 rowZ88 y67,
    fromY 27 rowY68 z87,
    fromZ 27 rowZ85 y70,
    fromZ 27 rowZ82 y73,
    fromY 27 rowY76 z79,
    fromZ 27 rowZ77 y78,
    fromZ 27 rowZ72 y83,
    fromY 27 rowY84 z71,
    fromZ 27 rowZ66 y89,
    fromZ 27 rowZ64 y91,
    fromY 27 rowY92 z63,
    fromZ 27 rowZ61 y94,
    fromY 27 rowY96 z59,
    fromZ 27 rowZ56 y99,
    fromY 27 rowY100 z55,
    fromZ 27 rowZ50 y105,
    fromY 27 rowY108 z47,
    fromZ 27 rowZ45 y110,
    fromZ 27 rowZ42 y113,
    fromZ 27 rowZ40 y115,
    fromY 27 rowY116 z39,
    fromZ 27 rowZ34 y121,
    fromY 27 rowY124 z31,
    fromZ 27 rowZ29 y126] : List (Strip pairRep 27))
private def pairs31 := ([
    fromY 31 rowY0 z31,
    fromZ 31 rowZ29 y2,
    fromY 31 rowY4 z27,
    fromZ 31 rowZ24 y7,
    fromZ 31 rowZ21 y10,
    fromY 31 rowY12 z19,
    fromZ 31 rowZ18 y13,
    fromZ 31 rowZ13 y18,
    fromY 31 rowY20 z11,
    fromZ 31 rowZ8 y23,
    fromY 31 rowY28 z3,
    fromZ 31 rowZ2 y29,
    fromZ 31 rowZ0 y31,
    fromY 31 rowY32 z127,
    fromZ 31 rowZ125 y34,
    fromY 31 rowY36 z123,
    fromZ 31 rowZ120 y39,
    fromY 31 rowY44 z115,
    fromZ 31 rowZ114 y45,
    fromZ 31 rowZ109 y50,
    fromY 31 rowY52 z107,
    fromZ 31 rowZ106 y53,
    fromZ 31 rowZ104 y55,
    fromY 31 rowY60 z99,
    fromZ 31 rowZ98 y61,
    fromZ 31 rowZ93 y66,
    fromY 31 rowY68 z91,
    fromZ 31 rowZ88 y71,
    fromZ 31 rowZ85 y74,
    fromY 31 rowY76 z83,
    fromZ 31 rowZ82 y77,
    fromZ 31 rowZ77 y82,
    fromY 31 rowY84 z75,
    fromZ 31 rowZ72 y87,
    fromY 31 rowY92 z67,
    fromZ 31 rowZ66 y93,
    fromZ 31 rowZ64 y95,
    fromY 31 rowY96 z63,
    fromZ 31 rowZ61 y98,
    fromY 31 rowY100 z59,
    fromZ 31 rowZ56 y103,
    fromY 31 rowY108 z51,
    fromZ 31 rowZ50 y109,
    fromZ 31 rowZ45 y114,
    fromY 31 rowY116 z43,
    fromZ 31 rowZ42 y117,
    fromZ 31 rowZ40 y119,
    fromY 31 rowY124 z35,
    fromZ 31 rowZ34 y125] : List (Strip pairRep 31))
private def pairs35 := ([
    fromY 35 rowY0 z35,
    fromZ 35 rowZ34 y1,
    fromY 35 rowY4 z31,
    fromZ 35 rowZ29 y6,
    fromZ 35 rowZ24 y11,
    fromY 35 rowY12 z23,
    fromZ 35 rowZ21 y14,
    fromZ 35 rowZ18 y17,
    fromY 35 rowY20 z15,
    fromZ 35 rowZ13 y22,
    fromZ 35 rowZ8 y27,
    fromY 35 rowY28 z7,
    fromY 35 rowY32 z3,
    fromZ 35 rowZ2 y33,
    fromZ 35 rowZ0 y35,
    fromY 35 rowY36 z127,
    fromZ 35 rowZ125 y38,
    fromZ 35 rowZ120 y43,
    fromY 35 rowY44 z119,
    fromZ 35 rowZ114 y49,
    fromY 35 rowY52 z111,
    fromZ 35 rowZ109 y54,
    fromZ 35 rowZ106 y57,
    fromZ 35 rowZ104 y59,
    fromY 35 rowY60 z103,
    fromZ 35 rowZ98 y65,
    fromY 35 rowY68 z95,
    fromZ 35 rowZ93 y70,
    fromZ 35 rowZ88 y75,
    fromY 35 rowY76 z87,
    fromZ 35 rowZ85 y78,
    fromZ 35 rowZ82 y81,
    fromY 35 rowY84 z79,
    fromZ 35 rowZ77 y86,
    fromZ 35 rowZ72 y91,
    fromY 35 rowY92 z71,
    fromY 35 rowY96 z67,
    fromZ 35 rowZ66 y97,
    fromZ 35 rowZ64 y99,
    fromY 35 rowY100 z63,
    fromZ 35 rowZ61 y102,
    fromZ 35 rowZ56 y107,
    fromY 35 rowY108 z55,
    fromZ 35 rowZ50 y113,
    fromY 35 rowY116 z47,
    fromZ 35 rowZ45 y118,
    fromZ 35 rowZ42 y121,
    fromZ 35 rowZ40 y123,
    fromY 35 rowY124 z39] : List (Strip pairRep 35))
private def pairs39 := ([
    fromY 39 rowY0 z39,
    fromY 39 rowY4 z35,
    fromZ 39 rowZ34 y5,
    fromZ 39 rowZ29 y10,
    fromY 39 rowY12 z27,
    fromZ 39 rowZ24 y15,
    fromZ 39 rowZ21 y18,
    fromY 39 rowY20 z19,
    fromZ 39 rowZ18 y21,
    fromZ 39 rowZ13 y26,
    fromY 39 rowY28 z11,
    fromZ 39 rowZ8 y31,
    fromY 39 rowY32 z7,
    fromY 39 rowY36 z3,
    fromZ 39 rowZ2 y37,
    fromZ 39 rowZ0 y39,
    fromZ 39 rowZ125 y42,
    fromY 39 rowY44 z123,
    fromZ 39 rowZ120 y47,
    fromY 39 rowY52 z115,
    fromZ 39 rowZ114 y53,
    fromZ 39 rowZ109 y58,
    fromY 39 rowY60 z107,
    fromZ 39 rowZ106 y61,
    fromZ 39 rowZ104 y63,
    fromY 39 rowY68 z99,
    fromZ 39 rowZ98 y69,
    fromZ 39 rowZ93 y74,
    fromY 39 rowY76 z91,
    fromZ 39 rowZ88 y79,
    fromZ 39 rowZ85 y82,
    fromY 39 rowY84 z83,
    fromZ 39 rowZ82 y85,
    fromZ 39 rowZ77 y90,
    fromY 39 rowY92 z75,
    fromZ 39 rowZ72 y95,
    fromY 39 rowY96 z71,
    fromY 39 rowY100 z67,
    fromZ 39 rowZ66 y101,
    fromZ 39 rowZ64 y103,
    fromZ 39 rowZ61 y106,
    fromY 39 rowY108 z59,
    fromZ 39 rowZ56 y111,
    fromY 39 rowY116 z51,
    fromZ 39 rowZ50 y117,
    fromZ 39 rowZ45 y122,
    fromY 39 rowY124 z43,
    fromZ 39 rowZ42 y125,
    fromZ 39 rowZ40 y127] : List (Strip pairRep 39))
private def pairs43 := ([
    fromY 43 rowY0 z43,
    fromZ 43 rowZ42 y1,
    fromZ 43 rowZ40 y3,
    fromY 43 rowY4 z39,
    fromZ 43 rowZ34 y9,
    fromY 43 rowY12 z31,
    fromZ 43 rowZ29 y14,
    fromZ 43 rowZ24 y19,
    fromY 43 rowY20 z23,
    fromZ 43 rowZ21 y22,
    fromZ 43 rowZ18 y25,
    fromY 43 rowY28 z15,
    fromZ 43 rowZ13 y30,
    fromY 43 rowY32 z11,
    fromZ 43 rowZ8 y35,
    fromY 43 rowY36 z7,
    fromZ 43 rowZ2 y41,
    fromZ 43 rowZ0 y43,
    fromY 43 rowY44 z127,
    fromZ 43 rowZ125 y46,
    fromZ 43 rowZ120 y51,
    fromY 43 rowY52 z119,
    fromZ 43 rowZ114 y57,
    fromY 43 rowY60 z111,
    fromZ 43 rowZ109 y62,
    fromZ 43 rowZ106 y65,
    fromZ 43 rowZ104 y67,
    fromY 43 rowY68 z103,
    fromZ 43 rowZ98 y73,
    fromY 43 rowY76 z95,
    fromZ 43 rowZ93 y78,
    fromZ 43 rowZ88 y83,
    fromY 43 rowY84 z87,
    fromZ 43 rowZ85 y86,
    fromZ 43 rowZ82 y89,
    fromY 43 rowY92 z79,
    fromZ 43 rowZ77 y94,
    fromY 43 rowY96 z75,
    fromZ 43 rowZ72 y99,
    fromY 43 rowY100 z71,
    fromZ 43 rowZ66 y105,
    fromZ 43 rowZ64 y107,
    fromY 43 rowY108 z63,
    fromZ 43 rowZ61 y110,
    fromZ 43 rowZ56 y115,
    fromY 43 rowY116 z55,
    fromZ 43 rowZ50 y121,
    fromY 43 rowY124 z47,
    fromZ 43 rowZ45 y126] : List (Strip pairRep 43))
private def pairs47 := ([
    fromY 47 rowY0 z47,
    fromZ 47 rowZ45 y2,
    fromY 47 rowY4 z43,
    fromZ 47 rowZ42 y5,
    fromZ 47 rowZ40 y7,
    fromY 47 rowY12 z35,
    fromZ 47 rowZ34 y13,
    fromZ 47 rowZ29 y18,
    fromY 47 rowY20 z27,
    fromZ 47 rowZ24 y23,
    fromZ 47 rowZ21 y26,
    fromY 47 rowY28 z19,
    fromZ 47 rowZ18 y29,
    fromY 47 rowY32 z15,
    fromZ 47 rowZ13 y34,
    fromY 47 rowY36 z11,
    fromZ 47 rowZ8 y39,
    fromY 47 rowY44 z3,
    fromZ 47 rowZ2 y45,
    fromZ 47 rowZ0 y47,
    fromZ 47 rowZ125 y50,
    fromY 47 rowY52 z123,
    fromZ 47 rowZ120 y55,
    fromY 47 rowY60 z115,
    fromZ 47 rowZ114 y61,
    fromZ 47 rowZ109 y66,
    fromY 47 rowY68 z107,
    fromZ 47 rowZ106 y69,
    fromZ 47 rowZ104 y71,
    fromY 47 rowY76 z99,
    fromZ 47 rowZ98 y77,
    fromZ 47 rowZ93 y82,
    fromY 47 rowY84 z91,
    fromZ 47 rowZ88 y87,
    fromZ 47 rowZ85 y90,
    fromY 47 rowY92 z83,
    fromZ 47 rowZ82 y93,
    fromY 47 rowY96 z79,
    fromZ 47 rowZ77 y98,
    fromY 47 rowY100 z75,
    fromZ 47 rowZ72 y103,
    fromY 47 rowY108 z67,
    fromZ 47 rowZ66 y109,
    fromZ 47 rowZ64 y111,
    fromZ 47 rowZ61 y114,
    fromY 47 rowY116 z59,
    fromZ 47 rowZ56 y119,
    fromY 47 rowY124 z51,
    fromZ 47 rowZ50 y125] : List (Strip pairRep 47))
private def pairs51 := ([
    fromY 51 rowY0 z51,
    fromZ 51 rowZ50 y1,
    fromY 51 rowY4 z47,
    fromZ 51 rowZ45 y6,
    fromZ 51 rowZ42 y9,
    fromZ 51 rowZ40 y11,
    fromY 51 rowY12 z39,
    fromZ 51 rowZ34 y17,
    fromY 51 rowY20 z31,
    fromZ 51 rowZ29 y22,
    fromZ 51 rowZ24 y27,
    fromY 51 rowY28 z23,
    fromZ 51 rowZ21 y30,
    fromY 51 rowY32 z19,
    fromZ 51 rowZ18 y33,
    fromY 51 rowY36 z15,
    fromZ 51 rowZ13 y38,
    fromZ 51 rowZ8 y43,
    fromY 51 rowY44 z7,
    fromZ 51 rowZ2 y49,
    fromZ 51 rowZ0 y51,
    fromY 51 rowY52 z127,
    fromZ 51 rowZ125 y54,
    fromZ 51 rowZ120 y59,
    fromY 51 rowY60 z119,
    fromZ 51 rowZ114 y65,
    fromY 51 rowY68 z111,
    fromZ 51 rowZ109 y70,
    fromZ 51 rowZ106 y73,
    fromZ 51 rowZ104 y75,
    fromY 51 rowY76 z103,
    fromZ 51 rowZ98 y81,
    fromY 51 rowY84 z95,
    fromZ 51 rowZ93 y86,
    fromZ 51 rowZ88 y91,
    fromY 51 rowY92 z87,
    fromZ 51 rowZ85 y94,
    fromY 51 rowY96 z83,
    fromZ 51 rowZ82 y97,
    fromY 51 rowY100 z79,
    fromZ 51 rowZ77 y102,
    fromZ 51 rowZ72 y107,
    fromY 51 rowY108 z71,
    fromZ 51 rowZ66 y113,
    fromZ 51 rowZ64 y115,
    fromY 51 rowY116 z63,
    fromZ 51 rowZ61 y118,
    fromZ 51 rowZ56 y123,
    fromY 51 rowY124 z55] : List (Strip pairRep 51))
private def pairs55 := ([
    fromY 55 rowY0 z55,
    fromY 55 rowY4 z51,
    fromZ 55 rowZ50 y5,
    fromZ 55 rowZ45 y10,
    fromY 55 rowY12 z43,
    fromZ 55 rowZ42 y13,
    fromZ 55 rowZ40 y15,
    fromY 55 rowY20 z35,
    fromZ 55 rowZ34 y21,
    fromZ 55 rowZ29 y26,
    fromY 55 rowY28 z27,
    fromZ 55 rowZ24 y31,
    fromY 55 rowY32 z23,
    fromZ 55 rowZ21 y34,
    fromY 55 rowY36 z19,
    fromZ 55 rowZ18 y37,
    fromZ 55 rowZ13 y42,
    fromY 55 rowY44 z11,
    fromZ 55 rowZ8 y47,
    fromY 55 rowY52 z3,
    fromZ 55 rowZ2 y53,
    fromZ 55 rowZ0 y55,
    fromZ 55 rowZ125 y58,
    fromY 55 rowY60 z123,
    fromZ 55 rowZ120 y63,
    fromY 55 rowY68 z115,
    fromZ 55 rowZ114 y69,
    fromZ 55 rowZ109 y74,
    fromY 55 rowY76 z107,
    fromZ 55 rowZ106 y77,
    fromZ 55 rowZ104 y79,
    fromY 55 rowY84 z99,
    fromZ 55 rowZ98 y85,
    fromZ 55 rowZ93 y90,
    fromY 55 rowY92 z91,
    fromZ 55 rowZ88 y95,
    fromY 55 rowY96 z87,
    fromZ 55 rowZ85 y98,
    fromY 55 rowY100 z83,
    fromZ 55 rowZ82 y101,
    fromZ 55 rowZ77 y106,
    fromY 55 rowY108 z75,
    fromZ 55 rowZ72 y111,
    fromY 55 rowY116 z67,
    fromZ 55 rowZ66 y117,
    fromZ 55 rowZ64 y119,
    fromZ 55 rowZ61 y122,
    fromY 55 rowY124 z59,
    fromZ 55 rowZ56 y127] : List (Strip pairRep 55))
private def pairs59 := ([
    fromY 59 rowY0 z59,
    fromZ 59 rowZ56 y3,
    fromY 59 rowY4 z55,
    fromZ 59 rowZ50 y9,
    fromY 59 rowY12 z47,
    fromZ 59 rowZ45 y14,
    fromZ 59 rowZ42 y17,
    fromZ 59 rowZ40 y19,
    fromY 59 rowY20 z39,
    fromZ 59 rowZ34 y25,
    fromY 59 rowY28 z31,
    fromZ 59 rowZ29 y30,
    fromY 59 rowY32 z27,
    fromZ 59 rowZ24 y35,
    fromY 59 rowY36 z23,
    fromZ 59 rowZ21 y38,
    fromZ 59 rowZ18 y41,
    fromY 59 rowY44 z15,
    fromZ 59 rowZ13 y46,
    fromZ 59 rowZ8 y51,
    fromY 59 rowY52 z7,
    fromZ 59 rowZ2 y57,
    fromZ 59 rowZ0 y59,
    fromY 59 rowY60 z127,
    fromZ 59 rowZ125 y62,
    fromZ 59 rowZ120 y67,
    fromY 59 rowY68 z119,
    fromZ 59 rowZ114 y73,
    fromY 59 rowY76 z111,
    fromZ 59 rowZ109 y78,
    fromZ 59 rowZ106 y81,
    fromZ 59 rowZ104 y83,
    fromY 59 rowY84 z103,
    fromZ 59 rowZ98 y89,
    fromY 59 rowY92 z95,
    fromZ 59 rowZ93 y94,
    fromY 59 rowY96 z91,
    fromZ 59 rowZ88 y99,
    fromY 59 rowY100 z87,
    fromZ 59 rowZ85 y102,
    fromZ 59 rowZ82 y105,
    fromY 59 rowY108 z79,
    fromZ 59 rowZ77 y110,
    fromZ 59 rowZ72 y115,
    fromY 59 rowY116 z71,
    fromZ 59 rowZ66 y121,
    fromZ 59 rowZ64 y123,
    fromY 59 rowY124 z63,
    fromZ 59 rowZ61 y126] : List (Strip pairRep 59))
private def pairs63 := ([
    fromY 63 rowY0 z63,
    fromZ 63 rowZ61 y2,
    fromY 63 rowY4 z59,
    fromZ 63 rowZ56 y7,
    fromY 63 rowY12 z51,
    fromZ 63 rowZ50 y13,
    fromZ 63 rowZ45 y18,
    fromY 63 rowY20 z43,
    fromZ 63 rowZ42 y21,
    fromZ 63 rowZ40 y23,
    fromY 63 rowY28 z35,
    fromZ 63 rowZ34 y29,
    fromY 63 rowY32 z31,
    fromZ 63 rowZ29 y34,
    fromY 63 rowY36 z27,
    fromZ 63 rowZ24 y39,
    fromZ 63 rowZ21 y42,
    fromY 63 rowY44 z19,
    fromZ 63 rowZ18 y45,
    fromZ 63 rowZ13 y50,
    fromY 63 rowY52 z11,
    fromZ 63 rowZ8 y55,
    fromY 63 rowY60 z3,
    fromZ 63 rowZ2 y61,
    fromZ 63 rowZ0 y63,
    fromZ 63 rowZ125 y66,
    fromY 63 rowY68 z123,
    fromZ 63 rowZ120 y71,
    fromY 63 rowY76 z115,
    fromZ 63 rowZ114 y77,
    fromZ 63 rowZ109 y82,
    fromY 63 rowY84 z107,
    fromZ 63 rowZ106 y85,
    fromZ 63 rowZ104 y87,
    fromY 63 rowY92 z99,
    fromZ 63 rowZ98 y93,
    fromY 63 rowY96 z95,
    fromZ 63 rowZ93 y98,
    fromY 63 rowY100 z91,
    fromZ 63 rowZ88 y103,
    fromZ 63 rowZ85 y106,
    fromY 63 rowY108 z83,
    fromZ 63 rowZ82 y109,
    fromZ 63 rowZ77 y114,
    fromY 63 rowY116 z75,
    fromZ 63 rowZ72 y119,
    fromY 63 rowY124 z67,
    fromZ 63 rowZ66 y125,
    fromZ 63 rowZ64 y127] : List (Strip pairRep 63))
private def pairs67 := ([
    fromY 67 rowY0 z67,
    fromZ 67 rowZ66 y1,
    fromZ 67 rowZ64 y3,
    fromY 67 rowY4 z63,
    fromZ 67 rowZ61 y6,
    fromZ 67 rowZ56 y11,
    fromY 67 rowY12 z55,
    fromZ 67 rowZ50 y17,
    fromY 67 rowY20 z47,
    fromZ 67 rowZ45 y22,
    fromZ 67 rowZ42 y25,
    fromZ 67 rowZ40 y27,
    fromY 67 rowY28 z39,
    fromY 67 rowY32 z35,
    fromZ 67 rowZ34 y33,
    fromY 67 rowY36 z31,
    fromZ 67 rowZ29 y38,
    fromZ 67 rowZ24 y43,
    fromY 67 rowY44 z23,
    fromZ 67 rowZ21 y46,
    fromZ 67 rowZ18 y49,
    fromY 67 rowY52 z15,
    fromZ 67 rowZ13 y54,
    fromZ 67 rowZ8 y59,
    fromY 67 rowY60 z7,
    fromZ 67 rowZ2 y65,
    fromZ 67 rowZ0 y67,
    fromY 67 rowY68 z127,
    fromZ 67 rowZ125 y70,
    fromZ 67 rowZ120 y75,
    fromY 67 rowY76 z119,
    fromZ 67 rowZ114 y81,
    fromY 67 rowY84 z111,
    fromZ 67 rowZ109 y86,
    fromZ 67 rowZ106 y89,
    fromZ 67 rowZ104 y91,
    fromY 67 rowY92 z103,
    fromY 67 rowY96 z99,
    fromZ 67 rowZ98 y97,
    fromY 67 rowY100 z95,
    fromZ 67 rowZ93 y102,
    fromZ 67 rowZ88 y107,
    fromY 67 rowY108 z87,
    fromZ 67 rowZ85 y110,
    fromZ 67 rowZ82 y113,
    fromY 67 rowY116 z79,
    fromZ 67 rowZ77 y118,
    fromZ 67 rowZ72 y123,
    fromY 67 rowY124 z71] : List (Strip pairRep 67))
private def pairs71 := ([
    fromY 71 rowY0 z71,
    fromY 71 rowY4 z67,
    fromZ 71 rowZ66 y5,
    fromZ 71 rowZ64 y7,
    fromZ 71 rowZ61 y10,
    fromY 71 rowY12 z59,
    fromZ 71 rowZ56 y15,
    fromY 71 rowY20 z51,
    fromZ 71 rowZ50 y21,
    fromZ 71 rowZ45 y26,
    fromY 71 rowY28 z43,
    fromZ 71 rowZ42 y29,
    fromZ 71 rowZ40 y31,
    fromY 71 rowY32 z39,
    fromY 71 rowY36 z35,
    fromZ 71 rowZ34 y37,
    fromZ 71 rowZ29 y42,
    fromY 71 rowY44 z27,
    fromZ 71 rowZ24 y47,
    fromZ 71 rowZ21 y50,
    fromY 71 rowY52 z19,
    fromZ 71 rowZ18 y53,
    fromZ 71 rowZ13 y58,
    fromY 71 rowY60 z11,
    fromZ 71 rowZ8 y63,
    fromY 71 rowY68 z3,
    fromZ 71 rowZ2 y69,
    fromZ 71 rowZ0 y71,
    fromZ 71 rowZ125 y74,
    fromY 71 rowY76 z123,
    fromZ 71 rowZ120 y79,
    fromY 71 rowY84 z115,
    fromZ 71 rowZ114 y85,
    fromZ 71 rowZ109 y90,
    fromY 71 rowY92 z107,
    fromZ 71 rowZ106 y93,
    fromZ 71 rowZ104 y95,
    fromY 71 rowY96 z103,
    fromY 71 rowY100 z99,
    fromZ 71 rowZ98 y101,
    fromZ 71 rowZ93 y106,
    fromY 71 rowY108 z91,
    fromZ 71 rowZ88 y111,
    fromZ 71 rowZ85 y114,
    fromY 71 rowY116 z83,
    fromZ 71 rowZ82 y117,
    fromZ 71 rowZ77 y122,
    fromY 71 rowY124 z75,
    fromZ 71 rowZ72 y127] : List (Strip pairRep 71))
private def pairs75 := ([
    fromY 75 rowY0 z75,
    fromZ 75 rowZ72 y3,
    fromY 75 rowY4 z71,
    fromZ 75 rowZ66 y9,
    fromZ 75 rowZ64 y11,
    fromY 75 rowY12 z63,
    fromZ 75 rowZ61 y14,
    fromZ 75 rowZ56 y19,
    fromY 75 rowY20 z55,
    fromZ 75 rowZ50 y25,
    fromY 75 rowY28 z47,
    fromZ 75 rowZ45 y30,
    fromY 75 rowY32 z43,
    fromZ 75 rowZ42 y33,
    fromZ 75 rowZ40 y35,
    fromY 75 rowY36 z39,
    fromZ 75 rowZ34 y41,
    fromY 75 rowY44 z31,
    fromZ 75 rowZ29 y46,
    fromZ 75 rowZ24 y51,
    fromY 75 rowY52 z23,
    fromZ 75 rowZ21 y54,
    fromZ 75 rowZ18 y57,
    fromY 75 rowY60 z15,
    fromZ 75 rowZ13 y62,
    fromZ 75 rowZ8 y67,
    fromY 75 rowY68 z7,
    fromZ 75 rowZ2 y73,
    fromZ 75 rowZ0 y75,
    fromY 75 rowY76 z127,
    fromZ 75 rowZ125 y78,
    fromZ 75 rowZ120 y83,
    fromY 75 rowY84 z119,
    fromZ 75 rowZ114 y89,
    fromY 75 rowY92 z111,
    fromZ 75 rowZ109 y94,
    fromY 75 rowY96 z107,
    fromZ 75 rowZ106 y97,
    fromZ 75 rowZ104 y99,
    fromY 75 rowY100 z103,
    fromZ 75 rowZ98 y105,
    fromY 75 rowY108 z95,
    fromZ 75 rowZ93 y110,
    fromZ 75 rowZ88 y115,
    fromY 75 rowY116 z87,
    fromZ 75 rowZ85 y118,
    fromZ 75 rowZ82 y121,
    fromY 75 rowY124 z79,
    fromZ 75 rowZ77 y126] : List (Strip pairRep 75))
private def pairs79 := ([
    fromY 79 rowY0 z79,
    fromZ 79 rowZ77 y2,
    fromY 79 rowY4 z75,
    fromZ 79 rowZ72 y7,
    fromY 79 rowY12 z67,
    fromZ 79 rowZ66 y13,
    fromZ 79 rowZ64 y15,
    fromZ 79 rowZ61 y18,
    fromY 79 rowY20 z59,
    fromZ 79 rowZ56 y23,
    fromY 79 rowY28 z51,
    fromZ 79 rowZ50 y29,
    fromY 79 rowY32 z47,
    fromZ 79 rowZ45 y34,
    fromY 79 rowY36 z43,
    fromZ 79 rowZ42 y37,
    fromZ 79 rowZ40 y39,
    fromY 79 rowY44 z35,
    fromZ 79 rowZ34 y45,
    fromZ 79 rowZ29 y50,
    fromY 79 rowY52 z27,
    fromZ 79 rowZ24 y55,
    fromZ 79 rowZ21 y58,
    fromY 79 rowY60 z19,
    fromZ 79 rowZ18 y61,
    fromZ 79 rowZ13 y66,
    fromY 79 rowY68 z11,
    fromZ 79 rowZ8 y71,
    fromY 79 rowY76 z3,
    fromZ 79 rowZ2 y77,
    fromZ 79 rowZ0 y79,
    fromZ 79 rowZ125 y82,
    fromY 79 rowY84 z123,
    fromZ 79 rowZ120 y87,
    fromY 79 rowY92 z115,
    fromZ 79 rowZ114 y93,
    fromY 79 rowY96 z111,
    fromZ 79 rowZ109 y98,
    fromY 79 rowY100 z107,
    fromZ 79 rowZ106 y101,
    fromZ 79 rowZ104 y103,
    fromY 79 rowY108 z99,
    fromZ 79 rowZ98 y109,
    fromZ 79 rowZ93 y114,
    fromY 79 rowY116 z91,
    fromZ 79 rowZ88 y119,
    fromZ 79 rowZ85 y122,
    fromY 79 rowY124 z83,
    fromZ 79 rowZ82 y125] : List (Strip pairRep 79))
private def pairs83 := ([
    fromY 83 rowY0 z83,
    fromZ 83 rowZ82 y1,
    fromY 83 rowY4 z79,
    fromZ 83 rowZ77 y6,
    fromZ 83 rowZ72 y11,
    fromY 83 rowY12 z71,
    fromZ 83 rowZ66 y17,
    fromZ 83 rowZ64 y19,
    fromY 83 rowY20 z63,
    fromZ 83 rowZ61 y22,
    fromZ 83 rowZ56 y27,
    fromY 83 rowY28 z55,
    fromY 83 rowY32 z51,
    fromZ 83 rowZ50 y33,
    fromY 83 rowY36 z47,
    fromZ 83 rowZ45 y38,
    fromZ 83 rowZ42 y41,
    fromZ 83 rowZ40 y43,
    fromY 83 rowY44 z39,
    fromZ 83 rowZ34 y49,
    fromY 83 rowY52 z31,
    fromZ 83 rowZ29 y54,
    fromZ 83 rowZ24 y59,
    fromY 83 rowY60 z23,
    fromZ 83 rowZ21 y62,
    fromZ 83 rowZ18 y65,
    fromY 83 rowY68 z15,
    fromZ 83 rowZ13 y70,
    fromZ 83 rowZ8 y75,
    fromY 83 rowY76 z7,
    fromZ 83 rowZ2 y81,
    fromZ 83 rowZ0 y83,
    fromY 83 rowY84 z127,
    fromZ 83 rowZ125 y86,
    fromZ 83 rowZ120 y91,
    fromY 83 rowY92 z119,
    fromY 83 rowY96 z115,
    fromZ 83 rowZ114 y97,
    fromY 83 rowY100 z111,
    fromZ 83 rowZ109 y102,
    fromZ 83 rowZ106 y105,
    fromZ 83 rowZ104 y107,
    fromY 83 rowY108 z103,
    fromZ 83 rowZ98 y113,
    fromY 83 rowY116 z95,
    fromZ 83 rowZ93 y118,
    fromZ 83 rowZ88 y123,
    fromY 83 rowY124 z87,
    fromZ 83 rowZ85 y126] : List (Strip pairRep 83))
private def pairs87 := ([
    fromY 87 rowY0 z87,
    fromZ 87 rowZ85 y2,
    fromY 87 rowY4 z83,
    fromZ 87 rowZ82 y5,
    fromZ 87 rowZ77 y10,
    fromY 87 rowY12 z75,
    fromZ 87 rowZ72 y15,
    fromY 87 rowY20 z67,
    fromZ 87 rowZ66 y21,
    fromZ 87 rowZ64 y23,
    fromZ 87 rowZ61 y26,
    fromY 87 rowY28 z59,
    fromZ 87 rowZ56 y31,
    fromY 87 rowY32 z55,
    fromY 87 rowY36 z51,
    fromZ 87 rowZ50 y37,
    fromZ 87 rowZ45 y42,
    fromY 87 rowY44 z43,
    fromZ 87 rowZ42 y45,
    fromZ 87 rowZ40 y47,
    fromY 87 rowY52 z35,
    fromZ 87 rowZ34 y53,
    fromZ 87 rowZ29 y58,
    fromY 87 rowY60 z27,
    fromZ 87 rowZ24 y63,
    fromZ 87 rowZ21 y66,
    fromY 87 rowY68 z19,
    fromZ 87 rowZ18 y69,
    fromZ 87 rowZ13 y74,
    fromY 87 rowY76 z11,
    fromZ 87 rowZ8 y79,
    fromY 87 rowY84 z3,
    fromZ 87 rowZ2 y85,
    fromZ 87 rowZ0 y87,
    fromZ 87 rowZ125 y90,
    fromY 87 rowY92 z123,
    fromZ 87 rowZ120 y95,
    fromY 87 rowY96 z119,
    fromY 87 rowY100 z115,
    fromZ 87 rowZ114 y101,
    fromZ 87 rowZ109 y106,
    fromY 87 rowY108 z107,
    fromZ 87 rowZ106 y109,
    fromZ 87 rowZ104 y111,
    fromY 87 rowY116 z99,
    fromZ 87 rowZ98 y117,
    fromZ 87 rowZ93 y122,
    fromY 87 rowY124 z91,
    fromZ 87 rowZ88 y127] : List (Strip pairRep 87))
private def pairs91 := ([
    fromY 91 rowY0 z91,
    fromZ 91 rowZ88 y3,
    fromY 91 rowY4 z87,
    fromZ 91 rowZ85 y6,
    fromZ 91 rowZ82 y9,
    fromY 91 rowY12 z79,
    fromZ 91 rowZ77 y14,
    fromZ 91 rowZ72 y19,
    fromY 91 rowY20 z71,
    fromZ 91 rowZ66 y25,
    fromZ 91 rowZ64 y27,
    fromY 91 rowY28 z63,
    fromZ 91 rowZ61 y30,
    fromY 91 rowY32 z59,
    fromZ 91 rowZ56 y35,
    fromY 91 rowY36 z55,
    fromZ 91 rowZ50 y41,
    fromY 91 rowY44 z47,
    fromZ 91 rowZ45 y46,
    fromZ 91 rowZ42 y49,
    fromZ 91 rowZ40 y51,
    fromY 91 rowY52 z39,
    fromZ 91 rowZ34 y57,
    fromY 91 rowY60 z31,
    fromZ 91 rowZ29 y62,
    fromZ 91 rowZ24 y67,
    fromY 91 rowY68 z23,
    fromZ 91 rowZ21 y70,
    fromZ 91 rowZ18 y73,
    fromY 91 rowY76 z15,
    fromZ 91 rowZ13 y78,
    fromZ 91 rowZ8 y83,
    fromY 91 rowY84 z7,
    fromZ 91 rowZ2 y89,
    fromZ 91 rowZ0 y91,
    fromY 91 rowY92 z127,
    fromZ 91 rowZ125 y94,
    fromY 91 rowY96 z123,
    fromZ 91 rowZ120 y99,
    fromY 91 rowY100 z119,
    fromZ 91 rowZ114 y105,
    fromY 91 rowY108 z111,
    fromZ 91 rowZ109 y110,
    fromZ 91 rowZ106 y113,
    fromZ 91 rowZ104 y115,
    fromY 91 rowY116 z103,
    fromZ 91 rowZ98 y121,
    fromY 91 rowY124 z95,
    fromZ 91 rowZ93 y126] : List (Strip pairRep 91))
private def pairs95 := ([
    fromY 95 rowY0 z95,
    fromZ 95 rowZ93 y2,
    fromY 95 rowY4 z91,
    fromZ 95 rowZ88 y7,
    fromZ 95 rowZ85 y10,
    fromY 95 rowY12 z83,
    fromZ 95 rowZ82 y13,
    fromZ 95 rowZ77 y18,
    fromY 95 rowY20 z75,
    fromZ 95 rowZ72 y23,
    fromY 95 rowY28 z67,
    fromZ 95 rowZ66 y29,
    fromZ 95 rowZ64 y31,
    fromY 95 rowY32 z63,
    fromZ 95 rowZ61 y34,
    fromY 95 rowY36 z59,
    fromZ 95 rowZ56 y39,
    fromY 95 rowY44 z51,
    fromZ 95 rowZ50 y45,
    fromZ 95 rowZ45 y50,
    fromY 95 rowY52 z43,
    fromZ 95 rowZ42 y53,
    fromZ 95 rowZ40 y55,
    fromY 95 rowY60 z35,
    fromZ 95 rowZ34 y61,
    fromZ 95 rowZ29 y66,
    fromY 95 rowY68 z27,
    fromZ 95 rowZ24 y71,
    fromZ 95 rowZ21 y74,
    fromY 95 rowY76 z19,
    fromZ 95 rowZ18 y77,
    fromZ 95 rowZ13 y82,
    fromY 95 rowY84 z11,
    fromZ 95 rowZ8 y87,
    fromY 95 rowY92 z3,
    fromZ 95 rowZ2 y93,
    fromZ 95 rowZ0 y95,
    fromY 95 rowY96 z127,
    fromZ 95 rowZ125 y98,
    fromY 95 rowY100 z123,
    fromZ 95 rowZ120 y103,
    fromY 95 rowY108 z115,
    fromZ 95 rowZ114 y109,
    fromZ 95 rowZ109 y114,
    fromY 95 rowY116 z107,
    fromZ 95 rowZ106 y117,
    fromZ 95 rowZ104 y119,
    fromY 95 rowY124 z99,
    fromZ 95 rowZ98 y125] : List (Strip pairRep 95))
private def pairs99 := ([
    fromY 99 rowY0 z99,
    fromZ 99 rowZ98 y1,
    fromY 99 rowY4 z95,
    fromZ 99 rowZ93 y6,
    fromZ 99 rowZ88 y11,
    fromY 99 rowY12 z87,
    fromZ 99 rowZ85 y14,
    fromZ 99 rowZ82 y17,
    fromY 99 rowY20 z79,
    fromZ 99 rowZ77 y22,
    fromZ 99 rowZ72 y27,
    fromY 99 rowY28 z71,
    fromY 99 rowY32 z67,
    fromZ 99 rowZ66 y33,
    fromZ 99 rowZ64 y35,
    fromY 99 rowY36 z63,
    fromZ 99 rowZ61 y38,
    fromZ 99 rowZ56 y43,
    fromY 99 rowY44 z55,
    fromZ 99 rowZ50 y49,
    fromY 99 rowY52 z47,
    fromZ 99 rowZ45 y54,
    fromZ 99 rowZ42 y57,
    fromZ 99 rowZ40 y59,
    fromY 99 rowY60 z39,
    fromZ 99 rowZ34 y65,
    fromY 99 rowY68 z31,
    fromZ 99 rowZ29 y70,
    fromZ 99 rowZ24 y75,
    fromY 99 rowY76 z23,
    fromZ 99 rowZ21 y78,
    fromZ 99 rowZ18 y81,
    fromY 99 rowY84 z15,
    fromZ 99 rowZ13 y86,
    fromZ 99 rowZ8 y91,
    fromY 99 rowY92 z7,
    fromY 99 rowY96 z3,
    fromZ 99 rowZ2 y97,
    fromZ 99 rowZ0 y99,
    fromY 99 rowY100 z127,
    fromZ 99 rowZ125 y102,
    fromZ 99 rowZ120 y107,
    fromY 99 rowY108 z119,
    fromZ 99 rowZ114 y113,
    fromY 99 rowY116 z111,
    fromZ 99 rowZ109 y118,
    fromZ 99 rowZ106 y121,
    fromZ 99 rowZ104 y123,
    fromY 99 rowY124 z103] : List (Strip pairRep 99))
private def pairs103 := ([
    fromY 103 rowY0 z103,
    fromY 103 rowY4 z99,
    fromZ 103 rowZ98 y5,
    fromZ 103 rowZ93 y10,
    fromY 103 rowY12 z91,
    fromZ 103 rowZ88 y15,
    fromZ 103 rowZ85 y18,
    fromY 103 rowY20 z83,
    fromZ 103 rowZ82 y21,
    fromZ 103 rowZ77 y26,
    fromY 103 rowY28 z75,
    fromZ 103 rowZ72 y31,
    fromY 103 rowY32 z71,
    fromY 103 rowY36 z67,
    fromZ 103 rowZ66 y37,
    fromZ 103 rowZ64 y39,
    fromZ 103 rowZ61 y42,
    fromY 103 rowY44 z59,
    fromZ 103 rowZ56 y47,
    fromY 103 rowY52 z51,
    fromZ 103 rowZ50 y53,
    fromZ 103 rowZ45 y58,
    fromY 103 rowY60 z43,
    fromZ 103 rowZ42 y61,
    fromZ 103 rowZ40 y63,
    fromY 103 rowY68 z35,
    fromZ 103 rowZ34 y69,
    fromZ 103 rowZ29 y74,
    fromY 103 rowY76 z27,
    fromZ 103 rowZ24 y79,
    fromZ 103 rowZ21 y82,
    fromY 103 rowY84 z19,
    fromZ 103 rowZ18 y85,
    fromZ 103 rowZ13 y90,
    fromY 103 rowY92 z11,
    fromZ 103 rowZ8 y95,
    fromY 103 rowY96 z7,
    fromY 103 rowY100 z3,
    fromZ 103 rowZ2 y101,
    fromZ 103 rowZ0 y103,
    fromZ 103 rowZ125 y106,
    fromY 103 rowY108 z123,
    fromZ 103 rowZ120 y111,
    fromY 103 rowY116 z115,
    fromZ 103 rowZ114 y117,
    fromZ 103 rowZ109 y122,
    fromY 103 rowY124 z107,
    fromZ 103 rowZ106 y125,
    fromZ 103 rowZ104 y127] : List (Strip pairRep 103))
private def pairs107 := ([
    fromY 107 rowY0 z107,
    fromZ 107 rowZ106 y1,
    fromZ 107 rowZ104 y3,
    fromY 107 rowY4 z103,
    fromZ 107 rowZ98 y9,
    fromY 107 rowY12 z95,
    fromZ 107 rowZ93 y14,
    fromZ 107 rowZ88 y19,
    fromY 107 rowY20 z87,
    fromZ 107 rowZ85 y22,
    fromZ 107 rowZ82 y25,
    fromY 107 rowY28 z79,
    fromZ 107 rowZ77 y30,
    fromY 107 rowY32 z75,
    fromZ 107 rowZ72 y35,
    fromY 107 rowY36 z71,
    fromZ 107 rowZ66 y41,
    fromZ 107 rowZ64 y43,
    fromY 107 rowY44 z63,
    fromZ 107 rowZ61 y46,
    fromZ 107 rowZ56 y51,
    fromY 107 rowY52 z55,
    fromZ 107 rowZ50 y57,
    fromY 107 rowY60 z47,
    fromZ 107 rowZ45 y62,
    fromZ 107 rowZ42 y65,
    fromZ 107 rowZ40 y67,
    fromY 107 rowY68 z39,
    fromZ 107 rowZ34 y73,
    fromY 107 rowY76 z31,
    fromZ 107 rowZ29 y78,
    fromZ 107 rowZ24 y83,
    fromY 107 rowY84 z23,
    fromZ 107 rowZ21 y86,
    fromZ 107 rowZ18 y89,
    fromY 107 rowY92 z15,
    fromZ 107 rowZ13 y94,
    fromY 107 rowY96 z11,
    fromZ 107 rowZ8 y99,
    fromY 107 rowY100 z7,
    fromZ 107 rowZ2 y105,
    fromZ 107 rowZ0 y107,
    fromY 107 rowY108 z127,
    fromZ 107 rowZ125 y110,
    fromZ 107 rowZ120 y115,
    fromY 107 rowY116 z119,
    fromZ 107 rowZ114 y121,
    fromY 107 rowY124 z111,
    fromZ 107 rowZ109 y126] : List (Strip pairRep 107))
private def pairs111 := ([
    fromY 111 rowY0 z111,
    fromZ 111 rowZ109 y2,
    fromY 111 rowY4 z107,
    fromZ 111 rowZ106 y5,
    fromZ 111 rowZ104 y7,
    fromY 111 rowY12 z99,
    fromZ 111 rowZ98 y13,
    fromZ 111 rowZ93 y18,
    fromY 111 rowY20 z91,
    fromZ 111 rowZ88 y23,
    fromZ 111 rowZ85 y26,
    fromY 111 rowY28 z83,
    fromZ 111 rowZ82 y29,
    fromY 111 rowY32 z79,
    fromZ 111 rowZ77 y34,
    fromY 111 rowY36 z75,
    fromZ 111 rowZ72 y39,
    fromY 111 rowY44 z67,
    fromZ 111 rowZ66 y45,
    fromZ 111 rowZ64 y47,
    fromZ 111 rowZ61 y50,
    fromY 111 rowY52 z59,
    fromZ 111 rowZ56 y55,
    fromY 111 rowY60 z51,
    fromZ 111 rowZ50 y61,
    fromZ 111 rowZ45 y66,
    fromY 111 rowY68 z43,
    fromZ 111 rowZ42 y69,
    fromZ 111 rowZ40 y71,
    fromY 111 rowY76 z35,
    fromZ 111 rowZ34 y77,
    fromZ 111 rowZ29 y82,
    fromY 111 rowY84 z27,
    fromZ 111 rowZ24 y87,
    fromZ 111 rowZ21 y90,
    fromY 111 rowY92 z19,
    fromZ 111 rowZ18 y93,
    fromY 111 rowY96 z15,
    fromZ 111 rowZ13 y98,
    fromY 111 rowY100 z11,
    fromZ 111 rowZ8 y103,
    fromY 111 rowY108 z3,
    fromZ 111 rowZ2 y109,
    fromZ 111 rowZ0 y111,
    fromZ 111 rowZ125 y114,
    fromY 111 rowY116 z123,
    fromZ 111 rowZ120 y119,
    fromY 111 rowY124 z115,
    fromZ 111 rowZ114 y125] : List (Strip pairRep 111))
private def pairs115 := ([
    fromY 115 rowY0 z115,
    fromZ 115 rowZ114 y1,
    fromY 115 rowY4 z111,
    fromZ 115 rowZ109 y6,
    fromZ 115 rowZ106 y9,
    fromZ 115 rowZ104 y11,
    fromY 115 rowY12 z103,
    fromZ 115 rowZ98 y17,
    fromY 115 rowY20 z95,
    fromZ 115 rowZ93 y22,
    fromZ 115 rowZ88 y27,
    fromY 115 rowY28 z87,
    fromZ 115 rowZ85 y30,
    fromY 115 rowY32 z83,
    fromZ 115 rowZ82 y33,
    fromY 115 rowY36 z79,
    fromZ 115 rowZ77 y38,
    fromZ 115 rowZ72 y43,
    fromY 115 rowY44 z71,
    fromZ 115 rowZ66 y49,
    fromZ 115 rowZ64 y51,
    fromY 115 rowY52 z63,
    fromZ 115 rowZ61 y54,
    fromZ 115 rowZ56 y59,
    fromY 115 rowY60 z55,
    fromZ 115 rowZ50 y65,
    fromY 115 rowY68 z47,
    fromZ 115 rowZ45 y70,
    fromZ 115 rowZ42 y73,
    fromZ 115 rowZ40 y75,
    fromY 115 rowY76 z39,
    fromZ 115 rowZ34 y81,
    fromY 115 rowY84 z31,
    fromZ 115 rowZ29 y86,
    fromZ 115 rowZ24 y91,
    fromY 115 rowY92 z23,
    fromZ 115 rowZ21 y94,
    fromY 115 rowY96 z19,
    fromZ 115 rowZ18 y97,
    fromY 115 rowY100 z15,
    fromZ 115 rowZ13 y102,
    fromZ 115 rowZ8 y107,
    fromY 115 rowY108 z7,
    fromZ 115 rowZ2 y113,
    fromZ 115 rowZ0 y115,
    fromY 115 rowY116 z127,
    fromZ 115 rowZ125 y118,
    fromZ 115 rowZ120 y123,
    fromY 115 rowY124 z119] : List (Strip pairRep 115))
private def pairs119 := ([
    fromY 119 rowY0 z119,
    fromY 119 rowY4 z115,
    fromZ 119 rowZ114 y5,
    fromZ 119 rowZ109 y10,
    fromY 119 rowY12 z107,
    fromZ 119 rowZ106 y13,
    fromZ 119 rowZ104 y15,
    fromY 119 rowY20 z99,
    fromZ 119 rowZ98 y21,
    fromZ 119 rowZ93 y26,
    fromY 119 rowY28 z91,
    fromZ 119 rowZ88 y31,
    fromY 119 rowY32 z87,
    fromZ 119 rowZ85 y34,
    fromY 119 rowY36 z83,
    fromZ 119 rowZ82 y37,
    fromZ 119 rowZ77 y42,
    fromY 119 rowY44 z75,
    fromZ 119 rowZ72 y47,
    fromY 119 rowY52 z67,
    fromZ 119 rowZ66 y53,
    fromZ 119 rowZ64 y55,
    fromZ 119 rowZ61 y58,
    fromY 119 rowY60 z59,
    fromZ 119 rowZ56 y63,
    fromY 119 rowY68 z51,
    fromZ 119 rowZ50 y69,
    fromZ 119 rowZ45 y74,
    fromY 119 rowY76 z43,
    fromZ 119 rowZ42 y77,
    fromZ 119 rowZ40 y79,
    fromY 119 rowY84 z35,
    fromZ 119 rowZ34 y85,
    fromZ 119 rowZ29 y90,
    fromY 119 rowY92 z27,
    fromZ 119 rowZ24 y95,
    fromY 119 rowY96 z23,
    fromZ 119 rowZ21 y98,
    fromY 119 rowY100 z19,
    fromZ 119 rowZ18 y101,
    fromZ 119 rowZ13 y106,
    fromY 119 rowY108 z11,
    fromZ 119 rowZ8 y111,
    fromY 119 rowY116 z3,
    fromZ 119 rowZ2 y117,
    fromZ 119 rowZ0 y119,
    fromZ 119 rowZ125 y122,
    fromY 119 rowY124 z123,
    fromZ 119 rowZ120 y127] : List (Strip pairRep 119))
private def pairs123 := ([
    fromY 123 rowY0 z123,
    fromZ 123 rowZ120 y3,
    fromY 123 rowY4 z119,
    fromZ 123 rowZ114 y9,
    fromY 123 rowY12 z111,
    fromZ 123 rowZ109 y14,
    fromZ 123 rowZ106 y17,
    fromZ 123 rowZ104 y19,
    fromY 123 rowY20 z103,
    fromZ 123 rowZ98 y25,
    fromY 123 rowY28 z95,
    fromZ 123 rowZ93 y30,
    fromY 123 rowY32 z91,
    fromZ 123 rowZ88 y35,
    fromY 123 rowY36 z87,
    fromZ 123 rowZ85 y38,
    fromZ 123 rowZ82 y41,
    fromY 123 rowY44 z79,
    fromZ 123 rowZ77 y46,
    fromZ 123 rowZ72 y51,
    fromY 123 rowY52 z71,
    fromZ 123 rowZ66 y57,
    fromZ 123 rowZ64 y59,
    fromY 123 rowY60 z63,
    fromZ 123 rowZ61 y62,
    fromZ 123 rowZ56 y67,
    fromY 123 rowY68 z55,
    fromZ 123 rowZ50 y73,
    fromY 123 rowY76 z47,
    fromZ 123 rowZ45 y78,
    fromZ 123 rowZ42 y81,
    fromZ 123 rowZ40 y83,
    fromY 123 rowY84 z39,
    fromZ 123 rowZ34 y89,
    fromY 123 rowY92 z31,
    fromZ 123 rowZ29 y94,
    fromY 123 rowY96 z27,
    fromZ 123 rowZ24 y99,
    fromY 123 rowY100 z23,
    fromZ 123 rowZ21 y102,
    fromZ 123 rowZ18 y105,
    fromY 123 rowY108 z15,
    fromZ 123 rowZ13 y110,
    fromZ 123 rowZ8 y115,
    fromY 123 rowY116 z7,
    fromZ 123 rowZ2 y121,
    fromZ 123 rowZ0 y123,
    fromY 123 rowY124 z127,
    fromZ 123 rowZ125 y126] : List (Strip pairRep 123))
private def pairs127 := ([
    fromY 127 rowY0 z127,
    fromZ 127 rowZ125 y2,
    fromY 127 rowY4 z123,
    fromZ 127 rowZ120 y7,
    fromY 127 rowY12 z115,
    fromZ 127 rowZ114 y13,
    fromZ 127 rowZ109 y18,
    fromY 127 rowY20 z107,
    fromZ 127 rowZ106 y21,
    fromZ 127 rowZ104 y23,
    fromY 127 rowY28 z99,
    fromZ 127 rowZ98 y29,
    fromY 127 rowY32 z95,
    fromZ 127 rowZ93 y34,
    fromY 127 rowY36 z91,
    fromZ 127 rowZ88 y39,
    fromZ 127 rowZ85 y42,
    fromY 127 rowY44 z83,
    fromZ 127 rowZ82 y45,
    fromZ 127 rowZ77 y50,
    fromY 127 rowY52 z75,
    fromZ 127 rowZ72 y55,
    fromY 127 rowY60 z67,
    fromZ 127 rowZ66 y61,
    fromZ 127 rowZ64 y63,
    fromZ 127 rowZ61 y66,
    fromY 127 rowY68 z59,
    fromZ 127 rowZ56 y71,
    fromY 127 rowY76 z51,
    fromZ 127 rowZ50 y77,
    fromZ 127 rowZ45 y82,
    fromY 127 rowY84 z43,
    fromZ 127 rowZ42 y85,
    fromZ 127 rowZ40 y87,
    fromY 127 rowY92 z35,
    fromZ 127 rowZ34 y93,
    fromY 127 rowY96 z31,
    fromZ 127 rowZ29 y98,
    fromY 127 rowY100 z27,
    fromZ 127 rowZ24 y103,
    fromZ 127 rowZ21 y106,
    fromY 127 rowY108 z19,
    fromZ 127 rowZ18 y109,
    fromZ 127 rowZ13 y114,
    fromY 127 rowY116 z11,
    fromZ 127 rowZ8 y119,
    fromY 127 rowY124 z3,
    fromZ 127 rowZ2 y125,
    fromZ 127 rowZ0 y127] : List (Strip pairRep 127))
private def rows3 := ([
    shiftX 3 pairs3 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 3 pairs123 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 3 pairs107 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 3 pairs91 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 3 pairs75 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 3 pairs67 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 3 pairs59 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 3 pairs43 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 3 pairs27 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 3 pairs11 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 3))
private def rows7 := ([
    shiftX 7 pairs7 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 7 pairs127 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 7 pairs111 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 7 pairs95 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 7 pairs79 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 7 pairs71 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 7 pairs63 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 7 pairs47 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 7 pairs31 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 7 pairs15 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 7))
private def rows11 := ([
    shiftX 11 pairs11 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 11 pairs3 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 11 pairs115 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 11 pairs99 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 11 pairs83 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 11 pairs75 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 11 pairs67 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 11 pairs51 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 11 pairs35 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 11 pairs19 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 11))
private def rows15 := ([
    shiftX 15 pairs15 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 15 pairs7 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 15 pairs119 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 15 pairs103 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 15 pairs87 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 15 pairs79 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 15 pairs71 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 15 pairs55 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 15 pairs39 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 15 pairs23 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 15))
private def rows19 := ([
    shiftX 19 pairs19 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 19 pairs11 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 19 pairs123 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 19 pairs107 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 19 pairs91 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 19 pairs83 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 19 pairs75 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 19 pairs59 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 19 pairs43 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 19 pairs27 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 19))
private def rows23 := ([
    shiftX 23 pairs23 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 23 pairs15 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 23 pairs127 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 23 pairs111 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 23 pairs95 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 23 pairs87 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 23 pairs79 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 23 pairs63 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 23 pairs47 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 23 pairs31 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 23))
private def rows27 := ([
    shiftX 27 pairs27 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 27 pairs19 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 27 pairs3 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 27 pairs115 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 27 pairs99 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 27 pairs91 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 27 pairs83 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 27 pairs67 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 27 pairs51 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 27 pairs35 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 27))
private def rows31 := ([
    shiftX 31 pairs31 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 31 pairs23 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 31 pairs7 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 31 pairs119 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 31 pairs103 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 31 pairs95 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 31 pairs87 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 31 pairs71 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 31 pairs55 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 31 pairs39 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 31))
private def rows35 := ([
    shiftX 35 pairs35 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 35 pairs27 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 35 pairs11 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 35 pairs123 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 35 pairs107 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 35 pairs99 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 35 pairs91 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 35 pairs75 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 35 pairs59 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 35 pairs43 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 35))
private def rows39 := ([
    shiftX 39 pairs39 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 39 pairs31 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 39 pairs15 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 39 pairs127 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 39 pairs111 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 39 pairs103 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 39 pairs95 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 39 pairs79 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 39 pairs63 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 39 pairs47 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 39))
private def rows43 := ([
    shiftX 43 pairs43 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 43 pairs35 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 43 pairs19 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 43 pairs3 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 43 pairs115 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 43 pairs107 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 43 pairs99 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 43 pairs83 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 43 pairs67 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 43 pairs51 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 43))
private def rows47 := ([
    shiftX 47 pairs47 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 47 pairs39 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 47 pairs23 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 47 pairs7 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 47 pairs119 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 47 pairs111 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 47 pairs103 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 47 pairs87 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 47 pairs71 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 47 pairs55 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 47))
private def rows51 := ([
    shiftX 51 pairs51 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 51 pairs43 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 51 pairs27 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 51 pairs11 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 51 pairs123 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 51 pairs115 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 51 pairs107 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 51 pairs91 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 51 pairs75 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 51 pairs59 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 51))
private def rows55 := ([
    shiftX 55 pairs55 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 55 pairs47 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 55 pairs31 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 55 pairs15 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 55 pairs127 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 55 pairs119 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 55 pairs111 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 55 pairs95 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 55 pairs79 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 55 pairs63 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 55))
private def rows59 := ([
    shiftX 59 pairs59 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 59 pairs51 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 59 pairs35 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 59 pairs19 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 59 pairs3 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 59 pairs123 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 59 pairs115 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 59 pairs99 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 59 pairs83 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 59 pairs67 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 59))
private def rows63 := ([
    shiftX 63 pairs63 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 63 pairs55 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 63 pairs39 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 63 pairs23 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 63 pairs7 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 63 pairs127 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 63 pairs119 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 63 pairs103 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 63 pairs87 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 63 pairs71 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 63))
private def rows67 := ([
    shiftX 67 pairs67 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 67 pairs59 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 67 pairs43 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 67 pairs27 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 67 pairs11 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 67 pairs3 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 67 pairs123 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 67 pairs107 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 67 pairs91 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 67 pairs75 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 67))
private def rows71 := ([
    shiftX 71 pairs71 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 71 pairs63 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 71 pairs47 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 71 pairs31 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 71 pairs15 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 71 pairs7 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 71 pairs127 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 71 pairs111 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 71 pairs95 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 71 pairs79 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 71))
private def rows75 := ([
    shiftX 75 pairs75 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 75 pairs67 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 75 pairs51 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 75 pairs35 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 75 pairs19 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 75 pairs11 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 75 pairs3 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 75 pairs115 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 75 pairs99 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 75 pairs83 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 75))
private def rows79 := ([
    shiftX 79 pairs79 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 79 pairs71 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 79 pairs55 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 79 pairs39 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 79 pairs23 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 79 pairs15 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 79 pairs7 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 79 pairs119 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 79 pairs103 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 79 pairs87 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 79))
private def rows83 := ([
    shiftX 83 pairs83 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 83 pairs75 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 83 pairs59 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 83 pairs43 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 83 pairs27 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 83 pairs19 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 83 pairs11 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 83 pairs123 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 83 pairs107 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 83 pairs91 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 83))
private def rows87 := ([
    shiftX 87 pairs87 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 87 pairs79 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 87 pairs63 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 87 pairs47 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 87 pairs31 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 87 pairs23 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 87 pairs15 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 87 pairs127 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 87 pairs111 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 87 pairs95 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 87))
private def rows91 := ([
    shiftX 91 pairs91 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 91 pairs83 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 91 pairs67 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 91 pairs51 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 91 pairs35 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 91 pairs27 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 91 pairs19 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 91 pairs3 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 91 pairs115 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 91 pairs99 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 91))
private def rows95 := ([
    shiftX 95 pairs95 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 95 pairs87 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 95 pairs71 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 95 pairs55 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 95 pairs39 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 95 pairs31 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 95 pairs23 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 95 pairs7 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 95 pairs119 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 95 pairs103 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 95))
private def rows99 := ([
    shiftX 99 pairs99 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 99 pairs91 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 99 pairs75 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 99 pairs59 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 99 pairs43 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 99 pairs35 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 99 pairs27 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 99 pairs11 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 99 pairs123 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 99 pairs107 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 99))
private def rows103 := ([
    shiftX 103 pairs103 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 103 pairs95 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 103 pairs79 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 103 pairs63 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 103 pairs47 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 103 pairs39 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 103 pairs31 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 103 pairs15 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 103 pairs127 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 103 pairs111 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 103))
private def rows107 := ([
    shiftX 107 pairs107 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 107 pairs99 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 107 pairs83 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 107 pairs67 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 107 pairs51 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 107 pairs43 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 107 pairs35 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 107 pairs19 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 107 pairs3 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 107 pairs115 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 107))
private def rows111 := ([
    shiftX 111 pairs111 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 111 pairs103 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 111 pairs87 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 111 pairs71 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 111 pairs55 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 111 pairs47 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 111 pairs39 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 111 pairs23 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 111 pairs7 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 111 pairs119 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 111))
private def rows115 := ([
    shiftX 115 pairs115 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 115 pairs107 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 115 pairs91 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 115 pairs75 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 115 pairs59 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 115 pairs51 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 115 pairs43 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 115 pairs27 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 115 pairs11 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 115 pairs123 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 115))
private def rows119 := ([
    shiftX 119 pairs119 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 119 pairs111 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 119 pairs95 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 119 pairs79 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 119 pairs63 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 119 pairs55 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 119 pairs47 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 119 pairs31 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 119 pairs15 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 119 pairs127 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 119))
private def rows123 := ([
    shiftX 123 pairs123 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 123 pairs115 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 123 pairs99 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 123 pairs83 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 123 pairs67 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 123 pairs59 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 123 pairs51 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 123 pairs35 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 123 pairs19 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 123 pairs3 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 123))
private def rows127 := ([
    shiftX 127 pairs127 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 127 pairs119 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 127 pairs103 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 127 pairs87 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 127 pairs71 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 127 pairs63 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 127 pairs55 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 127 pairs39 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 127 pairs23 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 127 pairs7 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 127))
private def patch3 := 0x114cb933a08e476c7e02334057606410e046407d5f18b8074a94e1c20ca2bf8e811619abdc4bfda734212c6fbc4601097e62980e8bb264c05bde031a06bacf518030609d640962b9c0c80f8d6600a155ce887e04274a656843db8581c303523a90000efac1d0af36fa4e063c8aa08c29c5d49a404e2ebc03015f75eca023197715410f819b3a08ae68c8d00437a68e8160199ae80a796b48e00c6f70b203f701f0285403884bc0459ec02008349085e0be44f29400ca3b64cc05213158204c4e78070c084964405da27761022d95953c08a0488ac032d371380a2508a3bc06d879dd606ecbe42600a9766918084813bec0814ab5a83062ef4c401b51797481c41888a02fe51c0c6040ece1e8134462e25801b956bb011180c0c00222ec8bb015a720af040437a6d02e2d601cc0180d31f51413118b60060baf29c2e116115e04865eeb403f6426378a049e20bc09052bcee0542c29b608a258d3684d9b9138403d9d5826042ae182e021870a15021480f3b0260943cfa06bcb5c5a00917208481c889782c0d605047815fac601f140622e86806e31f8000e4cde384078e3dda503e92fc890101b6c0a41008129fa2660b642200e06d6a3005d38812c07f415560077a8405403f32565a0114a469300f986922e140e3969f03493a6e9817b1f282c25fc6556217687dc841bea25a2400c393aa980f10d418815b2ba4c301396c64f81d882c6080e482d36a07c0338cb02196449688e5b4e12802e56e4020298bb5de0b6c4a44381e793d2406368b353c155a752280910648c2849835906402a93c488079235cec02d15748f012d3073802a584ccae07a617c15015768e0281ac21144003951d49c0142d300f0396000af842433f3a009dcf9c1a0350bf5580a6a28121004023d9080615960560668365cc03b41281c8018b372ac04497f2d605d288d83008814544806f32e2400dd0de10001d8c98d3008d6604209cf00c2ec0ab55013e046a7c209025e3d6fa8044a0c8ec0b74d837215427f9bf0b7c11683805727a7d826596e29203a42365a02b42d8f400810769c00788da45403aca7d8c00de57ece8000b0737c09b5549600546a34301b423883f00e32eb00805c0774ae13f0b686d08ff30b2584c6add428204c874be0002c1c4f09af5b85f00578db974227980842148230e1e02b91b6ed8090abf57c0b5d159ba06c82689102be4767688e9a8c5b00c94cf1c006762693001b85a61f017c1f234c048553aee04d8a0ca2035d15e2e019699f070285d4f1d210f6965d502d0218d480b5a935d089594681e0642594f803492161b81a984c0d404e56d81603e0a3520019406b1b01022a41fc0a8d1d96806600f10f011d5887b013d1df6180bece983a06545745302261ed0080212d820c0c048ba7e04a29311301485389d011ba693a00cc40799604e4545bc009e1ef1a057c0555640be4462a60426016000af734a1f8016a58680027d6100e02f2a78c210df5487b007c2ae2d42ab0ea1dc05ac6dc5b02af3847f8089a9e3a84c7c1c880057a5b13702a103ecb80be29c1e00c045b9de55f255c32011b53656856009454c4b3c4ea740280a0ce6002a53a4181309735b009307a33e05ea1d80402843b82000f425009847987cb900098845940acd2025d811721b04402d14203e02087e18e00bc36adf00eda420c86a50cf07211c89e428014c2f6e1004b21e5c00134bb3ac05a234061027f3661a001723054805b91da0202643f5dd018e4a422816485e28846ed121e013309246c01604a45085330f65400005380ca054245cd7011f1acef012d9c224c0a989d0dc03988b046027727e8280db2330ac08d0592f004226b928192c4a80c04ec21d01400acc3b6a04e40a93b11034846c85500d92d0078904128139a8547418fb49e31008624a2142aa42493604fe5488902163ae0f800c9636bc0808af28604ec42cc3013f3bea28d4e0081740740ff08212280adc4
private def patch7 := 0x62857ac92462280c405fdad30f00e8d7531403f4f887901e9776c4004ebfd0340579f0a6807d47e9fe02a76b2f089e42da4f80e1d43c20085a321e909467e03d816ab9e0b80259a0cce04009dec2025977a6c81bfb2840c00f554d8e14ce642e502ec6ee9604debdd19800bd5d57803d8e49bc008168b2a0049284b38204d185d4075ebe802045e2488d00ff3986542d7d18488081c9d41b1438032d30111bb930407cd774d8067489a5b0ad74e936063708b148119472184064ccbd5813cd23513822d0fb4082489e69fe17a609a2b022c5f72605a9b350a000fc4d61e08c81408e03e54f07b820122348409e1bca5c182a771300a1b5a52d81f98857700bd9a517e036a90ab0013977a0c814cb740e411009202808046696603ae21109800abbc118061dd68361482e2086001033f7000d3b2a82409d012d8003f8c89f90bec4684280da39f2500c954cbb60044ed807092e75c3409dc28e0782afc5dd441040ec87c03a953c16015f22897c48c88858208065854503a933aec80cb279a0802adb435817a476d660add0034701b88948d4032dd20aa08321910f04212301b8077b527000e394d88c03f2df4590ba548698808c35a6840ba980a60082c104cc00b51bb6a810b36d0a42b717e26c17209e0a0035029910014931f4e806d062d8003dec41c808dc5c315813d2f86580db146166178a7c80103eb2dc160199ab7340097d969e6058abd4a100c82db53013eb0940c0e743b3400598bc40200b5694a1002f05ead40a9d8088a05baaf52d02ca2672180f30ada5409e4ecc7814e43566b0b305200200a3aaf840077cd34e40360d0838084712b540815a679200d0d368ee07903f0a0001f6829280c0b2d4a4a3e19aa7a01d6d448d0397202b28159ae11942f381d90e072e684f50b2f1d2f8011aa9973c0dc8f5a0a00fe066a1014f68814819914b75004c56a39a033ec84f500c65450300aeb3809c021d5ebd80464be0ee01b761c8e00a8b25354057cf54a200e0c5d40084d562f401732900580a653a2f21406bfc9c0ba90ae0d00b92418780709859420500b1c9003812ea3a01d10130a40e783e03c01b2c945d035c19ab5056828429800198e98a05c89d000016f5e296819d20503803e16b306068422d81037920a66815e2881a00e381d88c02ee7623400973db1d81bd11d16029755c8b002c6ae58110236164d0157a810502df0488ee051e4b5fb02fe45c2d81a81533c808a1620b603e088de0015f5be88042d8fd97806957114c03d29b19e018f5d2020097af704007f0b9c38021640654010311b2d803ca4d7c40cbc1a2c6065a6a8bb01ca544a6818b1ce2f423b57905416ca088270b1a3a2078469a4b78800e57613c066460c1401305ba4e0052aea11c013d56ad606884b837007f59294896ba1f020007cf0c2a067e4bc100202486c5047e2db2202610acc42068019cd0032a29e3b81362671780349651bc030eb080e016958a3e814708174409c520a0602cc751f801213430980f89f47040b808bae0053c8e46a009004920859e8ad1184be0122c2067425c0218d659e14847aac02900cc42a83a05428682a01375684b80282c600c01d14ca74038aa640c015355853059485411801455c178037a0f60d129542e38012e08273402f15c084136c6e1ce02184c83600f90df7b40424e8bbe05944cd3312b33527e04da28520c0acc76ace160a17cc4002a2eeff802d8228788b68b297600daa9888091953839012d8116d003442b42405e6258ba02d60428f817e09b03806d8fab0a05246f4d612d521a6f041da9914008751c10e15ce014c802a819aa3097905b0bc041542908025282d8802d32344380c4a5a2a404e03f3dc04344d99102ca0766b84ef9d757003a93793605903d46400223a6d5054b18e00040413b12415963546e00d3412bc8892a6625c26812707402d26a1a1027a14ca9807d2682780984e21440566424b90acd15e0890cea3b3380b08631220574164d012842ea5e81191844f00af02115a132e8d0be022e212b6887925e0880af80487201ac93cce012d2aadc81578ea0440ac83b93a01aa36dd80aa223c0a043723744c0ad43d8b00468738920a8d2a60201381324000124f42f201047d96b020b35a8f814809b3c808b4ea0d211c60f5d8007f49a5785068ff5c406dd0893a052445014006c018eb847907573c077c4532804be5e05100cd41c9200dd17b58809c426a12019e80d30
private def patch11 := 0x1230921a6093613c2c0306720358167b8c51c08702261e1112ff40c048806673019cb5253406d1f506201b6fc8db02d1744090600a9744002bdfb0e818d65a50301d57c000814d3ad2740ef17a1a8014afc80d13d115d2482418420840db581b0a08f62407100971458d060ca632400e218e8201848141d10a9b13f6f04e1bcb2f80dc8becd608de2c0850c6b1924f815333677010c4ff19408ac38d190b77620680061bc053030d00e31a108cbba8202877186f8041b8e7280e59719d2086666d1b03df5263d8073bbd4a01178028700516ccdcc0ac90955a80d6bb32500778485d400e4a46a5140620ecd81dda7349c29bd25cf0084c5fc9d042929068021f0631fc0965bd92205aed2c0f040c3c6140133974ab830a4b4882286c3801308dd74a76021c80b1440b599f9621796665ac1b2d2692f81871a39700e2d372d007847918a0bf3092cb845a39f370105c18a603390562c6034f5968f81a827c69009c47955407441060103d94401e80bb158b200d643647a053cad1fc101573818860e8312a40e689a3d011dedf534026b61ccc00ff933aac0ff457220280c4287602ee5cc9600d5b731dc0f54c4a50078e48d73030c5b47200aeacb89403adbd92607d656c3b03ad4381381c7a3c3340b657e800049493a350a68552f280c4a948d80c95303021246ca59b02835f69d85f800a0dc0188f551a07900f542039b3749c0568ad14684f847606607b216cf1038b186d780a1b5c24407e91549645d2acd2813e210a208517821a0809283acf427a81880200456848f8059b1a62003e9a884406864add3030714709802da4094c0e74db89a14b8bad19021d61c7001a596f6b00b1953a2807460291602f54f66e80ef9fc8d40b5d4d94e021e9ae1703982125504e63100dc0cdc11b761060b05cc092d6484c01b99ab02c01e9950e613c4c0c5702d13ded88509ada4680e40561b6161889d140b7b0ea9484f7af52642859760a8155a845aa03960360c80f511f938051c48ce000dea85d00263418eb8011b1c1640bbc61bb606ba00d54004240b1b81342316e001a8184ec11aa6065902a71550301bd8fc1e82da427238042cb1ce1017e5e85e006bb0c14c21458685625049e91902735385501b51200f8076c01c8e169c5f0a409865de2301531bb6d423b08e4ae06a05ec0e005c5f8600174a3324401d055cc406501bd74104643f078157a69000cd30b502033fc8e1bc0a200cb1485b10c323c2b651496205ee5c96b01c3536a9804f91b93004fc89c860066bc83303052b8a98102aa03e407c15a17c041612e230b0917ab980a4acc3640cf4699aa06360094900cd181228567a013700145710c605349346d030f3660604e09e577000b503be805f638d5701212871480c32bf0d408bc203fe05368acc3023b49695814a06471427309041201bca1d6708465983a80c709888009dc85b7e04789b426032b0062380b2aa53000c64359a203fc62dcf03250202b80d31a578008bd1da2e026aab4300b190dc4b808ea824cc24153c28a16024749208db2c503009728d3e005954c8901122ab83b0a854123e8499a9f17802bce83b20152a7ca900115247a017793b09c2144fcb82052a64127006236ef005549594a40921148b405067ac9b001e52e5180ba94779400754e05e047686ccb018e432b800642415a80ba43d982055e624c0101f432cc01359eb2ec0b449585205685649602be2564d81391ca11406dd2584e10f49c8aa02a42d81b00c52540202ac08e962056a4c8150a7c3501001391b4148003d39006018a968d0024b238ac8140181240098025abc012a8e92000d6372cf0d540863700a3cb1816051e3ccf300d54827c014795b05c24f91f18603d6830470802360ce80a69b25f4037d11a36212a615aa023b3067f812e1643880649148d21018585b80a07210b8812d98c1c80744e922a05462bc2c009149e28813f13f1b000152602a024e88cdb028f16052804e88f73429fc940aa034036d9e
private def patch15 := 0x8a55416b8159b517ac10cd3413200def69790393608b101daa8d75c0d708f542003ee460f047a04491052eba25a46631afc64090e1b451035f5a8f2890f38a71021c1f796205f8c31f403d15bc3b0181b7d0100b710e536089e728cc0b934471281941b4a4811b89114c061cdc45c031e6c25f81f32ab2402f8539ab608e208c00045f1968400133cc4d81194189e801bef29320461074860016bda32c10d05eb3408a66704604582567900c7bca31c0681dba7408a23e52d005d7b4378c593887740b702b57c06e08ea1900a8764b8019e32e38810a4cda4002deec513020856939021e1921840365e2956060c77a742c5001c6080a5bb53d40b39b387c048e122d5043f20a6e80a93577b00c68dc4d0037a4a6e103b854242051fb8f0d00feca93300452d957b13833a906006cb786d4288dc812406daba08b03fb25ccb01dda9116c1064d2132050a8ce7003f42e4b781cbaad1443088789d60680929ef007e10d7409aaa247c84c28894e417c26ad5f1232674cb00813a022c0d296921a02e8e5856099a6b2ca8da41c387806e52fd001040e29380b88245050092a34a7c0ec4803c004d2c51a7033d5d4350160a918100df0dc3d007547ad8404131f45a006ca65a1c30347797807bc7b864000e5632e008cb426e0296d91aca0290dc11802b354aee819b8d18dc24b1bf96001c2ce9bb08687141001ec9824780eb81c37e064c8edd002c26322b012b2f06b80c94a6c5636f09e462039b47c2701f902b3b006385d5620146dd87009d14e11e81861228b00ab18306c07ca2b46f01f467c5581d39e425c0cb49640c1548c046b014e6aa650199a981b04f701311c146ac984718fc646c100c7b4a0ec042594ada07801910f038b09cca01e30a835c24d4eb4e81024d38b902982a72005242ec4ec04397ab620352c513f030d1bb01807fa778a004108dd1c12dace05003be0981e01ca0bc4e88e08e488a17200454803b20be59002d1c09b40dfcda90a0488b115602c55500d80e9aee4d844a81950400d4cacaa0b36330bb00beb1c1386d8426af0073639003032b43a64858c9366b4039d0d46223d0bdc0d03910f04680c92d05a40178cf4b6059c9f86701a5582ba806cb180e40d5cd8918065423da1006f500f40d971cf41427297709801ccc289d02dd4ba338028b0a30406dd48b3e0384bb81808a0524e500980459900c191090a0506a20dd0b6229c0a01489ea6b409b0c83dc0484adc1c0a013c6fd84dda8265c0ac92b9be047a8b5ac09b02c51985b38562ec0db43c09205c68150d01d65549a8135a9112c8d787d81606a01e0fe01a65a06401a713e1b00ca44a2a6048a9f916035c0f643010bab100c07e95a12c04c87b1a3025251633807e1ca86009b9341b406983cc0401385888680cba1477401a4bd46604f0135ee02df3ba8200790f890028b06ec0e06260455301a64eeb800b323e704016d4f2d8060c5e10102663b4cb80102dd05825a142ad004e2285e1080d5ac4a80091b385c202d6916205c66a11101605349c81950b039c07e5429d606262b5210a314d665817e1852c80cb45e07c009cb284203142962f00531618682b305f2ec0344615ee02d737a04819083a02c0b2c98a8e05c02054c025848802849c1ab7b004c9538fe04648e0e602cc08eab01800b4304079c86bc204a4101bf001950a9180a0a6a4b406c13d04821a0769cc0b020c221817d0172b403993da2000ba9c13800f34fa82017d0c703423ec1941a04c4814ae08184e495809ca8508c072c0d3c202b4561de0a284522800a5a5148c0b90620e005ac364bd02c129a2e00d990b72023dd3b834217e5ddd201934b009803aa1a5cc040d33170151022148002c44ab1051681266c46bd230be01708dd400092118f9007223e48809d882a66058c0680302c30ac1900751367300229259e204ca6a05b023b3a2418478a580d809d80426600729707e021d3d01785518c02940300bf35c037288444007b45092002e227498204c57bb4021c9343d02651da8f85289643d809e49519a31de1a1d209f009ec8808a23e24806b0beae4232a8900b02a50540201520380c00454db2f000fe045cf
private def patch19 := 0x5dda7f7d80809df2f6039ee8dd10c7a2cc67824214c0f80311fe04c074018a7f03fa57c08844e861c8802bdf804e0646db03d00c47d43d81c295a9b805c9b7422025ef7cc4024277813019732660404f9f004a0352db20301467a87f090ca5cadc2c6ce35200610d1d5e09b47966285d81828e02689e905008de2587c02fd688b301e6ac715c0551ea134071cc1885040f44499020326517807b5b7b8e02ceef117008e3eb7314fd37c66c0f214d9fc0514a3266020e7503b01ac89e9c80df97814e04acce1d603c75460880f93815cc100d0f1d01150e4d98039d2df118169a7093010441234c15e0d501f0baa225110167b1e6680e68f0bf413ae66ad2002f77867821d8113205048d0a020570d48cc031364e3c818db0f4100269d715611ae7e2c403c3044f9821692f07c307c2d2463146e454400d66ccd980d8b3e74010a0870d20286e58ee0b9e5222681d60fc7b80929b6844015ae70b100b57267d81b3a6364405b09559a02a8df136019f095670455b9823408750fcf60236182d50b95036fc011e36004810289c8a81008e483a04121024905ea04c6540f18fd9ce058cc44f003a341e9c81a185b8c422b1c016e079a17d8703b5020d8809332f6dc0c346fc8e022adec3f02fa47af5811634a04428a18d2da06403b6320375122f80197abc15c4e69109ae07d40d4f301f167c810066b6f19c2431b583e03bcabe0a018e656ba05ca1cb4f40701693ba0672a302202f65824001ee05a18c29a17f218010834aa8029615b2c006f0dfa840e20fd91804cabcd07038c070c3004cb520ec08f98a088243ec7075006f50314099c2453dc0a956e00202bec892703942ce8405a617b62c0a30eac18046e52250091665a588188a5c274446906c88054c9bd6703921ba6201b715c44801cd8d9e203b2bf0a902e406afb084f3220900c44e12e80460b7c2602be51e1c8148a0f6f00b39331c2013a47e6b01c51c52a80022208a00bec05ba2028a1ba680b8113a3c80bf2fb228026c1e4de154093d50128853e2b113c1637fc01c970a8e10c6c24610a8220d008437b012340d6c991540278bb0c6117e1c12580482dc4cc2af52e82806a40ad0e00a624729001bafb00400897c0e4026a1325203143c60d04b22cc4440d682499205180e9f30263378e585b00211500bb0fb90001d805a4902042ad010043ad832023453d33a06004894c01dc5208d002aadb23c22503fc8a059486009018c5880285781e2120043009c80068c0107402b342e6c80e2aa23740c94759d606424c4c0027e302d400ed85f8642108e241805f4674a700ce5846581522192b00c0cc900a03700ba19097851c8a01820d044005e94e92e02da93177031606c5881581d23040ab4582fa05e65680008475228a005e29d37840bd4e9d4024ca7c6f022344690854e9dd1942a9c89aac03726b5b802f81984101568ef51c00ac1dc2205742293d088152c10049028a05428d91092e0500175800208006e6011622a1f42b706a11c00f8a045402e001e1205598bc430048cf831835ae0bc2001450c6f3842227229021693697c35565443602660dab40427a6e26c27d43eb5a03728ec3c1ac01941b002c26d0600155319560280205da11c3304c280d381771026491e0e0211c0bde7086d380cf01098956400870fa076145410d8302bd0381881298335840a3c9f130052c03cfc02ad1be0b80eaa1324c0a2c0aa20001086d3e0062080ec00752491940a9843018053c2d05402921c647014291b230043d2104403e46b51900c635cc4001e9e758c05ad1115624ac62c3502183a00300ff1e31442788f80e6018c90c0b
private def patch23 := 0x1b6028ea02e0dfe2203b607b3a02051f97400559e92dc07e6b1c80037e10b4780f9b8578c0f19373880374f744e02067a020023c0183700e6070cdc08f60207b03f35540e80e726dafc2b41c60c4088e0958c042a156e105368cfb940d302852817564be4700f876cbb85e42cc0f40d5c12d18229a3fb0604063fab505fd17c7340521185a003cab1a7a017d78a4a019700ba580c7da296e1112d8e04013e78a3182289061e00df57a14220168eeca037a4c4ee861c1534100579df8400204e2da5043433c0e801dbc41f40410865e807d6119e003d744cb101ceac10cc0d6181830137a54eda00671337a81c8aca008027560cf6070e96da003e036cc281fc210008b0d06b8620504d412303495ac9801dd19771c4eed3a0f400c4eac7409006ced580ca3546c02ffc67ac600f8e905612646be0f0039a25a9c699186360010ce685103b54b003811736824c0a6da286607b64158c004d6b4d2007d39403030089e9c413bc1cac002ec6202a01133454e80111c711e052c91e3803ae4328484b5b3f67c2b15433da04de4528f006771041811024a9640e592c8c6072c9683a01c30a55b02000173002d25588dc171c359da00ce6bea801fd9041540dc93021a007adf47101753fb4485421249e42c0d6f82e0670aacaa0b9347e0b89f88dc0b80541b50c8075a80860028310b3d81672e33d80c7d5c80a02aea263d03de2424881b30017ac0cfcfd35e120c4caa80bb238c5b008036101002cd1f4cc17c60c81b12f35628704af22b97c2d9cd632007b628c200a965e66881a5a4f4000e88df8ea004ad605b09193574201632b84700c954291a079a1845b01d06661101532e11ac09f4d0c6e00c8ced14019067002000d014a7806b5054960188d10ae0bb51c866015902a8f824d59f89a002ac2d8802d157211808a32c4342e9c03a18076c2cc780aa2532aa81d690e11822059f81203f418670022360c00059f23f13c0e749099e22f86b65f01d624134014b04f8e02e94101620020c810001e72e32881c397710008c1731662194c411f12e84f814012a84a90c08448949c06648608803960fa4a85ba9870340458404f0067e2e594039204451816f98a7240e2c4499a020aa41e00b712fa000591a1c228070969a8a06d05dcba11b04acf58029b162a825698600615c098c9b00de5f096858c22223c02758c01606c22f53503681588c00651c191806f56b240012abd922036b2086a80651769440b7d241583320999ce01e7494e501b903e2e024613fb9201a871238004660838018f9e524c0a213a1f206de08c600a0e5882c81961bc2902d30b40320372b607c02af49478817100a6f802216e24c15967117402b3372ca81928965800b94cfad006844dcbd034a1447881869924782af1191bc13ae0de3303093b43680e72715f408088043416964184c029a45691817486a6480a94db3040146366451266328e1802d2e308c06a94b26805c27f83e03382383809290127dc0be8cb9f6104eb5c9b12542d0e880072d42882c8c99156157a3919e01033250b00692536c408e92f9ee06424d4241a774825000cd2ac188089cb23a204f28a8d301db4a2a881771980b425a9540e206361c4a4031c10a1c00dca7a38401dccd3f800f8aa4c00a254a01b8586010180038425c30159259ce408e053444086329414801294c00004e67a09c010f5102d84e89a368423914500205c82b084025528aba056813118009f4452e401886b1ca028f1cca800fd9fa4cc0aec2ea38156a141230a9317ea6003c9c96ec0ac0a219414407ad13085b40cc7816884532400f941840044a6c54c01ed142dd8031a7a13c05391725e03d023dba027401ab00018a7504409c4aca2e15881c4a4018f44a86015115b0d00938ec8c8240e818aa02c013243048b85778c061d2487a052e5904a016344a87806c25a2504aa87791a021a7c968029a236558446a175140a18ab8dc04207909d00964ac2808e39f639c07fc62afe14ce1fd2302343544c009423913804e41b38004ea450bd
private def patch27 := 0x3302f55c012dbd223c2f854435607d69d9a40448372bc02430b23a83120a8b4a07d46a21d10b65ed53021328014430654518204a6ec942028277a1d821188d7e00cb45c570074aba558030470825019eb276440d59a80d802a62f71801ad42374000abf01300675b642a06dcc5d4c00326932a000939979410892a144079e30640023f77c11023a0223200094a76200122f8cad03bf43cf901063b93f80e358903a03e43d6fb01717809a00833dc0c03104f281607e862de002cf6f8648975b760380fe5410d606f291a141bd655c56010abb607810e4402fa00c267af8014578e6c843e0bec201104d906a028e46efc010339d7401be09098010d8c31da06c864e500c520ae5d82251282140049e314000ce4baf800567845785023028b410b477a820334626dc01c974e4e8487bbc0908c5d084944334b7259144507e1e0052ba249c05f56ccb0087621448021e696ce00e4b930142ea93820600927debd0342592a08593ac15ec04a985c3c0268e3cf20b942a6f985a425a6cc0bd18a08607280e9fb03b7440860157a788400170a65901300dfc480b2659a7f85a72be01c0e04e1376080c0ecca011b7040d00dc9c1a600ff87b93806f281d8d011c69abb01fa0953b0085d6f3c002c27da8e0b3442ee585ac1f96d40799a99b202acdc81a035a484b301d3a1a1e007019bab8025edb072010e6c67581f786c1ec0cf13726c276c728b000986c67304a0b6506c22687256603acd20a003b52ce948163ae92c00510c552804768aa3602633792881d800e5642d28273e017840c1210a7161c0d849aa3996406f585ad205dc9bd6f028c31f1c01e68401640ec472a00005ad308a12860c1298446b4922421f14dc2a152cb9433007d1d54c013c21e8040d09270b806b4445a701dd62e7205a823411425a98fa320310cbc7603614143f011a21485c68a5800a012d82c27f028059e4e003b33000827c56e27c10d2c5517033d060d38909aea32000017e2b2165e874a401704d0fd01b118c3d801d592860166a8289d12265c43500d2aff2e407e897c9007261745800bb63c00092b2ca158031581238029048e640b8817a1f8123ac22e809a54e20616647cc2b03752440b88f2ae323845c0bec8e10846c24a036122e7a800ca5080c0d44d0088069e2394801af5d83b81b38de380417d55b4c01e2b8d2d09360392f81629007640d644523016a25e4550ad40f6e98012b03104466172120068a530ea096c59e9081b50091480604e043a0284bb80b00aa5b4928496aae5bc04e0074a4002cb513401a85a05e0005aec30c06fd33b380202bb01923073d42e805caec24409d931204028ca4588026c30aeb055d8e170c0669678d010dc41649013007b2400edaa044c24b162a20038259a1608c95c42701a680c12429fd3086e06940fc580b4a0d614854b9e159c29cd30836030ead8c40b352001801012990a8217506bd60404a540209b252685819b8b61100b90de97c16162f524019a470ce040aabd34c0afc952ec021a859ce02fa3301380ba1048540ca02906a143c9c44f0af32da6201711ae1304b84d09440042ac8d502011e4f684a80018700c481b15005dc2c11d09611cb06014e9cf39003e5491d206121f08212c235a0081509634f4016cd03d60384964f909454fc7481040b574009091192035e037c1d01bd4c61c847fa8128c0a28e783005942e0ff0a1b45e0401730b7128474d0f23205ca0883b0ad410663815c81e4600848fc2280368351d202c80126c00d102775801313519e04d871c0a01e845c138055a74078059852bac04bc7181c02c112a30015e80c264016ca839a154a290da28a5288e581510853702aec0085e03f87e8ad014547668850e9be3e40309259a012309442101584861301598460f02ac03c81e04cc60c84118b246d3015782c0480a48870f612528b8dc10d644e8380822214180878492de049a50d09009249803013715620420b92601615400ec4800034726800f81ed0a00a3839976352434035
private def patch31 := 0x4bd9550e08ca5296103d60232d0056bba7302ed1851de02aefa4fb01e714b8880213f705c248db9c52013efbcd8045907ac600f20ffc30268df10ee1632dd889045c074b80480b7787021b9e3b0a042cf342302ed7080682310db49cb018c03ba14b6d0a020253710c081ea1148a010ecc22a42202f708001ec3c56e05b1b0058410d8ff1321612c59b4004e70af6842bbdb22422bdc1bd412d08cecc08886eef781c5aa963c0d613540205c86369a108e6a30c82199b828c07215251202c2e895803cf286fc048a290a8009b5c40d8036ae514b085776c86019c3240d00fad1c1de187c4807a020c32f63000cbbd12c0bc991a840704b4c9204133b43a021c9180340f4115a9008261117304233280500ad3a13b81009000c6185a318fb00ae28371844fb437e42d2d3fb8206dcb683104232b80b053331b6ec0cfd63ab006d4899d90387346fc01fd8da5d00fd0e91ce02a4e701a00a94b34c820c1571400e4899bf8184a090360c1122c6a002d3705ec0facf483e06840fe47187d63d018009b755640a48b650007a2810710a276c40f80343466ac06bdba03a0062dd9180bfd16c6a84db0e6abc2af5762840174abe4110c72a35a003737a0140de53300003d05be92027159ad3819c26654c0e3d1710c02803c6ae002e4893801d69c63c84091b702e06a08258e0b56154fb00baa089bc0e90ec18417aa4887a01ff6703980133601c02df0ac32a018cd7824012d0535285e008447820d5a0a6000f8d111e08866ae4781e58d42e40ba55c992028a8ea5202865d081019ba6d21425e54fbf815681523d039a28c788133a7b6e000590eca4072c3c51d02285a8a785879b06cc0a856096a06881b5ba014c6522d0160aaa0244e2413262062e2d1d502d15126484191ed94402ed940aa13fe0925c00c764c24017a9d965403299093c00d8c98160aa35561c812126b6b00e445695606c070830010a6383905c980629009756216a00725366c013259cc400773132b8054570aaa0254b9951037c0647484642fc47400416caf8029e24a6800c346f0c01bc8e12f440a5821f813baa4d8f02965280101a5998270046d810ec0008bf4e8027c11908818c2060080c6101050046495995001058aba01a193843c02b15fae8108ac001f09955be5985a108c4b004bc26ca805961a1cd011957cab00ae29e5e80d84388ba061c728870aca1e0d70162a321180c20eb0622534904e0020b3d2e780892d82980839272ea169c22c3a03221589800b52cd1c028812f290022cb5c50021a3ecd981452174d00d180f01226225acda0a504ae7e80ecaa41b40c046928c05dc7043f01e852c08816693a58c05015b11e0614558031aa5336a700b92a915826ad1c2fc35e84110c20b4570230013aba0a406188f408031e5e5ec12ce37022801eaae2702644c8bc015a664ca900cf55429810ea5a088272d359b211421be1c00a651683048da9030846412b254018aa509f01a74b07e006fa85384a754b0388056a5e8db09d748e78857c0600fc03642cc12034c9b41c011d06700002829004806c53086a04585bd74094a4ae730407a4f4c408f4fe11c0446824a3021f36aa2013e9b514c04fd34866029e9981a019a4a02e01688a803c0b286d8aa237639dc200614f000890e20d1a82a4cba14c030e7b565027c024aa002e9917104b246300a04be7384409b61a6e100711e961842192f19c018e9a42b02713521c80cb0197280810ab2ec050848cfe029b09084815681532c08d8042f801a66e19b028a2d01800fd92a60c0a24b486203c286035028316a8c80d6a2f08007750888814d62c132016947a1380cc8766e0033c37bb0021483d3400294ac3d0c99905700223461ba605322c8b0028a2621c006799a6540a90148c004982194601e23e44b81089d803408bcca9b2018c894fb00fe4546b80be1e54880870752b0109c92006
private def patch35 := 0x7eeb5cbd02ca6d0e3824909e0700ea96e31c00cee022d0c533aa9981f92bf3e00a6c8fdda0674d395301c371ef682441010c804fcffdfa07ec0be2b01745cd4d018f3633b403ada1caa011efb00109db25b810204a7f2fc4479d7b4e08f41d44b0c682a83d00e2b309100d498babc111af74b9039f5ea6009b8b230d831848c858077cb4032044037c5a8055b478d01144ad95e0114f28fa040a4a024061586c6580b29b898a01c6e719f02c96b89c8074242b34108d00930087e4dd1d0396377118136b9218c10f845a8a06f8be863031f67c240e1f9133c006851ad70050689e8d04213c62b821b98a16009b8d8564063ec4d450a8353d288190af262c001da840e0712b30eb03d936cda008491ebc00a49a02fc12ea592e0016276239814c2fd7a00238045ec17ac77191037241afe85cfab12642075cea88037ee80240aa15171f013c1a1a880fcc3eb6008781e80300a46baeb01a72d35042fe43c33e0606cac9403803c0fb02171071900f291a24001e0e690002f63ab2c00501acb280d84e1c0e200caa27003b02fce081992f10700e8d398aa08221c8f303353d90381d7a4a1f830345296824944f6991c092220602080ac0500145c29b007fc2dcf4005a71041807792eb08604dc2014036cafa2012fc576a881f018e12c0431bc048170e9682202473573a89113046682c656593c118498a6202985caac01d790b5d402047fd58064aa880a0271526e985ec8d42604ef8c9826217cbcddb03dc0103600b7057a840deca5b2813faa0e08039807cbd8022a62924037d41464078e3a8ae00d36a62a8158a0c7ec004994ace074a0415403a335632816ca027840ea4bf95e06b42c9c602803e50a80f2a3a8a00afce83f602366027d00946823e0100b140780ee80509426a06217d01ba60e9301c885a4b806958f10010aacb8d900e0612ad00eeb1204c016d6fb5a2006b71b103a51c22000472f65fc0e88640ea03288e21e01fa08332002294d9e00e942206c069c8005900321d53f8555a2f68001ad8e1c6161e599b009186128b80d630b00805690c454160495c150b472aaa6011c1898802e048491e034003a6302cf338e1818d8176d0055d49b8a170604cc00ad3390cf819c10e5a4071d770c406ee270cb12350171a001630139806b91b3de16108902b037b1241488102dd55404ed39ba8065c6850e00ff60429811babc1880aa0f2b3412f2ba88f0b6d0bc17800aa557a00ae8e8b08130052a3903431a08b812713d8000d5035198068044cd4024451e54003f2c7474296d2c23205c0709230ae5102c780262aa56409793786a010cab538022f4fe1e80ee84485808d13b12425cc1b970006349eda00bd01589c0be898a32150e68d80087b5903780a72b71a80079083b613486d5e0098454e0e846b2bc07406d80bc1e108eb000001f95001f804422b6f00c84400d80366a544001f04c48180a920b6e04a38c2ad00116adc0d031b0760a006c81788c27f9380dc14f876d2c0b0c1c24004f227b03426d13d1ac1062aa4b209e93f0bf80152a91a40a78b0294059a48919026f3d880854c9145a80b18ba1bc030a9b0ff0952360e9806f2006d407613589821fa811ae0a252fcce0008a9c264010c95c0a057245d2b028211ac480652980680be80501405d22c0bd025638c99852102e6c00b8c8781a05cc3c02a002d5240d848f1cc6d4075d29002024e9ccc502b300499006e2841680a98a81ea202c98d19028e2849100a52682bc482408b7401a09fc04006e4c48581261b447c45d13012404ec71c63220e4345501690cf1600a901d25a12c0595c3018449664014f0e3468025921a6e13f889c3f12c20246b0462a711b0045d012d6059a1701a015146689854299503405591d9ee01b281d6b028e26e74814685c4b402453582e037e8c82d08683a8ca80f69ee3e000852e950145a7748400a24a26580469e85e00121251c004dc4610e02891607e85090db5e40a885c8f8026a8e0b0094a2bed100fe1f40080aa8288340414774970aa313226850784a5e406550f83805323300f
private def patch39 := 0x30157d2e00c13f429827d1f20f201047870e04633b06a8154ba54500c7956c86079cbb0b602226defc80d50fbc4c28a9e68ea04acbe26200357e8168581069b240a092f55002cedd21701d27a07900f4076c1c0029f0204019ade60f0c5935626823196800c065db540808c60610d0c015040784b6bb8560012c1a62405a2d358103965e24f821d01d5e0112883a3e085c36184029d710420e2e8bf1d02725d79f4075aa117b013655d4c80503358f009a955cbe0290e9d5803b7492d2021d98a0b40b51a129605fc55290044e1823501f19067880da03e4c00770a0d28010944b6285e1a704a411147a83207f2011c203721d5270564849aa00a95b118013bae48fa00de7507981c297586402add6958069eae56909b67166d0021ba90040529c7a1e0164e98390ab05470385813190441008d78e2043ad653f02fe0013b01cf1d36c02fc882ab6057eba19b01c76e87780aa23da4005f9bf1d207ce3297503eb0fab98d692049040afd80aba17f6608750bc843c1d020a04e04829dd98a0c068e9d177038321cf7002f0aeb2c04f828d8a08043b82003b11c2d61a008b02580ec1099640402d541401756d25581cd05770806559e2cc02049fe5103ea1c62181570af98005ddad09e32aed5478024f558e305d29bf30408f08e4e807746402d12fc510a381bfa1d10c0d6c3cbb2065434dff00b652714013830614827c99780c06883b9df028c5a2980176a3e6780671911f2047ec100901a75deb801400b991000e8a1d040256c98d203a9002478177a295c4041180ab416e060ceb037927c7e01592605840ab53c27e0568a8096026b3d0fb88d5a9a7040dd84e26804f43da29034b1cabe01c411a154253cf3c7803ecb9cce038a1c40d018e9b45740d546aab220e2246760abd244f980919ff8c0259431cd200da9360d0aa53a6e2017e9c95b02de03e9a034965e212102960c6f81b20924740c4d0e8be151ca4496010e5ca9581bb87425c0c80932ee0686604ed00db5c0a001370be8540cb007afc04f4a30d0032e1bab1015901b7b40b287fb9e02c0bc0180070600100cbaad146022417d8d806546a8c60b103dc4401222814a02ca4e105e0384a5d6111965907d81192a61e40cf0b600603ccae48b021854c408121a95070016d740fe016c1064c02453fccf09790ef5dc0b20f6a281472a246808f15ac4784e6a844f809353f0980388825ca015e351060027ada1c802996c00404488ad7600715a44c015921f1d4091925244131cadc7b020552a14818700a4e405156282205200f1c802b93829980a7a745bc0b70ef06404ca8e0ef10ef400ed05888913e0026952a1c009eaf497016f54c1004382bb09c24d55197205b24e91d02ad3ca44813a9a258000692132a0350a2044086a55440018587420c27f93304601e4a34f009595164680fa25926803353ea2a01908d98701864aa9480ac1567ac00c015428142e059cd00a552845051d8a56b808211d0d224564799e01ae400b30033a7d2fc06a91da06008077db000154e86d010122d218022541040059a31cb802dd06c10002d2703442b188786202ca9709602453e81e806fa6133407c114828006457dd40a851ec9600072692d0041cfa2f600d29ac68016d4149e015f8581d40968dc0e02202918e301e32cabe00b824609c0910e788800428e11c024311ab6015d85a04c0a585f9d0008a2a9df013949a0481550b62540ac8318ba0296439bc006f4b40381530d60400aac5504804845c909096c4720f84e41f7390085ced0e4018a910ab02a30b44184d68366b020a4fa2ac04be5e4690a1e2ac9a054809c284401520144007c5b1a6
private def patch43 := 0x7b2a6da90a90748b180bd9a7c4c11f4c01a8024cfec8d04812367889063c355c320410a34073ac9ca500057d88882438472dc01e997cf007a0a8981147f1dc558086010c800adc015c806b02a2a003ac1973401e6abf4d401f9b7c4e10c4e5deb023076e77023196f22c0515ef89a03e6f281604213e0ad8070b129d426adb041c18e21a4a101714656c81ad016a400a85c998207345665203df460d680c23ad5f0004dd137405b8ce9a400926632a06249a13500b65be0e41598ca9c803df41edb817f368038072c845f008945b4e909147a43d807e95bbf41174700420460ca20a04571de0b86149a1454103cfba2e07e889d30041e100c900f8263a700f1d33a8e0446e7c0303566240280fbba60b808b1cd03201bcd6df3035b60e3180ef36f64808689f59e088e1801c043e03e65821f0c714c034dd7996078c79d9d01596c4df81b1a347b8308863a5e56fe8e9c302316cea2005825ea8c028dd783600e6ebc0303ef298c381b72d32700da5699880050e256801de6ea9f021391f13c0789c5112016ee947808640d57301eca301dc0f94f99ea04aada4480af66128c81448d7a840921a8a54006e17edf034c5708e0069acf92c2a91a006e053cd041610166c0c988b6967af806adbf8960790854b2031f24f2385e18556c4904019876016eade4c0b9c27ee201f20d452c0675b61b207e6414f80ada594be01c125e3a40a6cbfcd6033ecfd77032b52ea985b124f56c0c7d6795e07e44e004084365cde81e19934b0255db800c15f2add50026e658200106979a20051055568161eb28020aca5ee3d01c385d7202f945099407a85d82102f15b21c01e78b247c0f50a612006e671d8303bb32e6d85cda052100a74f645406f2269c60a985fa63883bb116e82c69558b20538bd8cf03a93467481cd1ee1f40e801c30001f4bd5ca007b4912c00ebb2938026b99e032073e6f03a01cf3c52d0417b3f3e0005c6653605c4ac49103bd1845381c18cc5dc009d8c2e027601850100f752f0781d49133a42c1d468b4176e3e00f098f1734181c899f0a40c10ac3c8172c5f02c095c4a712057a0d180004b571b3a05242de360b9328a5c81219599000a013a31c13e8bd8f6032a2e2cf8dd002430c0d84b827e00e6cbc5b005a6506281d20461bc0e740014a303ca25fc00c764e33813b95f87c074ce646e053c9dd52015762e0780e03020844dd077a1a00d2c6c04037f1fe4781bc10c2e40495860ea07080507b02be4ee1580dc248788000d8612401b6a89b50246207128038134978044d7f0e404c8a8868006206332049829168c2b50c1334058e37dcc00885ae9a014ea344d802b15dad005a45699f02255564a04e32ce1c8048954ae8309ab592508fc26722004724b78804697480e229e3ba43035120632011591f8300a793004413b487dca02aa49c3288b22ae5000d0c3b9e625628b8d1024d380de81a503b1a001b94132a13bc34a1c02fe3982000e5ab50600c8ca6186114256a2f005111f220500a9a2480ce07b82c13c4a7c8308b14fcc2015e0856900bec402ae00a09dd8e00101071e019c85c00801fd6782e22d28a1b808da58e2881302541e00291630f6154685491004758442018e0c016047e125a5c01a01222800383e0ef015f1df00c0c680e8e8145851dc502bc154b984cd8a582429c42bb6c0124ab08601de108fa01511e91d0015d34ac0034e8957802a63c60e8045aa720c022d5387605f61bccb01f14ac6700a91417d064f10633a05c8318ef02893d63c8027a2765c251d441320134a5c9e08a85304200cb2464c4022d4b91601eaa3892021445e68047628e1c823acd4ba405aa270f319984ce4904810467ec04c53b07c01f2125f802e00040484a0a6829c0910fe0dc244885c41023a2cab4813794c4fc01f8ffb1e024a9310d02d513825803914d77c01f0e236411069650c02ae2a62e0007268360094cb826a01e289d4902a00f48c015992702c06552481002481d1e200314b6708072a6601004910ca6804dc4d50e0ab518c0001508ba35826bcb531e01227698600334c41e8428a3d42c0701110ca111896870029013c7b807b1666d00a985013205503401e02a41ce1000afa322cc06486d36402949041702ae02e1e014d80032c2a904d90e13d07e88c00df44e8384002510702908d58be04bc5ec8302a310e0600591696a802d0f92a023fc6c8f9
private def patch47 := 0x3324934005a8b4756c12388d0ca0096b36c402a751b4c81a73691fc2a1de10ae04b4f309a03b028f3501693a12c010fd2093e27a2bd01404045603b05e2ac55a00129f91720364e51de1449038d8006715cc582195e232c06aa176a309547d20380d3bdf2200491f118252546db000458232a302081037a82fecfdb68113cf9c2d1a8d706af063a0ac2380831dc214089058140002678aae01b031a4900d5d8d25225aea2a5904274420982310d02b40c05b284e18a85a40f03f7030fb822f8a92f00fe83e3e002a65eaf503ab0b923007631e95429e18641e101ae997f040e3d09680debad36c11406d0e808825a05c0b901032400a72bea0c02f93756207da7358c01b673098819b96d9a40f9d300b0088c3b46c03725e60985eba0b5d00e2569120083215177013375a6c81613166740905c28b6007ea868c03ee03edf016c3394180a697fb9a13d2d01c701a671a86084132e8402b4da183a08425449103bb2d0e880deb8d31c0901a1300142c1dac503e73749e842c8acb88031db0b56058acf42302534433b8568896a2410944908015b829e8009ab12d65820f8261a80681c307a05b2c5ce003321272601f61cc09005256248a06585ce3602df6363401fc8115100bf16f29207be794050391462a882090861dc0cf96595007d86b803080d7087201762fd3800facaea022044d9964011c6f07d01be9b471c0facd087e04b6d2c2803d63aa09014e30e4bc04455bc802002e003801422cd57809b32f69808f47a524048acc8f001e96aa06043b9c2a7c2f9c858fa1454ce05102e35c23f80acb3855005d5a4a022468cc01e09224db24845d3533980d28e3b4804b6c28d702de5944d812caf84740eacc51961772494d8029e33f170063868a840c3d4d072070a1b98c0172640a101622ae4a82bad598fa070c7b42c02436144b80ad337368215977b7601c2d101a03733fa088114939974062198094046c81e200ba01868a81da8591e4052819d120236c850f00b745122050805f9900499970980358c15020ba610828818f1f156c0d64f211206ec6746200e53dd26042932235028797594a173e1bc2511985ec9181bd0f7450057d859d01450b60e01b861a46e018aa4014063c18e1180720350490af44c21e05ab04f5ac256588002149c4c22b037f1307580d89769200e1c05176230041a5f0b801b85984370e39c4025924c1a05da94800025c5701405a11b72b80de86e8a01072c2ca302974e885000230d1e00dfc4081e03c0b902301f35828d85b013832007c9659ce1128c242f033a30c828d2b8fe864245c314c406326653d0141594a88858954944053049cac06765c8e81067546d000322fd1e009385bc3004a88b9950b5125e5981af8b42e423e565a8603aa875db03153c21a00612f5020216452cb000e6ba0e108ea5dc2f81442741ac05d56e83616ae18c8d01773af04018c16a4502d285418e01266322e032c092950d3c26d164001d6a9da06146e07e10fc33f0f014925304829cd3382a0246b402003371aa468161a1206002b9690dc05ac5855901c64daa9016e9a841c0c9c2c9b8003474a01003b59c13001fabb3a00ca4610300206861cb029a44010801aac404400fd0d3920588708d402ef3024b800c1e27a00c4c808c604fc5bd88023d4a054006aab32400bf8aa05012e6a011408dd54470895a1b8384052d4e84215905091a02494009000262a226c085d0c25e01bc779cc0ae00b68a80919837a0042513320056454d1f02d714289803929b0fc2a8c082ce15ac0750e1a6e2b6b2814a8985b402b8b6bda004e829a3014a436bc817803d1180a34da176010ca04b401c44687c0097a0a5ec02bc66bf201bc9f41901d80f4e58508a1d238241ca8bb005a40c8ab0034164fb80ad2582f807fd0c17e00f8009f702c51705884419527640a00d1850010a9c455010a232ec04bb24a1d8098cc91b0055a4603502bd008488c410ca7882a98131d604546c50810d949a6a010b9a14ac26fd1013213345559b022f3aa368039a552740ac8318be15344547201ab20ad285498e530022b116a160094914d008bb49e1d04408d773c05ad1017002ea8a80a11b50e0d1052817f284094c4426a006e7556d
private def patch51 := 0x12349197e078cc3c770a1e1bb8780123349f40935e5986186a7e17703cc5c4940141a1bb240b51c1a9001ecfc0c9017d0e58d8205a9f1900505a14aa03b8f641603b55ee578058b5c8e8059179d14021eb5ea104751ee1f85be2708244e690345008465c1ac0afd0535f8cfcbbf360030df08100486ec851026a74a2d8518bad2e421d5ccb7e0656af9f812b430f5b8067ae2a1c0879cda4807282d654045412664020aa1727c2505694fc01eeebd410a3515d6e81fd1506b82e044c49604d6e08220c0c40e17821e08f3c04af9af83806b81765e020c70c81812828298c30e87305802ea13ee710d67408c80b2b9743009595347e0264ba24900426f2c7810a3830202ec540896171aaa48308b3694ee820482e56021755d4d413acdf4b1092745d4d845584ab680b5993018152cd044f03f916e9e01a312d8b80c1cdf470046ed1d24004072214014b3145380c797385201768be91040c01e4001f69820e42cb556a4a01e4d2d880bd124aaa01962bc3a010002010835a0935fe020a52b1384e02389a4284193ac001d4d951b00db6de7201fb8422080cdd578c2070a93c4b095e68ca8009a32c66049bc1cd04073084cae03e818e3604613603940ea48b2e8066ca58b403af3c4190087177a7404f5ab16c21dcd7c2b0b5d2dcda00bc2e471823453647c057cb5c3103851bec181e30bf05c09c97d07a073a14d530bbf1223a0497b1950400587b52206da0d99401ef6282b01898307bc0c1015bf0054e49e21026b4c6dc856a2a01442b78ec38a03bcc3098007f167448d359918904bb54012c0370c506800556601685749d76b806e0c749a072e1b8a000555deb785bb97d1b00e643b87805fa96c4c00704a30c04c22c362409715e1bc06c86940403403e424815c8de800247d7c24807182182b02984fa8c00de2f424c0529848ea06c64490d01c45e81a01bf0ff1040ad10faf40218ba93508154f2f181bf0301ac0d10d314a02bcaf17203712041a016923742009e54d838245c0d22e031a076c801839665d001c958b2606bc098fd01fc580680078afa03805a4d34580396b44a8015d486f1802bae245c0d0852a5205b2189c10302174c8804d2c055803197781e04d04fdec01f05761a003fa477840a9c35bb201aaad55802d14404d8527a4d53c07096106c024cb4ccf00495c05d80df1e27ac0b610800c02641c63f01e855a1d016ca070f005cd39308033a829d0031b0a49280162377480bb0c024005887d8d20a7f47268817c18d3602aa428b5e041a82d8c00752511405688ee58424c14426e04a47757102104dc51015a81c6282ab8e89e21222a610702da32a6104332ae3142ba4b795c04888ecb813032381e8051ab008c02155805a00f09797202ef1a47d011824329801c46d43031a48a1a0016f51c08016814c3b40b143729005104597600092a30001579913a0009ca83f8008ca744e02fd0e81704d12741342bcc4e8d8350c734c10a86298a585750de1400a109b2a604388d03700193b4df04e8a0d524088d0f96205d818424005b4d68481431a929800213f0de00b49f417192229ce901231ef0dc06c50824a010c4c9df088e4b47800e0a3c00401493985c02d08f0ed02c516c1a003fa6f0042b101211c00ea94cec0abc19423011f13655c03f4f5aee01f230ddc012f40aa8004e9b0694619d2e9380518444e402a31c857053802d4f02490bbb52026a900ac006d306d784631856a80960cd07015482cc310aaa08806881498769820ec6bba012bc525a1003d3e6ad8061a4321024491b144139c7f84d
private def patch55 := 0x261f42cc09243ec09142e4a88681fd2c61ac0d05b704c0910034b60b580b754823919018825f5f580a014ef516f038b3d32a81f489a8d030ed1989e143ec0e6300a27d65284852b1adc6a70cdd9a06b8cf8a700b61778c063b8c01ac0385ed9f00456ef02e03f153c2e092a065bb409bdcb21418501b1b1038932924802dbc84ac0c91a90080422e2982018e58148009f171be40f4d3ca9a0256ec96014650c80880bdbc81cc295cd6d9008bc13086012a42d6a80b1bb540c05d0155f006f6b05640b785e4588184a6c8b80b69aa83c1316d71ca00ae6f2d8821689148c07a5a7b70078a9d0910be11eee084d63765880af82ad3e07c402dba09bf7261d85a0aed300260928d22063cc1497039143cce048caa29bc25c547ce20518d30c203c1492518a0e0213140d6d5c9da0016dd95a03ce0b8d701dd0b371c0f091904a05662568702bd4c90981f21cc1d4052d5b49017fc3acf703f726c64057fac55600e5d2c0f213ced60f602d44530c08798bab100541bb05402b4c9db20bd2090b1013f32139001cdba826007e5aaad0398090db0877b5c4400de51c9e61372d3cb90206626b401720049202ddc1a39c076c3a94f03d42621d01e911f2840c4d5517404347c65603cd1627784f7b1354c094c1c4ea022c76a7d0aa35e60f84b5a529080a60c9c70018e3d69f0802610d58185a2a6502f2447912077a3c48c0a2b6261f8051b0a62804bda084805a298986006f5031204f5af256c418da205e1758394cd01d562c6005d591b10c0bc113316471830d3f02c01c11100bd32b0dc05299806212c427a81021e5f45781cd93e1180e2ca401e03aaac98e02215d416008a06a9e0031d533a02148c3904030e43a8600e2afc1d80995412cc1234bf913025f5745901c680c0380d40bb21206f6328c9325f4deba007730f1582df06c91622d053e5202d14ba56812525665422c58511c045a991970ab84ea0801b093d2b40bc41538e005a25e6800eb16b3180bd2f31cc0be825b6e069c5a8aa00696023e04912f80b42894e33e8011abf09601ef510b600d8add03407fc4c46213507ddfd019459081012aa8a37c0d5086122249091d7700275ca76051c2635442c38e912416a62f01a0ae141e12013427a034236d55ab615de66d3200615ca208010ae1270016d4c302053447dc3034a07e3e00caabf22009f0cd350017ab6819007d3750a00082da0cc0ce414168054a8c8080a8a47a5c80952cb0882b7cf1916303eab538002641ef4018113f4500bd8de82816660acab0abb354a3004a1f27c42b54e11ae00d25ee1801f34f27685950bd02826a06842605a05d92a01e64b09b811e05b7780c506e0f802ba5c5fb00df5621480f0a2955c07ed15a8015be5ec7f02ad2aaa280f31b16cc02651834002ae3d60701f0452a2016e95d2e409211613003cc415dd01c34ea1580f09b26780934e8a56148c8586301e64a20f80892850580a6c38ab2059a52807087b316ed84e3a353e028790b96601dc6f9b902db1880a816c01b2a8091010b3005c00741c00b522af681561661f806392d04e05006a84502463c251847ea6923809d0d90e2058e2e83701f01d4d0814d00744c070d1098203e2818ca019647c3780518c878c009847bd001b898815007c05af410b024c1442538db314418e7c97101c244e2a80b624118047f1010b8156e02c4c09f4294ba04391bb65803ad2a84e031a6457b00ab4628204cda2307c033508a56017a9284300c34745f80e584a66404911c050050a068d9
private def patch59 := 0x1b77bca000599acc6c2dfd5c4040576e8520003d1ff948203abc0e42c404cd9e04eae896c0272708dd011929cab006cdc140a01ace95e602cf3b95e813f281a800399aaca0020cfc05202f570e30823a817404002df705408bc6ac3c02263517302000f08102fbd0d3622750bb8e9000c728f08087bde1000ff435c0200b44570d03d55666200142e0a504bfcdf52a025ae6db10c2b4380300d7bca0000695e58121458eacc1006e73ed60612a1a1bc09f8d8d8007d4a2882107a5c54401cf8099400ed93cb1015602a6c70c5d1d01901dea994e08825d8064019a98ec10c3e33a5502039ac61c11142f25017da998c013c84ea9e81ffa3437830450d08407707ddd400ac6f0e6002ebb93e02d5d789f60184db5cc0446018150039108bbc0ce0074de017e6b2d701fb7241f805832e85410e037004007040ee60b564f2d680f829998004f8b05a60832448e40b8655a1b82150540e00c058b15834d2196ae01b261f00090ab790080f1913a02151c71e7e10776a8e0001c39e1e40599933da074c9d84f01b26f47f8434b9925403cdc916e07aa7e4d809cc6ee18820889206400a07259c1456c75890109696c685a126760828c598a7217fe3601302a33272e0149b1c31403d5b71a403f6d345809fe5fad501f28e02f44cd5302bc1558c1c440af35b62401f28cf04406e1a594c04aaa31ea03aa3546f80d2b3744428b159ba2517e272a803b90e49a001eb4b4044a40c0c7a067c80975000e3454280bbb3d0e04a597112805603ca3703a42807101c603b5a80db50310806547259b09ab578e20493a139380e90a884c05c00f618028626b1b00a6aab7900648bacd602acb7d9d03a011278008a863a242a1d5da100512aa92e0a854dacb85d283a28803597fab4221cb4da401d037f1f01cc8ad0c00ab4bbbf20364c200c03762f83801c21441442b253a9d805e242dd4036b2787c810a87c91c2bdc98b7600c6c3cbc01c259a9d80b28879902d5ca8a0e068c42156037e0c05b81798bc7240a254f82a16fc2f004023d5880f04d41029380564d9c68050a04a0d03770f800854981a8040d00d10f204c027a1302aa06af5018f1da0780d38879b604701c21c02fa3b08588b42ce4140d74500e846a41fcd902bb4368e014ea2249c08d54b80202b0a5d6600d15c40e04ddabc0d801d16f82406863085a017f458e1859f0862a00bf4baa20066249c5d016536702016a1b04a00bb01baf0066e240ad028514ae8007926867006415910e04aa9886b00b8512b4018013c42440196415000344ee2801bb4b8ae80ef2961140c84810ce104c9759b088125312809a8bf89003c95e83810caa1d5001610c50e01870133b00241392d801584ee18031c00e340148a071d00c048d0ac05520917e02933f81080f90c579c0c380c0e005dc0b90802d130e1e893a20a17003814f03615147c03309b3162f781192340c04948eba30149c8346d02b82b86180468748180631350d812a895d0302d21e85109649072f80b4c8a8100050a107e08d04d47900d521a4e82b342f1a800f2759ac00ed444b1816a0cb08000213f0020552534b00a1f3e271805ea731900a2cc295003769083409a34941b854b17521c206d3891e05046588802990b8938006a404c40a683323000909b852029504e9081311155082754fba2c01e69842001ae45659095f8670d006610e1e60546208e509c52f0c080022631400970d8020014c7c17219e73d67c008380e7680ad437848138a0b5af013a4940b80772530c82970bb99a144a6a0eb009d42698814b8f001001e52780a03ca7c844
private def patch63 := 0x144fe8fe032e4934105be34d0cc05e14d59e0774c483a048c18436022096c6980c9dafa7001265eb1910371d3920567b596e02529ddb4c0684d8c87046f244830a3817313c05710b5dc1542a767e03dc5a80b08493ec2840741ec0bc04ccd35fc0b3f6b600817734d6440c7cded2a042eea95203cd4e2d0822c0e653c0619ec93a00b6ce65b047803409808d3a36e4090cfc59803269a2c5045a2b0770190b5a16c0c6cbed2818ae5d81b0a677460884df16bbc4032dea0e20714bfc251a7c0636b00ed39758411305022c075eae4ff0c1943248019633e0340f20d63e007f271d90020a74e0280e79e5b24061ddc81e0262ef896021d6a2e081ceac52bc2fb92a08a17822321001907428600eaa15acc01b5dc19a1002ed0ec01f0694e785c128c5fc50a0c78f205b461e8a024e3f14e014586aadc3050e680817447a5d20c1e2ec490069aa89f40839c212003bae286900805ed1f813b3611540760ed55618186544b02a05e4dc01c805483442345a5ba020ccc5ea09375712c02108411b408a9b4160070ca1ce000af333618163b233600855b21920576c7cf8016e4b13d81958f990c058dbc9d6139cca5ae084003768809336553c0409b5a7e08142dc1403b2192db09e682c6380205bc20807a076ca80a066b63984a437330c0854ea4fe07a47380808456f64581f396a10c0365b899a26d49f82013f60123e010095ba400aa12e3f0049ec7514009723359855f2c15b8253da6a4000a8db07b01946b22101d498d42c0ed8d501206da7256d03d017e6404b1350058085988a4a05ee9b57403214d893007eb453fc04756c3c806961e9d90a8f586a50579a9b3900a7832c9400401e29e0324318e585c508c5d00c543dc0010de57e8902f54f28e84393085e80b111e34a06fe6f4950ba710e620daf100614478d3b3d4060c9d453018f40f1c05c695f19c2c09368aa0312c682702783d2fb01c29493140aa10fb6414bcb5c0a12a9328fa81be1602d020999381e03f4bbcc402e14b48605c59230280af137a480706210f70b8b2120f001a0479f007e57881a1510a94d800de3d31f85a89ca1182d38e686c02d8a01d40345202b2082830f2cc0a95470bc067005d8203620169601bf80526449294ba6636ec41c5702e02c6dc013e82584c0ce486a98057e964cb12a54de6500322a26b40b41290f001e0bf86e01362fd2084162fa3302dbc0192206c43acac03231a8b8813327a46c25116d22a0376b38d6010f5ea1084bdae619404f8f2c3202f6316490ae046001812b29b1580cc04a29a021ca61930a0f55e6200ffa994ac04bd74128367e0b129029a260eb815680277800296329a167e2e916026a374e30176a062c80d782806c02cc05e4601f55740f817289869002b848c9e01900a24e007c55eb2012c9497a407e11a34613b4a7512135009e1180d427a5bc0d088189e169e050040028548b501749d13b425556612405f65e123022e50a5e814da3930c021d1a3b416843040202f53a40b00a22cc02c0cf05b0fc02ec97d90009a59a6300ba1ac80c2b010b05c02164a62c02f52aa95840d8ef8e40a1894b7414689312e01995525c914a9f24c40cb81395c05fc65c3e032c19029009ca695e40be81da82052c7a52411f32b4f3818f8f808c03c55e88e06364204402b50d4c680ed26f4040c009a17a00360e22c024247a7401412230ac060d4d8b013ca73dac13141320281519f1170002472c3801648f1980ac8026ad80812a318c01241443e05f241051229b0c2c000c68318040978f91fc1186a0d0109b512ef600d9a6a1dc071132020127e9990500704c09c046f00d81807812a012033c8a5431ada2420484c7a0f5a42b50009d605a440c9c00d147cab007227c294651c4e3de129e489df00ec256f3006ca781c429f8dd8c203b2109c801c34725d88762750c408510d87800f2699c0026e09cb280048a37c009f4d28b602ca9349c0ac70d41f00d1a044ac094c5cac600ea9a414122639c72015b8062a80b000e02002924d1bf00573d4bf8496a531480adc3d088124892477022407cbd80df8496b0221d219a204ae1b94608aa43c92015389d01408dc5eaa8014491c73023a35e1c80c80b36a023991799663726594e
private def patch67 := 0xe28a430200b09c7adc02a0ff01f00bb7fe5282062aa38410405743e05906e2d0048c1bc230145bbc2084e859386c04cedc9dd00bb786d68081800c941049469b4000ed5e5500a97b6ad85e6aee1c40535e929e0298f98bf047b1a66681922b48c40665f1816153ae94b5047013c86822b81a5d806a9ec95207f66e9e00c1a4b2730a0229200811ec0981a08c85f0100c114dc4a02339023b02c3ce2d2e073607a6a044b3866680f43c90880004abe16178616a4203b83c308061891a6340fe52029808cc36c62043e3866684ebbb9394079dabbea029038b01014c7960101f99f862031784f0c806545628503a305f228609a291d04179e593e07b89a91503456327805f3a71244066c4dde805c6cad7d016e3af6c80773856d82ae1554660488c2a0b029d0275e05a72f94280a1d813d801c2ec8db030b3353801b92cd454007cf05a2086a40c9c020b71e42802e186b7c0e04dbc1805949364b03c8248f0020e13046867b16449402dee293e01706aae1015a9dd9e008a4edd461560d4445039634ef58986b0045000b5d28100122e5cff03fd2e491020c93c2342add9a9d82546d08c40c1e21822821287a1a0292da02c014ea8b66409f96e85404bfb794500f98ed8f80618c0808041a0901b8197adc2dc088cf3d0a03f2da82601ac2eb570475b8906810304501a22b8d9d2a040b1002a05e79e92340c296ca14031cdc849025b67e4a00b42de8482ed50c0a40362d7cef025126546002bb5f5500e34f12f204c4c9d0e01594e52d80082d289407f8fdcda027adb00b0be11727f85c1a2d3f029699806a072c87cbb02416645901bb0c676c0f8897092077674c0d01f367e7280abb630744ac548b74048ec8cdd00026ce540037842abc0ea0ce1fa15e2a21591b5047e818575ac1164097d8700007844e01c00de4013684633374b80d0ccfb4a0358cd04c082e2794980373344980e78a4a101646621cc02f65480b01891067e027f15db660114d18701b2f4be3104c72f95c42a440748806e658d4d037b2e49680bdb2e0c00b00a642814ee21248020061c2380943203f804c97aaf206069d096014a6504b851f9db8802b295289c273c3f89202985647180641719c803fd65b6800f8ab5dc0087600aa0104af6098281d729d6107ec58f80923572da851d2d72c80d08f11ac06ba6f08a03900945409ca8490e808e9043e615529a543026c5607500f88ca94009d4ae41a066c14d8f02e94b62d885ca1e89442918982e030882a1709eb5c825012729d4800dd8239a4056a6f5b80b6f2520681bc8c316c018d860340536a0cad0a3d5309381bc87302c0761681c802d6a55a00b323962c880f3050602af919a4c16e41903c0b5b1b673011ea3f67020b58081e02aebbc7513532a80c01ae87138006617106802f4821ff08a056ab981652410542a89239ea02bab882a0a474bea3012e2445680d504b00400e2a09a40281178f285a38bf10043e96c84600a6b707b023a3fcca01a100d14420e53ab32020a91dbc08813dafe81719e02040a1889b840078b501703370ce2a81911350682ad9060be06582fc8208c457e6288938938b00c64359be06522302b00195862988eda900100b08f38dc1648208770b0e1d46501599f216803e138ac400b223227001456a3b05261b16000b98a01c410de9896e030919e1600a3a991200bb0681d00260246082a16194e4800129a204489d1717a0178a588100c121f0181790412080bbc6007a15bc120e300d600d0380b504c7d80a3cc81f60564638240add21c02817483b24c00d8e038e05d202c1b023934ca700c716371008051297022de621b802543cc4e81391b12f026b52409a041c8600e01b34840581251095a82b2c1f0fa223299c160aa70228501129fd1e005a4fdab6050663c8500a94c65f95269db04009dcb39ea055c3e0b802bd1d80b81608bb1b00588b136c04a8698e5026f0eca700e721f2c407e5098460550278db0165324cb902ea64024022cffaca01be80155027f2a44c853c9023d80a6c5593a032c818eb02a80900d00dba1705403ed171c40394331960a9d15431093815e12c0004f7ab602aa878d201f03ba6000ac8726ec0259238a604226bcdf
private def patch71 := 0x11152c8ae057adf99e12747980581aba64968002d9f4ec075ec609503eb452ec80c22c8ac030e518204205c6e70f03336d8430a438b40a82df98c28c0014dda2d08c67cc8a822521b16c0799d4b36076e4aa590c5d180b502328ea50c0605c93bc071ac8c3801395fb4481d70d99541148d912a07c6791dd1c5519c9b81e80e58b00ad97445400c83231002a836d5b801e989bfc0c48885461122f640e03fa4ae81021d9ca1f40c4915cba0808920a20c3324ca78031bc93102ff9280fa0446de57109977665e013b3585fc02f586ca82874538d202195952b816536307c01912cd7006e6bb4bb04362c05f00e507dba01030efa18114a93eb903036469801429e3a602f0c5b4080520d196f0c02346ab006c21ab10102cff820270ab545c02e667c7181b31a58c40ec949974066cb6177012975072059331b2640e2945abe0284e454e12b669087911738407801d1d49b4072e9856500bd5f520821901b0940e141cc46085a0b435136b43aeb020d9392442adccdcf8081e4b4f704221c43d8176038a00105412a12275a90122014721f6800f5086b0c0fa4cf23c012cda9820b804b8aa820e09e08c0385c79900032e445f02534053701c68d07c00345c317407028e95d04032642b0a0210e2502eed1307e0434d58c50381246f4045ea3ba240fc420a4e272a910e4016956b1a851fae572003e49e56c03c4d48d502003a93e05219ce9a00f4cc691e07c84e850039a1fed101313174280d28da39c0338c659003e500c3c00dd3314980f706806807626e07c02df2f312017d03e8c02525014d60080c69930313534590174aba0e80db83d35e01b8bcdbc183569c1d81a786d73c28598420c00c28a25901eb6480a8180a9819c0f0c2602c1192c815102474c2f281dc80a2b00174ed4da067a2e1cf038d3543f81c30db5600790844e0057c5861513633dc6b0153ac1154aa7d362e806cc6e0bf01516305f800fb2807c02597eaa2043471e22036d3106081c60733782e506402e07103a8c3037f09a8981252d4230049d8c02a03f8b9cbc03601c8a2816d21f5880e206a094433ac002e09cd0f12c09209ca80406ad7c82205b08455e0b312b6ad005491198c00a98397605669c8b603473682185b980f3084a114c07e2202c101402a84f84004cf2e62bc066d709a81306bc051036525c130177071704004d7f14801e2bb4e903323684b018f9d817424f97594410243925802f0420550128a9e0f80b145cb96134a985ae0a4e4f689853f16a75807407445c014ea698c1a1053c71809c93a8e80d541693a047e9913d01c058e08019c90c338048d6e09c068e3d80a031426e9301848ca56c08954a8480316af8b600683db03010ea921b80d0c1b07006405981b03150d49981998943080cf84504a059480c7f0243340e00497ab04240ba4c522403b6a8415022a450b4019b84d1cc0c9095030041aa240c00e04e6c1019a82200008dd2f9a004e890823008331d07098495e0d821f122b5a25f82452911a4083090181072444202530312019a326230246390c0902aa635f009c41f37800aead47c00c05682381830283b402002c44c059c2c14e02fc07a7500991f66f0064d448d206120e86502d53082d80d7a3455c07d84cbc402745a5f001ed4927981750d134006a8e7b4604468f8040a550bed4851f9d34f0441d0b31e03f68a50409d544e95013c1e02a80b6c521ca0230725bc08265240d047b25c48066c12f05e05007443402d90a66401491a91b801f8e4b72059446c6b02da16c30811d94d5dc28b47c330058c1a4ec08c63e8ca00aba612942994a828402ec9688902d612a06815c1122e007b504a0610089e4610207036d804441577642848f2a1e041486c0f02d10da04805ea701802904f3122005411df301d0272d3014e9631e001d86ebd4055036cea323121cbd0d3b1952c0077d130e404c86f01701554a81880f41935a808d4f506404407c4940a0940441853d9583802ab8681421476724b601394905a80cb237138099cb19e004e84ecf401634129488af9f650803ac26bae052c070e609ee3fe27803ca5117c031115a0803608508708d0380bf812896a3700a8c04888022c8fc48011c42289013e93d0740405121de141274891
private def patch75 := 0x4990e015823d0954e40790f65ec0544ace8001c014b8c0207a5b58c0659f29ac05a4dd57c01277c68f80ff156c101075410fe08789101204890d00000203b87000ec186078069ccc1610b48666b0011d37d734102937a5007c4b387f02c76e0ba06209c94e40a84ddd920746b0d8b04473ea5c0548264a6c0ec97d82c2520e551304104bc6f8081b2b97c05f9eb92414d8e39520b9f5d2898147b765d028f5da8460212bfe79037e0b7398106b7d6c02e657e8a6053ee483c0374528ee04f734883410691c8a622f2edd2e02bf6fc1001d2ae00901150a00a0039ec8e2f045d0762a848e848bfc0731d59d017b693944030a6960705b522484c0a0dc1886075eaec2b0c4721a3a85df92a81c00cc795ee027c4ceeb036c4e4e401530d3ad42821cc01225205daa80b6d25922020d1c80c40a35b608206565026702d2620c4061d87e0b007cda1b7623e888299009775621805d2bd9b40f352590a0748535ee00223976301692ca7342fe8852b803e684e9302c31154804740c8b6c0fdcb9a3e06e08a1b8004973628819b2c05041008c31002768659a309b07024600b038d0a00efcce3120196e58160a8269820048eb814440ba52742000acae658038850e0a0100b6233c0f2cbe2ca07982499803d3266b58189a237ec0ab46750017ba2e96b03cc3a47c11023474d80e44c5b7202aed6d5300eb70631806f8aeb202fac2a27017b46fc8903851fef28446b555ac03bc4f584051ac9896023b5e6d580392419f409a830d1607840fd8003d41cc9f812f3005ac08dd9f85806ce34def03d42c2130407b6908c02fdb112807806301f0bbe2b87081b9a4007c26f8eb4e0256e8f9e902636186581403050606f48190be065e671c9000d0d752809532e4e4095183944152ebb42503c71c607856521776825050f4a806ec7ec8a03be1a82600c1b234302ed08f8380130cf492027305726008f98c9cc03359b85a05f49890603144b25b0138acb36402b9980b231e0b31b803872d64600892eb5d80df849a5e00443fa7d00ef64c27015f296290089c5e49a27381144e18a764c04818ea2c2e4087828ca01562a689701ff5e61380b33073680a255793203d8bd01900312bd34001418598009955f90a26246298700b742f160090b0f0c40b893082203e0889f1001b5e49b81b70a83e002897aa46066678c8c005f61c4505be0cb0c400d97f1f0026c9d9d7136c26c0a80f827467800f565aea16d61b4d401f35a6458152273280058cc1c7602beb88f503502bc4985b38d51a809f495bea015e50e4f036719609801a2cf5402d24af8ec056096020035b10649843da8e69009fcc1b9814b6a249b02604c29105ab84826401e57590203d0ac0ce08f15ce0b09a08853e805556e01e03045222c1a774e634016022f0780ab91f838000caad5d024351220019516115c010d51ac6020a7edf400b5500c2819f01f1b00cac9585e105eb4c7809980351380a586b8bc2c5472a0612d474ded018c5288a849f13d8682908fbaee24be7bd6402224ea35850f8c97bc004d61836101a47622031e0ae538027ab333c0c4c5818a0260a90c6098f4d09e80be1c8758063d3924e063226c6102e33164b80842ac1c42b8095224049a900850b110824a050f25901c054d4a13c046e00dcc01434f882815f93349c0c1c1103404bc63d6b02324625d012a0df68828f5109421008a4ca702ae3046e815b99c0240308fab5805ac36cd9028a39837016b81333c24a8f732c043060d7600b54dc6801209ef2c421313d8fa24b40917d09cf47a2d01648a629809ace012621229acbc00a848496004ba7317c000d3a05c024285d5101f243a4184b2a5606005f86339e032a9082f0031106f480b624a06c08c4f10ae034e888cd01881f2dd004425232409705d292007a9783811a245235814e9080800a3c5d9c6248a6b49a022c32684005e8ab750073cfd99622da6d56a18a846a7701261a405c091c39a9e14546c8ba01a705ed601128525a408d0da086042c71c910a30124ac08152303a005e8c92dc047c58cf2
private def patch79 := 0x190a50c7c03574e32601cf07aa1411b016ac0002af319600ca7a0c1001bb8d8442fe05b44c148ee996114792404d0211a4a3ec07fd58d3e0790a0da204093f0d282391072c86ae5c91960298f843a02c61ef6804853c15b44208f7dea046c2a6f403e92090a85a13470380b3136ce4081e960ab12dd6f03e00edbb54140edd651c6071458e5103f6432ba823187122c0f655286608746091b0ad962ee1822f88c13810f43a2ae038cbc65a007e31b7882188d455c09fda8b18210078edf042e2769c0467b278f40768cfdaa08784150018a255b4a0959b3a5ec1060d0a48258ed880801ff73a4482128b455c0868565b007246ce0c02fc67c2e8075bb521402bdd4222002ed91d7092f706c2821c9011a41024073181658c48c0090e3c76500aba68a6410a8a60b014dca5a4201876ecb800a13a50382935bb012000cea49904160d6a00909b8403450b85212a067a9e5c9042f0943b85723340640f20e7b04130e69ac102fc50af900833805584b6ce64c0073c995140c211684e01ef9b151c2969b08f224dad6844040431c2e80e6149ae02e3d420dc0762928a909b65d709016b9459b42085b32f80342dfc600b815203881cc26d2380c5d4a33a019ee346400406c8b901c90117c009e0ea4d805bcbc52c01f86cc210050b861482f9cd00821448252a509714374381ff0353500bed293bc114edfc740151690b9809bb742640ad0b74ba050ec78de00c66ec2c01f60de2d42b85788e00694a5c840892692b1805baca86c214c06574010adb44b00f76d02c81d09246042f10c888e02fed5832003f5cafa00ed1b79d406b5a606c05f2b181200b26ba4701e310936424747053e047ac44d40a740953109c21fe07420700ad4613dccac5901454e316814f2e81280b90ccc04003eb55e513b323e6900433374406e84a89a403840ca82038b0eab28012821a542be143976149a4325003603e850813d1568bc0c40ba37416b463134026d55e98007ea7d7fc0d54c8a5a07224981002dd4fa57811c2dc2f801798a21012d6b816902045dc5501cb0150bc2e14561c0167c7aca508875c0bc88072048e4614d8d8ec22085d65b02d34e62400d32fc17806597f03a06b466c2d0aa3480b281b414b008099406c3e2318bc096022433f07008d2fb2f42d4cc4890146ca9cff029a28ef281a09a40c40c3cfe12c054e9d41501e23cefe00689649244c64f50ae14709bd5f02245720105a615e1d0028d62aba152c701af029b4e21980912f01100b651a8d816a248c93028f4e23b84d208a8fc2c70baa2e02b6b50e502ef4220185a78d12f80d30890fa0512715a302160ab0f8053a6471c018d60290306642a48084f4d6dd012aa7b2c0299511ac405a2858580ac10d6d9814f09e72c655950a802136b58990265350d7844927d6340bd4d09ca05220d5cc029146a2601671f110801452fb40031c092220040498d7018f10123c69e11a94a035896d56020b4e25981599225d82a442d35c0454465d803132221f841e198810043159022055e4e96500605487980df94c7b823554822a02ac721d7007d408e4805e1a07d8246121b0e045e9441b00ae0130f818280630807acf132015f049c2b00b55500580e897573026dc683e4048e894bd02154885c802da9137c0a60ec10804169444f02424047e80f52403a828c51902401faa44350ae801a6c0c7da90038c9e8f686205dc3340501a1274eb816489445c02b8b4bd605c04600c004f5223981370656284021480ae03008795e02c42c432017702917c0ba85688004767f4e901164c875004a8b47ec0b586a8e610dca0c29126c33485002623c54805551228a152266c0f02d809a07011b1f82500984b2a5812f093c5b0aa02b20400529df6400770d3acc03029242508693debf81041f82900ad8480fc012e98816018847a0f013d17f16805a52280601c024dda029724e34048523d36c0ab41e93604ce2f136029425c2d012c9a512c0544fca7a039c8349d023236c5681460313a001bc78b9805124945f08d848e36004909874000a8a1b72004e9285701ae3ee6f002e23b3182a70010f011b6141cb
private def patch83 := 0x75ec80dd005b0079885edafd10c47953eda40798c286403c361a50063a1bb0502d8d74bc2078846a5d044e44e3d05922b290449e4f35ac08509b81501c75d9468e339ad03810f1188e805f4e088e087e7dc4581c12ff5780348c8e1601649c2d6046a2e222023a8503640679ed0cc06e690e3103cd37f0981b02fa6400ae8ad5960734a8db6039e5c49f80baa9bacc0c7033d6008668782802e80856200c980fc2411bc2793218e01507b026258b35020da4b104007dc7bb20538226d603d92050d01d7aaa5782065b641805fa9de4c04611f82084f83b533c07ccf15a42580df83c015d41f6b85db08a8c809e1c19dc289c2c0dd00337922c01b33071dc289d6d496082c0d19e133a09b4081fe2323400739d021206f2b412d035b57ec484333c00784f4488bd40854578e9006b1f57801cf2af2904325c52f0086637cc91a16680dc0096024ba40365a73d0001eeb42003105a2cc017f80ca0401759e3f4171c5ba0200273a36400adb9a2800d7129b840004de971002273a5d011db6f12430902794218101214408b17227f85a12b653c0e388b3fe13489a678023f6ac87020704b4340401ca0ec0344d11a0006d2dd6405d79ee58c0e611629807fc57c0408a22f35f0026b823902739b801c076e8889301e76969882030550f823ddbf0d204ee5be79013e6b4a301509e091c0c44eb40c10e0bd5ff001f6e06b8888b564f80d354e0420044dd0080b974007b01e397f2e44ef4ab21c0616af07700ac6a08c0055b4b4900e38e8a3c028ac6d8703423d0ce8012b5a2b8439d962be046ac6c8b0973646a801b3a1340462b1a90d8079e0241813404b45c015a0d18f80dc04134606967c54802425f468819b23e3c02c913404001fcc356008b867a0080bfb2c0942d90adad201e83ee8800e46644c00fa30d0580e3451a58075a07862135a3f83b018fa53204079d533680410bc8f702e251a4681ce8d02c40e943e0f4063e92c710b42086d5088592c9cc0a3911384067a0bda7014b6168080192408a00c35278d61712428a30b1547435055d2901340cacf81ee46bc4952d03631b29c01310208b8034972aba0324bf48902ec410a6051da476d82648ffc340406931c90a3b59021013a2a12b00dd85311e064a7c07d006202935018a1f1378091d45a62062081400036e0ba3801b18f31902954debba06cc3401101753870f81b40251a806e529b7815c6840ee0059584aa08632ec1e80ba4e823a00dca21a0032031a5901a68262b824704e48a46660511519c452a99811b8df8102008bbc6200e4a617b03282e22804972d517c04609cc600172ae92801e64ceaf89799cd2280a38e7aea06504fc8c024d4de55803428e5e408d4c1bae118ca954a00e923d19041b2bf4380978c0382014aac53008c25a6248478ad00180cf43b86e13f687597025e3e6bc816e9e717c6c901f1fa04bc76d89015d57e0780b52237002aa1021ce030caacaf03330442b818a1272e80378cdc120318aa854016c5584b04442c2058021541ab6035618e1102a4098cf010b2700640a400f35205906c0d4019442ccf818b0b80580c1c8d822028aa4ce30b1119a1205511db344027958850140c83964027a356ab016015e49400f54027605d62891302a3246b2045620f6dc03d938262127e3d6020aec1be65817413c09409dccfa7201a09dd1402953a60b80d615d7380b98299a4150a7880601c348080812793d6000b7c1119605821ed1c01614849a0408189774247d4006013ce2a5ca02df0a44680d2a5b15c04692f1e804de4f94a09894bc1608292752ec0b047218c058a47810015e09ef2014d96f224092c19308052a60c2f01cc47401811980c644038d2322c04a07489900854d60785111cf3a801312c9680146899340a782ec4100e721024c07910489800ba8c51001da41a05847924b1f4603491b90240a7bc2402171b6b880e70de6600250f1ad02544190450a2f33c6684c02201800a505a0d2030c32da7
private def patch87 := 0x1a53316800569e1b64139cf8ce2032b4853f021328120c0e117137805e079ab30c7e29c4f02071298240635f09ce050ceb8c104353b0a60159809b74042cb2e18089c3057a028f74a4785103c30cc072de41d8082c9a01402a9654f98166b8a14c2415f00d2158adecfa015a7aa3f063606d16410e4e49ee034e2bf0001d517b7c85daad52180e118310c0312ee919090539f76814d2c092c0f4d44256059cde44a03220e34f061a92b5540439e686628726e08402a86e87201dda316c451481614e0842768ba12a7634e682288b608004fdb0bd2005ef109d005a4f755811f20ba982161cfad2183c5513b007c6e4e581c22dc12c30e83c9fe5130d2209019c465578181a3790010fc02986031eea474041d37e04014db4553c2581bdb06067629269043513a6202149053900191c130e04d0dcc280a5f313530184ac06e00230d75a2026e852b302b65baed0001ba42a80e1cbfc0026ca921be08076ecc28185b141fc0c558611c032e99a8202a70554d01e996963406a1c502607e2720c102eb2133a02100920c02fd47daa8074e9b80e00fb728498105925acc0d5d6390047d06312303f236a3801e01be5980e893388a071a9dcc809896de9081e19a05c021b052da8054ea59f803370851f01671389a8272c2fd7607ec2f51d00132b16082058910900c956c106076207db801656f01e01fa1491600e8d18922022cda11400bb6e47305dc19352409c58ca16170295c59014e4573b01c499a6506fac0919e13b2d4c04129055eda8169aea29408d9951b6076063d220be00dc6d01e797a0bc4fa42e8bc02bad743102af5f43d8102b3134c0f382521a0178d54ea018e5a8f10028b553900d013d04617864bc130b15326f28da08a77980b48d8c101282a3e1903ba2006585da8744102b5d4ba6401fe61e800a503212281b797b5802c0c6bc0600266967b02fa4fe77890a30e1e8033d78b480470a4db811215070801c816e37821d5703721202c89130b8536021014bacd0f0083116c1407165947b030f3f4b5808ea8a7dc0b554a07a04783964a02cb50a7780eda657ac0e785d0be04eeae4f50b57100c18051b2913400a12cc38065a7e11c038b18a7380cfb0e03003f56ab1a159039dfd029555a2081112a35b4063940ba8156275dc402835623880e49b88cc08d916ba8070e1109a037922a4c81b90004040b0118aac121c42e6203810f42c8ca730023c0c350c1660342bcc1801d65ca2200efaa658826ed4bb180294bf81001d55ba5480022f04700dcc12956167c6c8720af34640381b30fd2842c8c22af005ea4d5950a261e910812f9657dc49a8aebe0018ab90e703620aa3000e229f5182d602598203f6861c401f42970b006fae91f4292c17c1816224f540031e35222806e2e415805054430802764e23400ca59a7f0099ad814425d953a6201a0a716e02460e2ff819695b0a00cdc109d205109503500705b423806c2d410409449a3ba16220413c032f2084a819e89600027490b35c03e0a5c3002374ee0004bbab70dc08894002a04241760001633dcee017816641c0c70920ec04ca94407095b4faa400b52a232447a51a2c600ce6160b121245ca501900550f8084934930019ea253400fe2ff00004cab10f00b44ca96213bc291f10b0916405017794504c0c10610de05946589412ef1d06a00609f96ec0b4cbe05c00d648a080283310a1841fa525880bcc0a10e23e892872004c5241d857587704c096810b2002ac6f9ac028638229010fa2308009d0a3a8814148a06a024d37a88806b27b07822acbbba611563fdeb00704c27a00d3a3935005380f3ca313698cce029a2566f85059c14d808c4f019014b665cf30ac90b20c00268b47a40b0c120f202a48892309fe4222b0438a3b49040613094c154645884010a3b6be01398904e047311107802f48fc5700644be3a015c05402405b91e8e603fe3258d0272162940061a4436803a52a012038c6b95102ad1420b89578741140a1017a0c20f695031020c3c229007a1a262c0830ea8f4115a535b0
private def patch91 := 0x2314fa50903451455d80024010503144e7a8c06ec3129c044544e74819bb7020428dd42d6a00bafe0980c6837a36010d1fcb900cc95546a02727befd00ac2af8c0110bcc2540fa91eb6a16fa942280b901fb3a0054beb21431d0940d008168019c03ac5f4588085bd248c10d0a5b240130f610a0ba160202003c3e207009f40fdc204b421ee80a465db290163b8203411749989228c23f82f00625b9470dd0a9563820cdeb04008806cc6e13372cb40045fb956d011883080a1644cd103037260c50051fba103010e4bd1cc0458e804802112216f8106b984200f31421d601dcf103403a03aefe0985b0462010b409ab201829cead044227c0080513c10140e1c1248c0572d8c650113738a680273bb1dc09294ecb406fca8163043b0c42c84db3913a80e94d1bc837f450d6100327540a80813a12b40c957ba12029ae48fd015f72a540052ba11a0008108d640028e70b801ea3d74f01291e5a1c0c498410e35883d28802256d06001b12b734003050fd4a11ce216d502141735a06059151f40d903ac381668b28d608d0712298502b5f2d803c5c38aa01a4e203f01766f80101b429c0f01024278da1672b202309096fc0e85c99616dcc8d5a19b015a4c1c7710aa648e68461b7d144246038d8207dc4d41e013206b5d85e81294bc0661ae11e07601558a096d69a8601ba9117202e9cfb81003c698a39032a432d780b49aaa3804bdac1c003368f65802f5596588d912a727c05c94ec440664a28d10aa137d1688fc9559e009a183948070c7111e00496a65a80f590aa000669653ae116e43699013f644a505a6a4b0c005b8bfcf60252c5166008066e8700f22da64c0d1526054063a9d81e00316863e842ab383280e90429dc16ae7053702d950e7a0168a833f40e7c36164140a3865a09774431584f60679900a20d640a11d009a80028e57641816183c8440355928e007382901303971843d00aaa3687887757f0dc16ae03579125009920809b31726843899084e06fc2d9040b940c63f80a13043e00de4af83a1078c3cf4003a39d26813f2ad2e00e141f992116cc644d0993530d901431fd7180b75182660314b6d3e036c27c5f10941209842df06d94a06a46cc2603561969a0122abc27c2dec1093e026ac008402965125400bb9fd86045c94eb3a117e6064c0b790701d0cc909294c08b95f85e12d4af95801462e520842c2f13c44ce094a5e25e48a41701a52e718811eab20840c20e2a4406a05903001f236d0405562513a062e17b094043a35e21020a452dd8072a0f8246b9c5335a06684bd0018dd0e72901102a71f02d0c8f16606286e4260a2949cb1807a1e48282c045f2da117a5363702664ea3800db2bf0b46509698c6040ea8801098c444e580f1aac14827a52330032dab009200055986c8031acd2e0082147888136c9fd26028e43665814522c1b80879142b01308a191c000d54e8881651dd0f404595c0500098b005801175288700abaa603060815b88215b61bd4800514c6ba00cfa5053405e9232d005b60993e0a741aed181471cb42c0941101b8057408d6800b553e5c80af29217c49691210215663315c01f916eee8416a983140899218d4006ca6ca502224725880f325f004042d47838058a21d290ac42f20800e51736e0091c9831205be080cc021746401013c9af3d00b507f94024668549200f95041b88ee1d05c406f9290ee04a64817302dc1481788e124a1ec08451308805ba08c490a88094aa815187f4702b105a950016c9c07c00814e43680d588e7200574e7b021402269a202353767881500423d049e0c28c2153001900024a38e0f054f12c0ac01590ca9001a89508c01e31f2c800fd1e92f0274d0487815422386701be3a29001490cb29824b11e840051c1accb11ae41e3c810c1c029826051184c03de770ba
private def patch95 := 0x3eb5da02843abef51c0609f127a040262b05035a6c02a823a96937440ada24d40052f914501993638280f1bc851004cdbec3a058abe23501bd7c2188237165354057d155d6189013da7098b7a29401c630f4182eb9642cc009efa44f006e6732e01ad317564064cf4dd6166ed110c00732eb8484b3b1c988094dd49c612c0f5c390ac258522016e01ab0001cd74d0608a65506a010b7769c01e9a1d6b409a180c4811e6cfe3109752d97800601c6ba82ec55d05c087c5a44b029a6ee44861a8d04c40c055cbe224c4e1c1102c25111f021e9460c80cf4cacb60758855c003253cb29805311ebc4102507078142e6e2be1b032a542041427ba8c30ccae84c03fa152db09bb7387101c7ac42bc097c14d8e05047be8f03f145a0f821090d47c0771cc814086c3b87f007953146816b27e8900e753c27a07f40d993040c3843381aaae91742219c7a8607e6784dc08b520d6f808e3477580ad993a6c07bc8648f02f7552e6016b3310740f850196016ecad84a01db6fa4e81e88346dc063daeae8003ce642300792f364820a8f1104af8c07afc27de6e0360b723d2e10438902b340ec4c4b081588c6c3800ac70459807134666c04090fd1e01a68d68902ad6424085e69145b02244f1d4417125d1be029e55ce6812ab3438803242cd88136cb75fe02c05c0ad05de1be4582f08dc9ce135cd883001c96ba0381e49c314000bca256607287415401295d4fc8491188a8401fcd953c175609d910a816048e896c8e492c24418e34e15f0a415d02ad5ea59842236606804e49ed3e048cb858901aa586f68119862a0007b58ca7a03c4ccccc08000e554811dac967c0f440711c15ae11a390068449320069b4e210081d86a2817146bce601236549381bf98946c0255a107006e67a48303753c610010eb09054272d702fa03a0c4cba019f29335808aaf16040aed509b8170c53ceb02a757041814e29e4942b350b3481056cc032039e0c25e00a29459bc02313fc0c23a0c2c17004b600ac09d08590380e1c2e22c073a1249503513d4408048b280fc04fd3abf210f45ba6c0acf0170204efaf82602d30f28e6066444993028651c95811425471c0d24f08fa071a194ac00de572d981a11804fc24bd7b258045ab50ab0a7656c38894211e85009d4c240a01a09e9ed01413e71805be81039004593cbc801fac44390b880de0189c28b00800d0c34ae611ba28a6d00ab2353285342b02140ce88cabc0068c20c8029852044019e83a5c8280d61a0816e03bcb50a0c5ac25017f18e6040d30bf9a80108c301b0ac64d40301050768f02c40c3aba0452b046d09685e407882830302c48cd5c82c062a7e843036d13401011a90586c054d7611c05d68a82f01e65904781662084c8097d449a606ce124030b530aa7805262675000668d4c3005c8824d201b62131880979348e82624f73f002184923e014e2af1700a9ad80f024356f858046e4edf800f5448f4817f98e4580d40130825358aec8d12e6310a084a68c38dc4cc49e0ac06920600d019c4c2c400d6a3a69c6909331d406185b0d900f157280855822016405bd4ea3a11aab3c3702f03466d01908ec318224956a32017e869d400af3d2f78049ac81102229638cc34a6361d8017d490c60069aa942c2a74a031e141e925380a10018fd011d2631e44b08c726005c452d2303290c80a80ccaa11b425c896416148489529032208e2901590106340b68bf9d4015eae0131b1916e16014101a6b80c58300cc12062da1b125c46c1b015710b5a024893aa7205a66845c01e64ea0f80eb14577003815207806083400408ac12d0c01858320600328b5bf4142e8d4f60225154e6810a00d760203d25af205c454c2709cf46c99817f816208055d44836159c5908b01455100980e6a5431c0b5c5a9f234307e1370a8e3884e04851517a48808e6ad605bc4502a0add22c1885609560d00a00882a005a64041c01954b83f00e7a2d3d44b881081005046fc4f008d4f05a00b881a79c0184943d614da74c4f02c820242016d0471a803b13c034022486d62018439ac400af2284d001093b8f6159439c260231054cc843e0717d42b440790405961249702222f6af896509407803352c9ba03da8649d028231e338072a651ec29d0d405220ee9b0000ab21bc538147135354039d2997001be539c402a323412806625c06c29fcb3902051c4c49701d13d48080bd237084083043b0c02f085cf002a21c22800f39e933c02652494800448d8f5083700aeb013383a4a427ecdf9e201788f4b2
private def patch99 := 0x118c2834e10aa8030e0bb647313840bb34a084f31622f808d277c8b0293738ad81823813b00c65bf8ae079eae56803c1586b985b93431280c6dbb8e8123487ef200577de5a02408b31ec0e4d90830072ca41e11440270c981713287840d5d24c900704c213a09ea768a9814aba603028e443df008c46080608ea7c24301de2067fc022c636280472c5a3603c629d14056e37d0a0092dd700407c6a70c302bf6ee86858620d9e011689f17a08a85a82b032269241002b36184009e95f4aa003ec9e4d0417380aa0064bc242410c0cda08034c8bebc02520856b09fe88272c2ea0d1c1008961dc9d1c4b18a2e0055bb73d02f4d4180c065a7425401fc6f4b1814db6f174426cdbdbc262c6c267011c51f4901ec25c2440a31b58e00632addc702a86be3700ccb9f2dc0fe813b4c0632b9d7700f7716b2821b0e4090004d6fcba05e216e8c03be288ee01f8a1008400981e5d408660ac3508537542a852800eaf00e48ebbb008524342808071d97201c883b84c08c1b813c058c98a2902aa65c95850cb5951c0dbca643403065d6c004170266a01f71a03e8093d5dc281264e3058027654f0381f69204b029cceacde05f6b414b03f415a8a01cd00e75c0facb78ba06346721e10f94c53600c136c1f8006c7ad8001b6642ac00986f24901e09e31ac2fd40d1520054de0310209638b889c0a560b82d5d04b2a150a29a7809cb6a25481db9435500ef4312e23694a307f119f6b038003fb6b1940f984909606847f99c03d22922581d48775ec0725a386606a09b82301ad5170e01e10bc4584ea4e00c8150a4625b017e03f4d01df0b04080f247381817923645b018f4af1a0447b500e00db90c8b007883680901d02f93604d3a358dc04999d11c027e80e5500ab1db4801449df82c0d251b846064c87d3c000f1514801572c31100afc55c4a06fe1dd4d0046540f901672545900e84770b410e8cc824021e566ba01952390c4095d0e3d6070e51cb401c84d8f3815f2804340e3c8e066059e11a0613203b2a980cc8c29a80c38dfb08065a890260a5d5866400cc9729480d74e00380106c70a713820107d858ba2c2d80971648a806ec458e903781787a807ba0f8b408094f2e626a26d83e0b702942d01b49681200d6cc98ca15a89a83e03623001400ec2eb03005b57e14204d6a3d1d02975047180cb2bc5a02df82709606646e0ec001b353240154a820c405b1751d20502a6808037910e0b85bd01312c0d6cad8ea06ec2143e034e0a69880d71b687c2b3d22174068a6442000df4eee68000a3b7fc0d24c000e01b4be84302a34e01e01771b754424b9768160092bdc4b006b5ec170ce62cc1bc0ccc01286068255836023853e060119a9c22c22e96c1ec04d692d3500da1112601512540e82c702daa604ec9092a0b0938a4c81759c94200d3c3100405227897500305c426017d1d913481a921baa068636c3502ea23ab604e708588806215b99c113aae522032919873815420343823c96781203989ed30011c58c1f81579b8520492104ada256c83c090076446e9006d2a04c009f0e22da04929881d0a0746aaf816880b5ec0a8c0935234d2918250a041d0f80d920631580a1889b44163437c63026841a8c00c0a6354c09b51c0a00234615ff00632b90900bd20e6b000cd529c006221f09509a64b09981641733f0081d3207c05705f10d03011764f85471cf3d80b44b5996161009067008a54c1000412a40004bb8910c202f8a1847025942e4f81519514e008a4fba66035e8b1490a4f4322680c60047c421214516e15b83f4a802962e48980e125e1b004182fc0405ca034b802ae1e09601241615c80545359760170a1c0c013241abe802104180c8b903d094052e3f530093c34edb802f2455180ab81ba4805781fd0009bd3bab500249b76ec2b1c5895222ec7318901462f6de000f8037d408ad01828033e2ddcd01f93ee7f800da721142b14498dc00049c01000bc49a7700ff1cb494446c503b804108084d0a133ea41854a91e2fc097ccd94a1562014a401c34364a81151df0400848a62bc135a0d5b5016a236d800cb1b45702195288d8018c7e94e000c048ea81510870a00a4034994438875511029f1380b80f28dc6140419131c60202571a1
private def patch103 := 0x2f0109904265321381e69e88d4100d3133c18dc465660bea5a271056123eaa80609f48f0087e7195008f97d60e859136c1b40cfdad0b602f6ce251119666b2780373eb1000b39b2ae41570ca1f00c760ce2281a11e29c808f9dc01400fcf056d036965a4206350a934c08c9d0a7c1796b04e0014c7a85c01f32933600a41cb032086c7c41209ee77621804f3b35c00db9702e015c0dc00113c6514a2861a1e4064241862606182c89c8d01806491e8130a17aa02d6832cf4187859505025468ee3048893bbd40eb89ac3e06d859a4e002e51f5301fba3d32c0c399f90004a8e3853039a39f01013b9fda6c0f3516ada012aef83e03e00b0f301eaa285500e2d5725827dc1e9ca0105754818120304824039d3e53c186a00ce9041234c7081752d37303094b6074154cd6c4a0b6429b1b80853a91800455d484e1206df57e0b19570d70085b238400419c7262039e4aaca04122be6d00813636a40f48f3a9a0696b5cf003a94829d80bd9d1ad40d3d6c16a0514d445000036deb801a12a35640e44a43ca02bae206900296e8a88db3a9d3a00ed8f7a90182826c6002d66226d8108b650740ee512136049cc299903f40688b01fa9440cc2afc90ccc02ec8368400f76b2a4803498cab80769683fa077c750d000eb67ac781542fc4800fc43e972073c8941c03c7022b28016037af84a218f8040144a823d038c310c50007aaf8c00c9c88c2805d0b68940be51322f0417b690400d3cceb8e06fc8e08103ad134ba01422ef4d8063486d3a0124d907e001f1bb57859d18a7800950b0cd41618ab4d400b05ecee80cd3354a02281972f0076427556012a67a9709ea8de09802d572bc2063e675df0a6800f3481df064420034185b400092d541d104767e8d01e18612d00efc351880006cd51c0b4f48601012996e93004c99f0d0068c315ca03982308f047533e1ac0a796a84406008c97001cf63a17818d2553a005d59298204169c5e500644931c00f5ae455423199b086157a0ae24012c2c53a00b11f092c00c59a8ea05f69f45f037b34e38010eaf80cc0889739d206c85fd2409b55e09601bc83d50400156a352051c42223032546a3481ce8650a46e3c1f15e16e2608570a1922121817126b2440c19149f60190a85ce2b7907e7e08b230525402c589910165a4817d02b246eb289b695a0bc0a454e08c06e84348202a34b49b81bd0e200405658001003ceb6095036e1d03e004e0ac98c0ca8c5a1e01d4bec2302550cf0c016b89171401988cca6001061a4103352888580f929a4d82cd0ca8f605b6890ad02e34441f0938a6a3f4034d30b9a04883de04121253c6100632cd414698127248068a31c580af638e5284eca924040215641d20674384260b2d25e1c801493e8b84725548681530880e102921a2df019b89807424a52136405c60e1710b2101c70013ca3a2b40acca0afa061e4a8b103280e83d09900772d40c7c4e95e01caab4e510684c0c781729af16005595293a14ae6fd7c127b4561d04ac29a3400bbcbe8e604708e8dd0a9c3c46801850f105809b91203015aa43d24007a1810e0022a2a69c0680f9b4416181b45409af4fe3e013f19d5302bb49b908032497d1d000c5381c85679243980b2c68a2a037e968bb02890c4bb0503a263b0034d0eb0603b68f4d709944c84084db24d2d80b742313005bc07c90027f020b4016a012304217d182c8052c5b4e401754708f84b6a583200a08d98d201909b4c602c31086c851c1db3b406607239e0564228fe01a34845404c818068c06f8ed2a600b6625c102872e8558088a63020057cdeb18006499c94121d3d06608d9a263284521022a20032555cd00a94509c81518903a006c51888e22b090c97021d3da2e81011c74280a9c251740308535a011073f8a8013d844484073c70b3a03da5a16502a717a358041a12500207d1c9ec02d08c8780a5d1e490814e02e2842a107218a03906d932001649241007923231409f47c97e12dc89c12
private def patch107 := 0x22da221502739f70c230a8b5ebe044845a6804e5b0d9f4049debac6144ac067104384846e022320245c10fcc032e048cf185408ef7d467808f3369940c19a82fe082c571e203e31fd190427b4397801319bcd01354dd60601786a91b05dda8c6b02d7d93a7004c0862c2000b7d4200932b597800a7c9d5b005f4de047045734e418156b874142f994c9ea08e20884b022f76e01823684a2600024e95ea08348d4c9034667e0d00d0169bc80638a95e60166f30c3033115748858bb235602c15a21f4044ae491903ea09af880a53a852442c9075a80146002ff143d2f01901ea2265ec0c319d1a804cce246803f248a2e01a53111b003bda640603e62c2dd031f64e5182228a00044a99ae1d4008aee08803453f31401c12ce15c2055a43f606381d27a031360e9781fe99f4d4038450dd006a4bbc360c211d87a01f621604c0699ca10c07f22a180040b33058021702d1600b8d9790e0126e8430030661e5e82118c21e40ba81ccf8176e964030061736108015a8e9e008d46fd5a05325f27f01a16b8b100fe32a69c67a9274e01558ccc7402b2530fa815390fa0c0f6cbca8027d84692e04031be2f803e35f5602edcdca7e02f4266bb03eb2de2781f892f16409b997944059064a49080c6f23400893673d80d186b41e064a9e96603a30aed3843e8faadc01b817d7800b0dc04c035f2aceb01c60f86b8084d2dc580462c88f309ec3eb30015f12f91c0ec080aa403cc72e6d00676ae7580c4193a1824619ea5600b62fea702cf5986789e50e50cc0f205f12a07940707403394649881b98f0654623da58f41498c202002b959e4081cf99c028041081d2400f2d282e02e95560489cc07d524283cf7c7006f86e8e902c55762a8dc11424e82c7095ba202c6c7cc70aab2870c01d28c005005499004005a29ecf10356362840183a304740e7c3c8000288692590b9e0ea1480b22737c80de8ae16c06f8211120b6e3220d885931e13009115fa00067e54164038e04c4f80e62a46480858fdc0200c2c4cb1193a61832807eb1017c09f12a2f206fa2b0a1030146e2481c201403c0b40f92f835b08ad2b02005b80204b1af82c80c107d34e0158c243c093e5fc0b81a191f4bc06fc8cc80121a6a23c09115fa37802d04a9880c010317c02ce931db00ba5f21180c0ae31c448995792e00889e1c6029b4de1780fc2626300d903505a0540948dc08454aaef81779b74ec03796b20804fc7dd8c081d542c2015a23c2e002657117e06801650009b62911100ceacc1940cbc9b1cc02b077a0501725569b05521406cc494cf1b48006e1ba4800c15b44305839ae1b4a9146a3e81078b20f019735803d00fb28b3a8218d6a8c204427c9a4008e5965101459d05900afd0389635348b04a098941ae1801bac728c0bc0d6118043e109f901e8220ff018217c0b801915d18e03cea00b701a23f0dd05609e117408ace13321382a2c9002d43346580f0a7b28429c50c1b413806b5cd027a236cf088f2ab0240c640d87245d60d1270a7a2e8ba817d8ee3200ba8ad132042e8dd0b0af327016045ea8545c0570f337413728357f00f41a70800f38427a809c5078f20598614a610ee51c7000cd9db6b02a6c2bafc05ae39d1300ec53247000aaa0190073d33926051e71cdb09cc4cc2200f623442401f54619a1426115c901a843aa80115a251e082f4aa3d203e49043502a13363081072300a8019d2ba560140a045002dd0202780ab2563702938c0a8635b420035192e1f4f2094809951408011583c01bc9cc9300094f839053d8b456821153c11a008c9f01002a90f08c01638e007001410f2c613788ec8408e4312e0005e26c2200a00b81a815902540b1a3c3ca2b85561251000a6c9f93e04087391e022f360868033a671cc0ab48b80a054e43c8b02bf01e0d8019a324ac2514a736e039e47d9b01d043c3180cda321ac25ad0425204ee5fc2b02053f60a853496a3440acc3808a053c44c320a361daaf803fa3f3cc058cb3b3e055c2481300e54a02381101dd0a00670fd21204bc52cef08fe150e681538461b00a702296c02b08c09e012e02ae4092492249007c0d6a3004366a8e00a732aa1080f49f212408f4c696011fa88ce6
private def patch111 := 0x3b563a67817db4873412481b95e05c6686cb0ad52816e021f8e173c22a9a14dc081a1ba1e00017c2ac810f13dc100599f803c082e9ad2803c85cc85821a80a77411885d2dc08a44b182011607790023e9250701054ac3ca05cc5fac104772283d04983cf5240461b5c4006e8cb49a11947b22081fda56548096dd698813d2ead4b00f17b06085309bfb2c05d9e7940015c7e2eb035f1494184ff3ab4680c957c3721012f682e033864e8902109615e426c5ce2b016460de9400d275ea5854c37f16c091ca0d96189a24045017c736a306149833bc0f952e8f60354a0e9101546052480422fc9640ae9a921208545d0d401b67327e86051a14d408cd923c60756a28ff099b7366e81d892d7f00b9cfa4c2030ae905d0bf9246c58485907b940fb80cb6407548898f03a91ab038053ba432c0a6daa95a0184ea4500382482d304913a121c30b4159440324e5c1f034a2e51c800e39b3d028d9b988e038a76aab0a634373a01fe0425b02cf97384a17fa57d020af162e2f85e314d6782da4d83ea079a4b593008c71a69012b033a9808e9793b406cc9b5570c0e1d824010533f584005dc708c14e2cc11a03e7280940c06b8c0480fa859a820200b622c01ad3335201772f930c46306f5761342d1d630371228f9813787ea380fd09585817ea110d6090d1db5c0546ae95c00d7c123fe0056d554d03c937419812db085500c115ca2007a44bcf301c569e3801ad26f23400301e566049caa9cb0383348af89d41963dc0d692818615ecaccc3003a28d4e80e103aa3802e0a4d2802205be8a080b6807a007caaa8140eec8c08e16fe77cba039a0d2a700283481d80e28df942065e691ab0939572f3059f8077542b448343e009c9d62913b421e1b059a1f957c0575941de01f0cd87500e06625f045e3244442e849903e06e456d3b1a4851cd200f01429800e58571f8125ec6ccd0381156900092af456c079135bb810e420e7e0b104606d804bb2107c2b651da8e119210e77005b1c339813585e8b00bec073a816aa4d12c02710b312841bb1611c0ad9381dc07061d0210315108d500348089b02df825834151e699d903363aa0781bd8110b02cc4bb24a1334ba475004a488ff05a896725c0cf44caa2008212a6400336061404073002042b512485e0302aa56d023619b0e00c71f58104ac882ba015a08490d02404a8b6819b96135c01f542362056077176028f49a84819918323005156e96613dcadc9901d40b918811da981cc0a3d0c2a6028295dc000975aa7e808bae113007e54127c024221647031237e23843cadc360012cf24241028b192a095752cb180a713e8ac0d1c490b016823943802f216cba80882cf02803996515a25e42c163092f09f1a84f029b25003a95b9f2133859607033602a2784258908dc04c15a948112aa812c02264b86e018c901184205d589b0063c2c46f0a832cac3044fa635f4253cec3b0162241438030809878018d80d2100c3c0b990048e8790c014b3f4dd058080638c0c187c072018e805c3092702d0b80df9337a025e139a16060c37433025c176da003929b36c02e0b1c0006180884c018f4d27e00322a212402dc454260278a482901954949a815d99f22003884441c131e2bdf50a4f43e0a80e52493e008e8ff21014888840309d44708600eda4e2d00b1418a4a13129cc4f0a833268d017603729004cd4081e028a8856d01a74b65401052370040b7c6d0c205366847b09144b486808ba0a5fc0341152ce05345bcdd025c264b2815d93f22007c0d3af0028e97cc800154989b042b28002c2a94b810805001e15c01324b66f807413c7780b44028c6020a9a879022e3f23780cfa422184ac4641ac152c57ca302cc0681004ef9935d02371328f6006e4a1d902083a6880088a5d0700b042e07c04927208c02732ba72015d8680900a70101ec04e262087009c4b833804ea1153404c8f5abe04467944502b204639815682826c07c4fb17405424143701e14103b885206a76805e46a36e026486d070236054b280a79e6528006d1d1da04bc5c4bb01ba42c2188a587470829f40b20a134a70142028b1b4588087a4104c0069260b4013c369c9002b46a6e811f9a410c0a5825122148644123
private def patch115 := 0x116076b541750ca84b04663b84c004c83cca807d1f01140404a3ebe00d61b19301dd31117410294823004faf008f0b736767b04c8bba674121c65812021cf6d4503a25d2b1817b8a4b3806ddc9bb208de23d31044d406460851310a203134fe91a05d6486c80c8207e0481b9a3090c063511dc6045eebd310424374c8823d0ad15c11f01683c16e2c215401ef4416a02259405644e0970afa0200f884b00c61af8980733d93800eb843caa044aee0a002ad72609822c0084e86531ec08e02e4f151a0a041717c0177b4b5a42b0d8d3d61738bec3c03fe012fc00e3bbe3a80db96135e045a8fab20c393ce170062ba26500fd0ed322008af2cac01de3136f016eb5046408052c540188a50c9e01ea2d36d0057090bec0315ce2e216e4bcc7a03136761c815fb5f1c403b19a438084e65c11043f18e2881f68f26dc01d9db0c2153ed0554021d7160d81c829c47c005529d5805ee48e8403645a08801f31ec50805ec23dc2176e9352b01607403a045aba82680dc43e47206da20e3b041c2ba2f01b112a8cc0b48d24e416da1423602a36925c01b42be37c2005d08640058e8416098d5ef0f05429b9a0c01b9c4a500358e04d6085771a858096b237cc0e904bbd408084b0e803a14d83181ef1ee0000f380a34c07785a5960bb82e4c7005c17faf02c2555304034cd1d6c0b643bee480c9b7322410143115a0582b1d9c00747082e01baa841180ee85433e044a38a9d0b844a46280bab3760c08b99029206625420d02331f94581f90590f00d00cebc0073c0a1a001ed3d73381410399bc05d1aa01a125cd15170b2a51a5701582bd540087d3141e15767360f016563ea601752894d004394fc1a074c45911017b41d2800ff8f79c40a8cbbc4810c8c99340358444288199258130079829cee059ca113c01a555ee7812da357c000e97c31403f2b814b0ba103a52050b22480005c8804dc1256c687b03851ec6a0181a4f2900d9cada12058a1be0703421b2c381c50e90940334f1c8607143202703772645200a5309294065580018005cc586f03071c6dc81ad01d51c0e1c06880070a1fc0f016f6001881a11cd0f406257c0e0048cafc73019050eda014fa8c0a407b56024611a2c280301b73df08853b81e8542d48aa1ba15d439dbf01d65a46f80c42ce4c40d24cb0e814f2561f702445545f801ba577c42cfcd405606a2540b4033d34c2e015b05c7a000797d16c132ab9848091746cfc00c7ae32100b891a872232cabd5512b1466930034a926bc03e4224ac05049e46f01365cc2381ae0991580ce4a419005ba86c8310c05d806049ea2a79c0d2c7f84801140d64f01d05408b002d2e809c0d3c5b822261e3b14f02e03829401951711c424908bc7205307c560006d5c61d81958274840a0d2d8f20684034bd081d474ec80422d43242c2c66a9805ba44d7f00c31e51c81510eb6e00ac858b56064a440890165404e8811c2125ac0a8cb13060444815810a19422bb80a5a9246808fd251d000fa2322b031e02c3e01880733500b648926e05d861c200a2246c8f850d15e718015948228016a59e0308e24acb1010ea3b2cc045cf137611de9116a02e916068803b1ad7782161429ea01fea30aa19a14c470055799133402514d002040e91490125d41e2b01628c747c064d3784201764c1f3008f4f86d808197e7602669300f603ea8dc8c0a781a8b2806903e7f006652f00005a4340a00a723a039806227f06028190f1781582004fb08b14ea4e890813964803006b3dc01be9cc190a78028ae802a94f76c07b4d9ac620145f5cd02632ec8f014a0e447c048cc4b7004747a49902852648580bc251000267d171be03c27e90e00074c06681290685c4230931942022054dc600132fee0813c90249408882931c14ec0a542019b15ae0015e80c0fc474d0f02e03a01f9ad013a4943681550e9068267ce3aac05224f4180131214e000619f2564002406bb004b04f10108614189e00b622b20003b12305e051a3e858093d3b4a68040a034f000512489c251c1c0b4
private def patch119 := 0x549bc42181220b48dc186a9ec2d048b2a821811d3d33ac23e593d12077a9460c02043398182221da5c002e9b9c76080e54a10015325b8e01f8ab247809cddc9e807166867108785256a80043f8038013dfa8760384f802103cc5d80988028d5c780725dcad608c867c460c094a2a702328845080f8d6113008e41ecca041b242e88178968ad011787ea3800fef215b0157792928185b6432429a8175d208a26e01300d37aa7184daba0610664de61040336f2c8004690f24581e8a4468c091171ca805de4e6ad03db53a5e00f18acbd8311cad9f6045eaea7204621340b0d0ab7b6580af1a82c80756b407802c16e82d0007baf58001557acda05d2bd5d1084578666812f3910040fa8773b016cabf49004213aa1c80123b245011184e948108032ef701ee7345b854c2239e406b96bcac0416bd627031358ce0004b31d8b409b5b816017f83a993018e5912e01e22045b80941b9920036edf934229163cc900172d89684735c61001422c51e403f5148c1807f067b8002f9c4a74003ee392c04291021e00b139713410746c97807da26d8800013d35d81cf2812102d15700c20490d902c12db46d1581b79ca7a42e18b9bda071c8059a00067244f005f38d3082c9d7585605fc8421e0b891b2fc0171a5580c02e9bda0e05aec543f0b914cc4e820701d0fc0f78e28de0370cf18002695a8e8858e02991c01b546cc205a842e6400dd7040006028570942279404c6057c956030bbd3669285eb8015400235b9990055ec4c000231630ae057bae311c0d3d38a32055e5b25602564112501412ca67807a909cc403fed201f031655c5a80b42d47d40e74f893e2568995d50bb13267488992149b805ac43d4027b223016007e5f2e6844135c06c00f9ad800064ca342409b146d2181d80a04c803c95bc0803ea56a7100a66a02301dd10b2fc086456ce80550acd3a0aad45aeb051298095408f97f19a0718678df0355382ad81bd9b93d006fc21d0003c8bc5580b4145e72041e31559001f9a086243b6c5490008c6683c019ba350cc07dd820da145a00a570ba213005005726d83c0cbc9934006da17559039c13c01012e0728fc4e6809902072e0c8a60b573b6298147ab51ec28e896c7417300305901e95c88101bd86c4580c711886006cc5c4df038e0fa3904ed1778f80cccfc8e800723aa6f00b1548e1048ab0f0e80d9c28a52048c985970113215320079b082b00afd3a8b603f0b784e00c93b51a80d6ae72a007ed5ba40140cb4c0d021d31b08858a1ca45008ad5a99804b6a60e402420a91301b08bd3740cf488a66019089a09028449ca384ad2e633808350aba806d21609c000f0af30006caf911c49651cb0806381c97300d05ba860548a375044b90e528400ec5be3e035a00e4d807d8249440580f24140326b545b0a3f3eadc054017b72c0c04f680a069248846122311f0c013c27616c0b5d108c203e4ad82c09235967b81a705d20c0d041f17c05482c9c5007501523808fa546dc2aed118f6166a2dcd41a513fec305129107ec00016a14625d07588909054eec280e129041c2bace58ce014a9e98500fd2631385661145d400c514b9e035e1921900be0991a014495965c04995b12005be6d08200472651000c1a84468249d5419c030aa903f22294a47380d1a625200c049698a02bc0aa1d015d1b10b808dab20982ba43c27c15da14931023c4924901741722200b8cc088235582817a0b0f0a63781400ec6580af8e103c01b29e137029c36884010a9f45840c20148dc02fa1a204015e4f479817095a1d00a6c70ae200bca903802bf1e29c814a9e50544bf05884a14b684c7b01e64ba1485651781882b948985a00a8a38a202ea16210015f97106408b8c6ae6021c8e559014504cfc017181e29009050905c15845701709fa47a1e80c0a493fc254d2920400e611a0001cc382c000fca3500405dd052c2006e8557f026c2f09100e490d6f4064911a5204405298109e21fcda054618d2a4289cdfa58047478cd302cf17406009e0287a0001d3c81a02a2195e101774945c80968f176c05e92908405505244e0148336d401640691f002e8a1ba605703289c026032a6f010e9fd0e424a51523c00ee950d70259072af802d12774c078492b22040a8040701f94100c80a711e6f409f0b90d8143e66d1b00794329d810697352003c462ba212b07f13302442d885009722c3984a904b0ec01e692c0000c24963a0064a35390007d2889205224303e1a5632616854e8c01142a00199de14c65c0340a081feb280ab9f847409948c1ce14da53c6d
private def patch123 := 0x121cf7184040e16f1581523c10500316010780152fdd05110d5476700fa2c6a8c0439b7c6606085aab908f57d45085f9ab120c254df281a072299a0410516f50c022d1005380addce02a14e6eb8a4016f7c00781943504700ff54d862086889c1224651cc75048c3618842209f107017860364103752fb300145b7d4e00ee948ace183a8250103fb058f581a2b124f4213019e12014cc1a6903750193500a43c42f80b85a72641112ea5740bc24a0c689e527151407ddd611618b2164550a7e18b6680d63b8078109877ad207d49a447003e6b10001c7ab24f00c199f0f037c87259200e11af7a047a203b2c00edae3da17f63fda8005e44d6181c98828d41044be2842654b718e0408084ce0825174b9c05b9d19c608402194e09147640980212ed96c02b8b5dc60034cfe08040c060c006059d129c0214afdc20242bfe3d016f7443500942de95407c1b92860770641cc03e1208d70170014a380fd0f517a02b0e78511b3a0612d82080fe46c21d56d4a40078e902309ad4cd40020d0c13dc3044c080217a8429b0033c1492984e38cab2c2fdcc2a340002e6cb504241102e01e69426880899b418c0146e093a0bf42949b01352828d82121cd0860228e501b03191412c82090870980f540931a04b2bddb503fd1468086050be1600cc8ac44807e244cf501666b0a7040519aad00051bb9e405bab7d39037b3d8c904fbb2f5a04e093093e06cc93d3900c76ec0201d02171700d793a95c176e2456302116449101c10ae6ec0625aa84006d0895220aed596480135b023e82c1d5991c112ebedce0bce23247817c0428bc0ee03925a10eed30ee002d6809200b329585867d920c5a05fc92d8203bd2244a814dae014c0c41419581492be0e501da4431781732764bc2c59311b816c87d8a403982aa5901d60dc0d802897eafe0614091f0028d1791b80a9323200056576ae0011e0ea8800ef6580b8115a277f003f91646406422a5c803491e6c6851920a8102139941340158c451c137e1608e01012816e801114fbc421906865f036332465819599e5800b4d092fe03144066200363cf2284fa899944027475ce20368bf43c01c95ee3285252ca0700d20e90a8065075116107e60e7a019a0356300bcd1e19205f8555a600936007e05bd8f106c00817429406dc23cec031a40654054da8f0b80cdca828a04aaaa0c002544b8bc01a493f41428516502c13e0aa53f0ad1140eb00ddace3e82c84d322006be46898016d5dc19055388f7b806250c3f0057a7b16d097a5ca3301ac0853800c1c7030e03dab18640add41e7b080520984407755d9c80474795cd034b1787505ae83824404257583a0332b4c7d01af55895853727c2940c58d41ac13e23d222025950e4a8505aa03780a38abb9622f8b3caf00a45c263017d1ed104081531ad2109ab9c3002e0248c3015e1606602d006896e164c1f52b00bd4e6d2041a2d631004bc8146a00cca696608f4486e1818d1711b002596b83a06544f80c029847a380069a905b407994f8b20276b146802ba00ed400272c23a809e830ba400263fa3003320f42d89751c202004256189a061a5981402ce3a85601960171a82ca01e906065021c4401241a91104988c788002455f090015c74def02b13987e811322352840755e8d4163828c7500d05644780792306a008ec213b4020446215029715acc000c9038740679490a405dc2891a01534b6ae00f32761300651480541324a340e02702b8c0857012139c06554282005145a1540a0105cee018104a17425a12d25e0208a5c2202fe08001005aa3061c0a5c0cae002949294202ad35600816e8af36444a8543f6030c9bc0101c249a63803b99e748459d2f19205c00a0780a2243a1f047e8877d82b28149bc020a749a502d40824209678d301825e8ac37c04127991608a04c27180bd0c87540b146b8c200589b4a6005729aec084c0c87a40a70b08bc006c9bc05018d47e5481219dd1e00b04449103160669b6016e4667980e78026e805512984004740457f023b3c00980db22f014093c612ba04f2548d902423982b05079f302005a9151a6055e0f06a025c2ea6a00e9a121300775058c802ce8b0bf02a119e3e851783f5b807a8fc924017a489c300e23cab101011be3e40880292e602601c9c70a3f3622604578bb7380964999fa0156565b0001b49a0c00f99d2348258050b6e1102005d110e4392b7005092c6e407bcd0a40152e2c447
private def patch127 := 0x1547f048012d25bb100b69cf89407d884de6027472ebe014c34f7c00ea975aa803ecf605a0c7b0c07d019536b2d40f1d741aa1706c413c04820581101e89668c8003520dd20500ade780ad1698d8084fbea11001919e4b408e42b4be03ac3e10e0235855390052ded0f415c6b9a15040f4748501163b21940c553ec7808c03688d010979a63820d23016c111424296083c860420c2b2a4ae822612c3102881cd9f205ee58e9801ef75a1a00f23825e46e984b4680542de069044e1ce07005d3be3601084de9ce271eb743e01235594701e385983c2e5d103b405f427e9902ec0e14e01123902580b51aa850060ccd48f04293024a09ec1d663c1040ee10025a28ea5503c6182f88442985b782a9535c98067ac203b01b66dab982001d71e00cc98105a08082216a009674c10054cad27ac0711bf1de01c0846ae140c25c7d0457b854d80e3d4a0b226b641e3002e22df3586090b23f00304dc58202aede51b028f5dad6815eb1a3f00880cbd300636ba8af0bff2a6408147b391ac26a1bb84616c4aa02d02574ad2105be14d79c2f28c627a054c81a4008906d8950118b4a1d40a197eac40354b7dfd029063e5d09842af5040a797fa3c17504c98702e55d64001cca1734009f8be4cc01528b67b027f4751084422ef7e007d5a38c00126da89302376388b008c3405400e189bb4006b494cf901164f3220124b1a38c0a285c4d017c60882f0279548dd01343141c80c255792005ae9a1a5011552b13810a32b1f00d25271f8049ac5878093b08150817aaa14040cb0483fc073e7144400fc5f8d98173ab6048080147bd406449ec92039b3246401d715126c0f1059858027cc21790aeb52e7480273451540eb45f1cc06908590a00153ff300049b3a2c40cdd1699a06e86350a03254925a8509afe0e028b95031406ee4d10d030f4aa1201c10d44300dec4826010fc49676003b4fcff00ff12d93407057a1e61166b35a0006f0c33e00edaf820c260d7ba1220e8a99d00b920623d81482166dc6be4ff2a60186c640c11376200d005c2ff440254d7d9c20606860fc02b75081780c52f90382219870b03408b5883034729c8b01a114346c0db4728d606c447c8c026a18f0684a42ab5ec0c04cea96115ebd86b02055724e85b301b04805e96d9620492a50c2034b0827e000f0e993c01bd62a88033e1e23b002639510847891b9082b19190a400dcab5640ad507ed604e4a755b802617301e05bc3b594032c11a9100092e60300c84c60ac027eb08f6010359070817a8385d429e12e02a161e5c0cf021850a5700cd02f8902c58b208a014a8e9c3030626a7f8153a023580b68602d4064e2e851003f4e0c00013ac404828a03dbd813b281d9c00325567e017e1770582844b23a812d40e61d0b0c27a1e0141946660260098c1004f0035be00005685e81232550dc05380ac34055a1e58502ac23cb5057e8c23a804890db5806280f44a02764303a84afa8736426d108b0604a6435ad0a093c6be05561cc118003c39c3014d64998d014831ef000f29727000580cd3aa052e4ad5802673f464816d13629c234549126052274494126c3f0518045a853640ba83416010b62b20818a451c4000931c26f80af4bb0f403a09605e09052a0f4810d1236a82a04ed8382248799a60aa33463880cd26226c0695249ea05d60c41c01a13b2c2011681469c02f13f00202b8229e8004a5002a053f0c756421f902318046e82044016244e9d81249cb3c02030fe31c00da585d902d20c8430042a780f44a04c897c21d49c82302533ba42854297b35c28bc3b32e030c9542300a14e817815d8fb26009aca426201867a98f008741aba0113a040ec207524a40050c4811600ed4d21a00b4a2e43002793197002d2425c90ac808009805e0647a00a40b7874058a1042108073aacb01231d112407690f86202aa8e8cc004e3c2c185359304482109201fc054423ccc00cb4a848805c20d53023690c26a01c095004093c28cd801488dd33007750390004644594509d53fe49005b20c4d820a92705e04e256449089f056e8892a18819c099474a0a128e8cc21

private def residues : List ℕ := [3, 7, 11, 15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59, 63, 67, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem complete : ∀ r ∈ residues, goal r := by
  simp only [residues, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨of_checked rows3 patch3 (by unfold checked; decide +kernel),
    of_checked rows7 patch7 (by unfold checked; decide +kernel),
    of_checked rows11 patch11 (by unfold checked; decide +kernel),
    of_checked rows15 patch15 (by unfold checked; decide +kernel),
    of_checked rows19 patch19 (by unfold checked; decide +kernel),
    of_checked rows23 patch23 (by unfold checked; decide +kernel),
    of_checked rows27 patch27 (by unfold checked; decide +kernel),
    of_checked rows31 patch31 (by unfold checked; decide +kernel),
    of_checked rows35 patch35 (by unfold checked; decide +kernel),
    of_checked rows39 patch39 (by unfold checked; decide +kernel),
    of_checked rows43 patch43 (by unfold checked; decide +kernel),
    of_checked rows47 patch47 (by unfold checked; decide +kernel),
    of_checked rows51 patch51 (by unfold checked; decide +kernel),
    of_checked rows55 patch55 (by unfold checked; decide +kernel),
    of_checked rows59 patch59 (by unfold checked; decide +kernel),
    of_checked rows63 patch63 (by unfold checked; decide +kernel),
    of_checked rows67 patch67 (by unfold checked; decide +kernel),
    of_checked rows71 patch71 (by unfold checked; decide +kernel),
    of_checked rows75 patch75 (by unfold checked; decide +kernel),
    of_checked rows79 patch79 (by unfold checked; decide +kernel),
    of_checked rows83 patch83 (by unfold checked; decide +kernel),
    of_checked rows87 patch87 (by unfold checked; decide +kernel),
    of_checked rows91 patch91 (by unfold checked; decide +kernel),
    of_checked rows95 patch95 (by unfold checked; decide +kernel),
    of_checked rows99 patch99 (by unfold checked; decide +kernel),
    of_checked rows103 patch103 (by unfold checked; decide +kernel),
    of_checked rows107 patch107 (by unfold checked; decide +kernel),
    of_checked rows111 patch111 (by unfold checked; decide +kernel),
    of_checked rows115 patch115 (by unfold checked; decide +kernel),
    of_checked rows119 patch119 (by unfold checked; decide +kernel),
    of_checked rows123 patch123 (by unfold checked; decide +kernel),
    of_checked rows127 patch127 (by unfold checked; decide +kernel)⟩

private theorem cover (n : ℕ) (lo : 100000000 < n) (hi : n ≤ 550000000)
    (hr : n % 4 = 3) : represented n := by
  have hl : (List.range 32).map (fun j => 4*j+3) = residues := by decide
  have hm : n % 128 ∈ residues := by
    rw [← hl]
    exact List.mem_map.mpr ⟨n%128/4, List.mem_range.mpr (by omega), by omega⟩
  exact complete _ hm n lo hi hr rfl

end CubeStrips

theorem OMA.solution : OMA.R_oeis_a343411_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro n lo hi _ hr
  exact CubeStrips.cover n lo hi hr
