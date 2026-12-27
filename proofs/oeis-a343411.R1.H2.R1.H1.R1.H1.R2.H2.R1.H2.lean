import OMAReductions.R_oeis_a343411_R1_H2_R1_H1_R1_H1_R2_H2_R1

/-!
For each residue r modulo 128 with r % 8 = 4 the bit numbered b certifies the value
1000000000 + r - 128b. Combine the two floor terms first, shifting the longer
row by each member of the shorter one. For speed, skip row pairs in which
both rows have fewer than 10 entries. Then add even cubes and powers of two
with exponent at least seven. The final 1004 tuples are packed in 37-bit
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
  let patches := tree extra 37 r 10 7812500 p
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
private def rowZ2 := mkRow Z 2 0xb435068b4e1903085e0b966c2c0550a4142c784c092118225830801
private def y2 := 0x45c6b8970ae05c
private def rowZ0 := mkRow Z 0 0xb3f61eb7d57a7f49e87cf79bf31e57c979011fe33c4f86f07e03bef7aeefdd3b8f6eed7da3b2f62ec017fae759eadd4fa874de95d1fa2741e7dcef9c735e65cc017f2ce53c9b91f20e3bc6b8bf14e23c3b85f08e0bc0b800
private def y4 := 0x4c19031060c401782e05a0b18602b0540a41430804e0981282460808c11021040c001
private def rowZ125 := mkRow Z 125 0x1676b4566a7b3763ec1d7d0f99deb5d5faa753426647a774be91d1d03985e85d
private def y7 := 0x4ae75cab8d70ae
private def rowY12 := mkRow Y 12 0x9912d63ac357eaf21dab7566abd5642b54ea8d4fa9c836a5d49a8f51902d43a835
private def z120 := 0x2b4d099531261c3e9712ca564ab84d2824d49492703a444829
private def rowZ114 := mkRow Z 114 0x159682ca590d115f2b8564ac1962a6540a694c31451ca21412806
private def y18 := 0x4bc778af0de0bc
private def rowY20 := mkRow Y 20 0x9731e63c4397f2ee5bcb78672be55ca794f08e4fc9b92f25e09c8f91721e43c039
private def z112 := 0xae0fc1380f0
private def rowZ109 := mkRow Z 109 0x164698cd89ad34638c11762d61ab3515e2a45189d83ac744b89111621602b051
private def y23 := 0x40e61c8388700e
private def rowZ106 := mkRow Z 106 0x166ec1d6baa74ee91d0b9e736e61cab9271ee31c4b87d0ce0dc037d6f4dddba3716dcdadb43656c4d7dae3596af959a9b5069ad29a3b44682cf99db3866acc997b2c652c9f13323640c758d317628c458730b610c15813
private def y26 := 0x7d8bb0f60ec
private def rowY28 := mkRow Y 28 0x95b1b616c287daeb5b6b2d650bb556a6d45a8a0f69ad2da4b4940ed15a1b416828
private def z104 := 0x163696d2899b1b606bad750d3576a8d45a8a0e696d21a2b45404d
private def rowY32 := mkRow Y 32 0x9c734e61cc096728e49c838e718e29c4386708e09c037e6f8de9bc3780ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586b0159aa3526a0d39a634a690d19a2342680cf99e33a670ce01b334664cc19732c654ca193324644c818f31c634c618c016628c498830e618c2984306608c09803
private def z100 := 0xb290514a114
private def rowZ98 := mkRow Z 98 0x15daaccf99330e5fb3d96f2c655ca764b27e4cc9391ec3643c819
private def y34 := 0x41c6388708e01c
private def rowY36 := mkRow Y 36 0x9b12c638c317e2f61d8b71662bc56c2b14e28c4f89d83625c4988f11b02c438831
private def z96 := 0x9c0d80f0060
private def rowZ93 := mkRow Z 93 0x5559eb2562444686af55bab15590b195aa553ea654a414626a3543a815
private def y39 := 0x46e6dc9b8b706e
private def rowY44 := mkRow Y 44 0x4e594b22232c257cae95c436564ab9552a884ca894f29a5310594928e514a22032825
private def z88 := 0x160690cc193118600ba1682c6170a81442704cc16120228420818
private def rowZ85 := mkRow Z 85 0xb2f602bfd7eacf53e9bd1fa0f3be6bcbf94f23e3bc5f88f0be0bc007feff9f3bcf76ee7dc3b6f6aecfd93b0f5eeb7d63aaf52ea013fa7e4ce93d1ba1f40e7bceb9bf34e63cbb95f28e4bc8b9001fe3f8738cf16e27c4386f0ae0fc1380f
private def y47 := 0x41e63c8788f01e
private def rowZ82 := mkRow Z 82 0x15f68ece697b175feb9d6cccf56ea7d43a798de95d1fa2743303d
private def y50 := 0x47c6f89f0be07c
private def rowY52 := mkRow Y 52 0x4e99531a61c4297d2ea5b4b38652ba554a694708a4f49a92d24e0948e91521a41c029
private def z80 := 0x114168150
private def rowZ77 := mkRow Z 77 0x15269c5369d322614bc9770ed9b4b095529251c2363d2624948c91702d834809
private def y55 := 0x4ce79cb38e70ce
private def rowY60 := mkRow Y 60 0x4e89bb2762ec1d7d0f75ceb5d63aba16ea9d4ba874f41dd33a5748e8e81ba2742e81d
private def z72 := 0x1622a2ce590b096043c56cac1552a8848a794c292521031432805
private def rowZ66 := mkRow Z 66 0x2b8d1196315a28bf1722cc56b2d14e2844d89562a23c448831
private def y66 := 0x4dc7b8b70ee0dc
private def rowZ64 := mkRow Z 64 0xb275eeb1d4ba814ce8dd039d734e5dca39171ce2dc4385704dfdbe3796f01d9b9b706dada9b3b646c2d79adb586aad49a7b4c692d2023343680cf59d337668cc59732b650c959131f638c658c016626c4186b0a60ec1180b
private def y68 := 0x4e194326230c217c2e85cc361642b8550a984c2884f09a1330584908e114226030821
private def rowZ61 := mkRow Z 61 0x15b686cad95129a26bed71acb59432659a9b5069ad350698a68ed11a0b414026
private def y71 := 0x42e65c8b89702e
private def rowY76 := mkRow Y 76 0x4d592b156244157aae55aab4862ab554aa55490854ea9952aa5208a8d512a15424015
private def z56 := 0x16669ccf89b31e60cbb96f0d657ca994727e0ec9792322e43c059
private def rowZ50 := mkRow Z 50 0x1656a35359ab1d60abc676ad557aa9548c8d4ea97522a3185a855
private def y82 := 0x43c6788f09e03c
private def rowY84 := mkRow Y 84 0x9b32662cc197f0f65ccb59632be16ca994b2864fc1d93325648c8f81b22642c819
private def z48 := 0x960cc0d8030
private def rowZ45 := mkRow Z 45 0x1662cb561a0328620c1882cf85c0b21582a614b261402684a091822c38440821
private def y87 := 0x48e71ca38c708e
private def rowZ42 := mkRow Z 42 0xb1f5deafd47a5f45e7fcfe9cf33e5bc9f90f1be2bc3f84f03dfbbdf78eebdcbb7f6fcd9da7b3763ec1d77ad757ea9d47a774be91d17a173fe7f8f39cf36e67cc396f2ae4fc9390f1ee37c638af12e1fc3f06709e0dc0f807
private def y90 := 0x46c6d89b0b606c
private def rowY92 := mkRow Y 92 0x4cd95123626c0d79aea1c6b4d61ab355428d49a834e69a831a534868cd1502342680d
private def z40 := 0x2aecfd93b1a21ebdd6fac75742bd4ba7f4ce96827a3743e81d
private def rowY96 := mkRow Y 96 0x136e65cbb95726e45c7b8d716e25c408770ae0dc0b7f6fadedbcb776eadcdb8b6f6dadadb4b680ced95b1b616bed75adb596aed55a9b5169ed35a5b4969011da2b43682cfd9eb3b672cdd9ab33662cbd96b2b652ca013b25646c858fb1d636c658bb15626c4587b0d616c258400760ac0d80b
private def z36 := 0x9a8d50ea054
private def rowZ34 := mkRow Z 34 0x162694cc996d1a604ba9692cd974a89452724db1692122a424836
private def y98 := 0x49c738a70ce09c
private def rowY100 := mkRow Y 100 0x4d192316228c117a2e45ac351622b4548a584a2844e89912b0544888d112216028811
private def z32 := 0xb4108150120
private def rowZ29 := mkRow Z 29 0x161692d08a0d31632c0574ae21c33455caa1512a0840c714b290514a22043045
private def y103 := 0x7dcbb8f70ee
private def rowY108 := mkRow Y 108 0x4c590b1160440578ae15a2b0860ab1542a45410814e298528a420828c510a11404005
private def z24 := 0x1562a8cf19230c5ec3d16e2c4558a584a27c4c89311b034438811
private def rowZ21 := mkRow Z 21 0xb175ceadd43a5744e7dce39973025f4b393720e35c5387708e05bf37b6f0dd5b936f6d8da5b4067cccd8db035d6b4d5daa35169cd2da4345684cfd9e3396700df1b333660cb595327648c858f31b630c558930f618c2584007c0cc0d803
private def y111 := 0x49e73ca78cf09e
private def rowZ18 := mkRow Z 18 0x2a6ced91b0b6133cd6dac3556aa649a7b4c692d24c3343680d
private def y114 := 0x7f8bf0fe0fc
private def rowY116 := mkRow Y 116 0x4c997122624c09792ee1c4b49612b255c289492824e49b8312524848c917022424809
private def z16 := 0xa20e4108090
private def rowZ13 := mkRow Z 13 0x579a332e63c4768b2fe5ccb395f0bd96ca794326e4bc1762b23e44c839
private def y119 := 0x44e69c938a704e
private def rowY124 := mkRow Y 124 0x97b1f63443d7faef5beb6867abf55ea7d4d08f4fe9bd2fa5a09e8fd17a1f43403d
private def z8 := 0x15d68acc896b155fab95690cd56aa7542a720da9551ea25424035
private def pairs4 := ([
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
private def z12 := 0x978cf0de03c
private def rowY4 := mkRow Y 4 0x4c19031060c401782e05a0b18602b0540a41430804e0981282460808c11021040c001
private def y10 := 0x48c718a30c608c
private def y12 := 0x9912d63ac357eaf21dab7566abd5642b54ea8d4fa9c836a5d49a8f51902d43a835
private def y15 := 0x45e6bc978af05e
private def y31 := 0x4be77caf8df0be
private def z108 := 0xa38e710e09c
private def y42 := 0x44c698930a604c
private def y58 := 0x4ac758ab0d60ac
private def y63 := 0x47e6fc9f8bf07e
private def rowY68 := mkRow Y 68 0x4e194326230c217c2e85cc361642b8550a984c2884f09a1330584908e114226030821
private def y74 := 0x40c6188308600c
private def y76 := 0x4d592b156244157aae55aab4862ab554aa55490854ea9952aa5208a8d512a15424015
private def y79 := 0x4de7bcb78ef0de
private def y95 := 0x43e67c8f89f03e
private def z44 := 0x11716e15c
private def y106 := 0x4cc798b30e60cc
private def y122 := 0x42c6588b09602c
private def y127 := 0x7fcbf8ff0fe
private def pairs12 := ([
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
private def z20 := 0x111162144
private def y20 := 0x9731e63c4397f2ee5bcb78672be55ca794f08e4fc9b92f25e09c8f91721e43c039
private def z116 := 0x948c90d2024
private def y84 := 0x9b32662cc197f0f65ccb59632be16ca994b2864fc1d93325648c8f81b22642c819
private def z52 := 0xac8f91320e4
private def pairs20 := ([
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
private def z28 := 0xa98f31260cc
private def y28 := 0x95b1b616c287daeb5b6b2d650bb556a6d45a8a0f69ad2da4b4940ed15a1b416828
private def z124 := 0x10b15612c
private def y92 := 0x4cd95123626c0d79aea1c6b4d61ab355428d49a834e69a831a534868cd1502342680d
private def z60 := 0x9d8db0f606c
private def pairs28 := ([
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
private def y36 := 0x9b12c638c317e2f61d8b71662bc56c2b14e28c4f89d83625c4988f11b02c438831
private def z68 := 0x11d17a174
private def y100 := 0x4d192316228c117a2e45ac351622b4548a584a2844e89912b0544888d112216028811
private def pairs36 := ([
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
private def y44 := 0x4e594b22232c257cae95c436564ab9552a884ca894f29a5310594928e514a22032825
private def z76 := 0xaf8ff13e0fc
private def y108 := 0x4c590b1160440578ae15a2b0860ab1542a45410814e298528a420828c510a11404005
private def pairs44 := ([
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
private def y52 := 0x4e99531a61c4297d2ea5b4b38652ba554a694708a4f49a92d24e0948e91521a41c029
private def z84 := 0xa08e1102084
private def y116 := 0x4c997122624c09792ee1c4b49612b255c289492824e49b8312524848c917022424809
private def pairs52 := ([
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
private def y60 := 0x4e89bb2762ec1d7d0f75ceb5d63aba16ea9d4ba874f41dd33a5748e8e81ba2742e81d
private def z92 := 0x918c30c600c
private def y124 := 0x97b1f63443d7faef5beb6867abf55ea7d4d08f4fe9bd2fa5a09e8fd17a1f43403d
private def pairs60 := ([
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
private def pairs68 := ([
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
private def pairs76 := ([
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
private def pairs84 := ([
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
private def pairs92 := ([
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
private def pairs100 := ([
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
private def pairs108 := ([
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
private def pairs116 := ([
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
private def pairs124 := ([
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
    shiftX 4 pairs4 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 4 pairs124 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 4 pairs108 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 4 pairs92 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 4 pairs76 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 4 pairs68 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 4 pairs60 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 4 pairs44 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 4 pairs28 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 4 pairs12 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 4))
private def rows12 := ([
    shiftX 12 pairs12 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 12 pairs4 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 12 pairs116 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 12 pairs100 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 12 pairs84 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 12 pairs76 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 12 pairs68 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 12 pairs52 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 12 pairs36 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 12 pairs20 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 12))
private def rows20 := ([
    shiftX 20 pairs20 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 20 pairs12 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 20 pairs124 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 20 pairs108 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 20 pairs92 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 20 pairs84 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 20 pairs76 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 20 pairs60 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 20 pairs44 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 20 pairs28 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 20))
private def rows28 := ([
    shiftX 28 pairs28 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 28 pairs20 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 28 pairs4 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 28 pairs116 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 28 pairs100 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 28 pairs92 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 28 pairs84 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 28 pairs68 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 28 pairs52 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 28 pairs36 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 28))
private def rows36 := ([
    shiftX 36 pairs36 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 36 pairs28 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 36 pairs12 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 36 pairs124 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 36 pairs108 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 36 pairs100 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 36 pairs92 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 36 pairs76 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 36 pairs60 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 36 pairs44 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 36))
private def rows44 := ([
    shiftX 44 pairs44 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 44 pairs36 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 44 pairs20 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 44 pairs4 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 44 pairs116 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 44 pairs108 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 44 pairs100 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 44 pairs84 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 44 pairs68 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 44 pairs52 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 44))
private def rows52 := ([
    shiftX 52 pairs52 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 52 pairs44 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 52 pairs28 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 52 pairs12 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 52 pairs124 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 52 pairs116 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 52 pairs108 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 52 pairs92 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 52 pairs76 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 52 pairs60 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 52))
private def rows60 := ([
    shiftX 60 pairs60 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 60 pairs52 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 60 pairs36 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 60 pairs20 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 60 pairs4 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 60 pairs124 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 60 pairs116 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 60 pairs100 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 60 pairs84 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 60 pairs68 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 60))
private def rows68 := ([
    shiftX 68 pairs68 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 68 pairs60 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 68 pairs44 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 68 pairs28 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 68 pairs12 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 68 pairs4 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 68 pairs124 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 68 pairs108 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 68 pairs92 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 68 pairs76 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 68))
private def rows76 := ([
    shiftX 76 pairs76 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 76 pairs68 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 76 pairs52 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 76 pairs36 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 76 pairs20 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 76 pairs12 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 76 pairs4 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 76 pairs116 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 76 pairs100 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 76 pairs84 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 76))
private def rows84 := ([
    shiftX 84 pairs84 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 84 pairs76 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 84 pairs60 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 84 pairs44 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 84 pairs28 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 84 pairs20 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 84 pairs12 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 84 pairs124 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 84 pairs108 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 84 pairs92 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 84))
private def rows92 := ([
    shiftX 92 pairs92 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 92 pairs84 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 92 pairs68 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 92 pairs52 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 92 pairs36 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 92 pairs28 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 92 pairs20 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 92 pairs4 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 92 pairs116 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 92 pairs100 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 92))
private def rows100 := ([
    shiftX 100 pairs100 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 100 pairs92 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 100 pairs76 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 100 pairs60 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 100 pairs44 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 100 pairs36 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 100 pairs28 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 100 pairs12 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 100 pairs124 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 100 pairs108 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 100))
private def rows108 := ([
    shiftX 108 pairs108 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 108 pairs100 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 108 pairs84 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 108 pairs68 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 108 pairs52 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 108 pairs44 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 108 pairs36 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 108 pairs20 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 108 pairs4 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 108 pairs116 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 108))
private def rows116 := ([
    shiftX 116 pairs116 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 116 pairs108 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 116 pairs92 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 116 pairs76 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 116 pairs60 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 116 pairs52 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 116 pairs44 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 116 pairs28 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 116 pairs12 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 116 pairs124 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 116))
private def rows124 := ([
    shiftX 124 pairs124 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 124 pairs116 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 124 pairs100 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 124 pairs84 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 124 pairs68 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 124 pairs60 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 124 pairs52 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 124 pairs36 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 124 pairs20 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 124 pairs4 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 124))
private def patch4 := 0x10f46498c0ed6282101a00c9c0604057e8c78a320b3c000d4a27aae047f2982900ff7dd6b02638419f8050e3627013d84db6a0b3135f8185494141e02fe9683bc277ea1e57025a7fc2d04acbad82012b03c02204e2f2d2008736af3a85d132e110256175d3c0824a3c0313b8526d506259f30740cc57530a06e24f24801757586304bf18bb680f350d2ee052493e6b00f555741001c38a4580915b0064082800c7e02ba60ca301d6a203c80611b61de11a8d98bd02c84b4e6049a34f3a84f44699621332cc12508404133401232da38c0c191ca08141ebb089018b3eb130183a3c0582d84bb95e2132b118c006d608050147a514b02851551c6265e45cf7128b4b00b008d2925a40cf03190c24885ddc6
private def patch12 := 0x2a30638a02d15be5c4095cd617d01748fcc0816aa1dd5803ba16c9e09487724c0b2b7e0e68500c3f6902a3e013d402b111d910a478962f8a8805013c0f81cf8be02c4d4ae104f61f29982690db66421e58fdf2191c96040046152812022f9fa6b008ea008a0062e77ed2015c8265f022713878422ea0489e05aae58ef08377a6b581b432e3402859694f4069c8325601ab79424816db7627406012358e118e62ef7032263692820596e5b810a063a7a00a8ecc56033e5ec4d0499b1b84c0ed5189d8064880de6028c1d93981db9d429c02b984b88020c016a503233eec9007babc7b80a7074c660702658c208b11274204cfaf24c98d60df8bc0246c2824098614f2a8151a6242008c55d08802b6bcc3200ef5ec4e81901bf16c02a57514e118e72e1f031925a9a0132a145e805e8b1c1810f8a7d38
private def patch20 := 0x204c1a4bc3089efb70005458fd4027a8e10180f98c5f1023ba6320a10e933456023c31bd3849dcb74101168195940568e769902dc8964b09ce38d84400422a31a0730bc279041169c0701bbbab02805d9df46c19a02380b0cc60882a00d1080cdc06ce0215607c6b303800cc73cf08466be719c0351c53e407c4abcaf1248591380008ae6a3c0845d81b00584dec5301337744881e227a3e030cc7b218069ac189f034d5ec1a84c32839dc07b5c008028084451400886ecad0d63b0749808a1ab96401cacadc003bf3ce5501cf0d46242e94df9580406b618e012b60a9b05b217446808c1681ee05f48f4c000d229931017f2352040a4cbfbd414fc8a59803721963e0102a9c4f8057d023ee047c9e10308285848c814224d13423995126a16323c0d1
private def patch28 := 0x96ce5090164c8a85c098edbd0200496ebaa02b221e13413b18e8b42a66a0c4d04dd45d030012880ee029d829f2a178e942fd0b61840b481304860f0552c90032095614674040274ea2069115a44801ca4805800e0a534f028f80ee8028a8d40900fad9cbc8213d17536044f2913701671b1c64134045a8607d6cf09e04913b08f00b11e2c9c125cd89cc0328d467902f376c0c8e5093d1c8306942ada05cad19ca0c153c6d880ef3c944401a833e3e06c09423a00997cc5500dcb926e02de87e4ec115ce5dbb0a5274a1d8015bcc35820703be10262842e7803f540c14811837708c01e93e51227f66cccd0b0a60a6502071472805034571f0081037c6a02526845784bf2d0868212ca156a274e7dc75013c05955854faec17c0345643cc14f49edae03952be1501b59d016802312cc3606ca1a55e03722647681c012028c262d762460370bcc4513283e25300daae13b804e8f6456039aac52e023c55a2884728eb94469453ea1e032ab285c02172e6f801021bf7580c20ad9e201bc10634
private def patch36 := 0x356263ac0b3a2f9ae01d1bfb420120595a801a4037d1414f024ac7023a1359a80665e55020a0a60c300c8d3ed0201ac054c8c12bd2b9b409cc40070018584e2101419b0c40260e0e8e019861000504b50ec688062b549f0019d53dd019404789913fe430eb020fa235e8321c280be1746b8d550223690ea04c2b1e8c82259d826a18486f4a4008e7720382218211780ef042c0e1534146b1004b76800855425e93c2e5871bbe01dc6f6ad017a6ba98041ab7e10844e9b88c410609da5e010f5950d819c28048c2eec95a0a074c1855d0b58290dc01e68b70c00db50d8201326bdd4d00c54e10505c880b27c459572258061849582033829e83819c0ef4bc08eca5406037440a32134628811002827b6c40bec252f606403592c02dd132c200878c58d0060150214007ead111
private def patch44 := 0x6c193f56c14713f3ce01cf13a9e00a55c5c805dd3c59640df63306208e0782db151a5121c055d46f4e00e0dde410027314df8151904cc58104c68298068e380741086d1efb050009e4b908c868da40c717b50c04b6f904108ac814618204aaa4bc31fc4e2a2027ef9d000b4f65eb7821aa141b42ed51dbaa18c42200311d374e6480ad05bbcc103cbd20e17c285c84041c2723b81ab2d42840f550d1480562c55560bdf3ce37813b3393b04cc10dbaa0224d1d4933724885b81f18861dc0d14db3840546b4930003f28d4901582c43c409956e1cc12e8bd16f012e548ee8023b163a402698d87e36d024c10021419910806224a7600a8d2217a058c049b8033c1ea1500328c08e80a511707e1084a554b
private def patch52 := 0x153caa43c1065cec7c1926ec0eb092699601826e3293e44d2a1736a0896e059c09638473c84b838ec0c130d8c038033d2311e0d0a44497015ec465dc045649940072cf714e04285b517025eaa53b0531d3115402f7170d608463a1a505691c8bd0313496c1026fa6dea10c604a456825287805004808fe540506e818802dc75c0780332d8b100fa826c6003fef2084017828d8100e9bc80d803ede623000ae86ad40acf599088df48a87942bf8b3d141096ec87102780055d00d139328c070d39cf004f2d291400ec4ab4b820203e5300da15808a07c64d9070b480e4f60444102a84246c4054202ded2044032e46aae81c01df3040959768be0238cb40702ef4f4508035b261542da08b83c16ea07448024d015108529a006c40bc051b3a057675169035a0a80b00d1ac4030092117abe06321692f012d52aa6016a98f4c8056951a02064a32474
private def patch60 := 0x14da6dc21022d3907940a0640b3c0ade5dc62009c922f9004ac987380371bb66c1aa846d520d45234c0044ec8e6c00e56032c21998b9cd8023c6438d82939b63840f91a644803dce1ad2041569a8a066a9eb1640db59d4420600d423a04040f33c820cad157812bc99a040938678d202cb587480502bea478081c7a60e101af09a2043024ce1044eacfaa401d87462226d4b896b032a68418852a38647c29543cdb004044c2cb0083758600066b696b0269520512042cd842c034d376e50538aaf6f40d60ab364179c1a420138939c4c04d6b121d40b14d53b632647aa4401b63131e00742f43940c84f1120113abc0af027b4f05b054625b3e008ed5004003e0ae88c0a6049c968157196628416836472065c06001
private def patch68 := 0x15e429de8167c7000845f209cf0219924523039280c3f0a6aa741a402422fa1413bb1506e02578782802392d321c139c9b89009188f00c000484c5f02169338c008e9e12ee010afc0b80918744ea8173019b442585eb12c047ec5214025772c11861393f4540c34a44f802e8892b002d868e038139a3e9b845219e36007ea314ee018a6c67480e32688ec046c9ed4806ac9c820000f6b47201e38ef3200f40231540242b75dc09fb51af801ae12566c06cd920a617542a4a40373096b4059b19b56c4c9d160a0065c768fa01d24fcc00dae09202c03010340a130c5821b030532c6e84282db0d80ce03182e32689c975
private def patch76 := 0xbca25c22297a85a8a04581777c82770c496427a871f5c080ef40aa04bb3f71900e53acaec0eb9e225414bcceade00b7749588009c6925012156e080069e3030002587ee850222ab32a012c05407c007ab62cc148908a5706280a66780c8ca5d64090e1285902e410b6785c11619a827eddb9d8045c26ae3092f69706020aa0a07c1100659be17a8964f6001d6ceed02098585d806ec8fda403b6da94d03b543ea4012eb573680d012a3361380212a601cc2e53e0126afa3742ef806080001e9522f03554024600682168682555730ac05d0800da032e3222688cb2b53f0045d691a0028006e2f
private def patch84 := 0x8acc869140e0e398941a0cca400048466d130856b4ed4020225e8340084c732a23bd7b65b028e0eb258008a1bbbe09fa5ac9200fa5a790818b3d2598041e14abc09b43d4b0085c76b2706559535445205131940050c92b903a8698200548ba73f011f85c936080a551f303296a04d05f3a83090106cad2ea080c86902029c6fa4982280c62b42651d69ec15f6c8c11005a3c55d854d967a2406251252a003ce5c18000a6f4a30174b032c00d254d0de070a5dda00be5056678588a9c3940c794d00a00eec991d02405ec4780a42fa5b00e843394406e8560ff01be6082f81960ba6480dd826856032e32e4a00e05f62488b6ae3244086d1db1412fa99196008e26b1680092d00502aa5021ac25a077c0f
private def patch92 := 0xb3838447042d8342281de4512cc54286545000cc8ff98120484b2280ce2eccfc08fd78e4c0820ecc070ce15201b823ab3f1e013f8e527a139d0edd7011c74b5a818541b22c33911500209d030d89050521e1c05d73a743c0a7a0c9d209ec3441b0abb8225002780fe1182e7191420068cb8a6602a865f38897a3b55040ea9a128807d8a496e010e1019001f49bb7e8053dd7a842262c5e4b02d56cc3a84410eebcc05a15b4ee0446ce5a40bcf3a4078c7e3722a80ac18707c17446c54d039510cd485f08291a000a5af8340410c880000fb3133b0061b3a0f00c452f97402b883a3501b6522e6015f877840027141bdc06ca5d8d3035c34a3281498cc8402381870da151ca4c4708625ee6800d82d52780ce039a6a111ebb0930b2b03ca008af2995b848fd4804e15e45e4da
private def patch100 := 0x21ebb87581460e04060682f227e054f014560085c6477c0b4df2496160a4cb5c0529296500946a5fcf4442e400a429181226d04f925e80089842675c0e8dd28e817a6d8d45016d86c30813c297b5c101122b7a0564e098109097ae7d822c0b341c031c8ee08034af0c700aeb6766a0d573195e84f5cf5a4e181c0fcf9107c6fa9d017a2ce5a40b00e7c7a06fa599bf00fd2315a013a31a0208c314f2300580a7d5d019b5c8d985de8120dc279127c1005409f13009516260380c60f097805815233e122cc0c8c23160dad008ee2aa4fc09cd2d2081152b9c1300265c84a80a72b6480072d5a122054a3a5b6026c46c8c001812c8a000e96194a32883ba20
private def patch108 := 0xe7c189a3406da6d11a09ecd20090cb66e65c8076c549b40abe4a1a6006a8bf9a04217749086a903d0cc034e46a781936bfd4c09a17455d808fc761d452d95306404b50f12d085b85ef78209b1d7384a1a178c0131713007045855eac81a739a60c09860224e04f45c31511b180864824a12d42c312c77bce00c2b86bc088e631430558b8e088517c9785414da7f690006075e2901dc2444bc0dc88ec40021adbd7a13a94c82e80b0b416b827fdb384607fa054f403495361c001c36b02409599283210ccc41bf02785f64c852e25a7d40c754308a013c03a9e00ec3eb2e8ddb08001807510ac4401a89a609038225e5681af1890d407816b17206845c8250b4f1ce35897780465c0c10e70a412a4b28450a433fac400701bb81c2325648f004c092c97
private def patch116 := 0x53c2d10d8a283f321c129589c40156f1a9d80d701846600f74a447c06663fb6008e807acf042e6491380884607642db9645c00a246f1310b4c3939a0e083a010008ea1188807c2cd06f10f24e7830090a63bc04e755a3aa0068fd89608037030409273896180d19a290e0290bda7a043e3920601b3a7f760300c1fb82039eea82b002e72abe81862a57c80df56314e06e433e3c03a75165505dba6f1900e6c47c14070a1aa05039a206f085e31f706c0bbd153ee27368c0290b5a3fabd81ee89f0480d05301a401cac4138013347514814f9b17b80e44679201224b319c0239598780123258690011c69cd404286b207031436289816ea390d003b56a25e16205715209b91251d80d12d30dc2844dd3dc05fc7d44901105ce26806baa65940b90d7268041ca44ef03441dc3a002f2dd29400b02447e10426f20a
private def patch124 := 0xa6aa40d009c098426820e3e85641480c340403a12bce70b9f824bd8233265a640d9cb5ea00748eb5fb02e2011b8026289e93828c225b7c09caa040e11d48ba6a802640c7cc01e51d67a0628f64f5003166168002f42d45c05860597420e497b02023b726e802488560cc0a7978c9a0532e64ce041c3b0b981f52971b00b511650208c42b4601a02726b001d88fe8b82df54f334005a1fafe025a4d93980c83944ac0f950fa3011f8ed0390bbd49875014d3453200e41142dc282a3106913450611505d02420d421e0e654a32a80a29e032537ada007233e32426d59603a11e08fa3209026503b81201668dc09484647406be63ca203572086481b506304c0c44d4a1c06b63a42412734cc7c80b10a791003ad57a6014a48c5390a8c4208800952c01fc0bf4ca0b20084a6148

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover4 : goal 4 :=
  of_checked rows4 patch4 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover12 : goal 12 :=
  of_checked rows12 patch12 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover20 : goal 20 :=
  of_checked rows20 patch20 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover28 : goal 28 :=
  of_checked rows28 patch28 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover36 : goal 36 :=
  of_checked rows36 patch36 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover44 : goal 44 :=
  of_checked rows44 patch44 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover52 : goal 52 :=
  of_checked rows52 patch52 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover60 : goal 60 :=
  of_checked rows60 patch60 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover68 : goal 68 :=
  of_checked rows68 patch68 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover76 : goal 76 :=
  of_checked rows76 patch76 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover84 : goal 84 :=
  of_checked rows84 patch84 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover92 : goal 92 :=
  of_checked rows92 patch92 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover100 : goal 100 :=
  of_checked rows100 patch100 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover108 : goal 108 :=
  of_checked rows108 patch108 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover116 : goal 116 :=
  of_checked rows116 patch116 (by unfold checked; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover124 : goal 124 :=
  of_checked rows124 patch124 (by unfold checked; decide +kernel)

private def residues : List ℕ := [4, 12, 20, 28, 36, 44, 52, 60, 68, 76, 84, 92, 100, 108, 116, 124]

private theorem complete : ∀ r ∈ residues, goal r := by
  simp only [residues, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨cover4, cover12, cover20, cover28, cover36, cover44, cover52, cover60, cover68, cover76, cover84, cover92, cover100, cover108, cover116, cover124⟩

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
