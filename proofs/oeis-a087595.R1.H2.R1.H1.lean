import OMAReductions.R_oeis_a087595_R1_H2_R1

-- Step oeis-a087595.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a087595.R1.H2.R1
-- Credit: @ErwinTxp
-- Source: https://oeis.org/A087595
-- For a six-digit prefix A, use A * 10^r + 1. Its difference numeral also
-- has a long zero run and ends in 1, so both numbers admit short Pocklington
-- certificates based on powers of 5. All witnesses are verified in Lean.
-- The modular powering and block checks adapt my gap proof:
-- https://github.com/lefttosolve2/open-math-agents/pull/388025

namespace DigitPairs400

open OMA.S_oeis_a087595

private def changes (l : List ℕ) : List ℕ :=
  List.zipWith (fun a b : ℕ => Int.natAbs ((a : ℤ) - (b : ℤ))) l l.tail

private theorem prefix_zeros (t : ℕ) (l : List ℕ) :
    changes (0 :: (List.replicate t 0 ++ l)) =
    List.replicate t 0 ++ changes (0 :: l) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ, List.cons_append, List.cons_append]
    exact congrArg (List.cons 0) ih

private theorem shape (A t : ℕ) (hA : 0 < A) :
    (Nat.digits 10 (A * 10^(t+2) + 1)).length = (Nat.digits 10 A).length + t + 2 ∧
    dd (A * 10^(t+2) + 1) = dd (10*A) * 10^(t+1) + 1 := by
  have he : A * 10^(t+2) + 1 = 1 + 10 * (10^(t+1)*A) := by ring
  have hd : Nat.digits 10 (A * 10^(t+2) + 1) =
      1 :: 0 :: (List.replicate t 0 ++ Nat.digits 10 A) := by
    rw [he, Nat.digits_add 10 (by decide) 1 _ (by decide) (Or.inl (by decide)),
      Nat.digits_base_pow_mul (by decide) hA, List.replicate_succ, List.cons_append]
  constructor
  · rw [hd]
    simp only [List.length_cons, List.length_append, List.length_replicate]
    omega
  · change Nat.ofDigits 10 (changes (Nat.digits 10 (A * 10^(t+2) + 1))) =
      Nat.ofDigits 10 (changes (Nat.digits 10 (10*A))) * 10^(t+1) + 1
    rw [hd, Nat.digits_base_mul (by decide) hA]
    change 1 + 10 * Nat.ofDigits 10 (changes (0 :: (List.replicate t 0 ++ Nat.digits 10 A))) = _
    rw [prefix_zeros, Nat.ofDigits_append, Nat.ofDigits_replicate_zero, List.length_replicate]
    ring

/-- Evaluate a power modulo n in base 8. The explicit fuel bound
is checked along with each use, so running out cannot prove a false fact. -/
private def mpow (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | t+1, k =>
    if k = 0 then 1 % n else
    ((mpow n a t (k/8))^8 * a^(k%8)) % n

private theorem mpow_eq (n a t k : ℕ) (hk : k < 8^t) :
    mpow n a t k = a^k % n := by
  induction t generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this, mpow]
  | succ t ih =>
    rw [mpow]
    split
    · rename_i he
      simp [he]
    · rw [pow_succ] at hk
      rw [ih (k/8) (by omega), Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      rw [← pow_mul, ← pow_add, show k/8 * 8 + k%8 = k by omega]

/-- A special case of Pocklington's criterion. Every prime factor of n
would have to exceed 5^r, by considering the order of a modulo the factor. -/
private theorem prime5 (n r a : ℕ)
    (hn : 1 < n) (hr : 0 < r) (hd : 5^r ∣ n-1) (hb : n < (5^r)^2)
    (x : ℕ) (hx : x = a^((n-1)/5) % n)
    (h5 : x^5 % n = 1) (hc : Nat.gcd n (x-1) = 1) : n.Prime := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp1 := hp.one_lt
  have hpn : p ∣ n := Nat.minFac_dvd n
  have : Fact p.Prime := ⟨hp⟩
  have hxq : (x : ZMod p) = (a : ZMod p)^((n-1)/5) := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', hx, Nat.mod_mod_of_dvd _ hpn]
  have hx5 : (x : ZMod p)^5 = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff']
    rw [← Nat.mod_mod_of_dvd _ hpn, h5]
  have hne : (x : ZMod p) ≠ 1 := by
    intro h
    rw [← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff'] at h
    have hpd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h)
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (show n.Coprime (x-1) from hc) hpn hpd)
  have hdiv : 5 ∣ n-1 := dvd_trans (dvd_pow_self _ (ne_of_gt hr)) hd
  have ha : (a : ZMod p)^(n-1) = 1 := by
    conv_lhs => rhs; rw [← Nat.div_mul_cancel hdiv]
    rw [pow_mul, ← hxq, hx5]
  have hanz : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : n-1 ≠ 0)] at ha
    exact zero_ne_one ha
  let d := orderOf (a : ZMod p)
  obtain ⟨s, hs⟩ := (show d ∣ n-1 from orderOf_dvd_of_pow_eq_one ha)
  have hns : ¬ 5 ∣ s := by
    rintro ⟨v, hv⟩
    have he : (n-1)/5 = d*v :=
      Nat.div_eq_of_eq_mul_left (by decide) (by rw [hs, hv]; ring)
    apply hne
    rw [hxq, he, pow_mul]
    exact (congrArg (fun y : ZMod p => y^v) (pow_orderOf_eq_one (a : ZMod p))).trans
      (one_pow v)
  have hpow : 5^r ∣ d := by
    rw [hs] at hd
    have hcop := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hns).pow_left r
    exact hcop.dvd_of_dvd_mul_right hd
  have hpd : d ∣ p-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hanz)
  have hle := Nat.le_of_dvd (by omega : 0 < p-1) (dvd_trans hpow hpd)
  by_contra hnot
  exact (not_le.mpr hb) ((Nat.pow_le_pow_left (show 5^r ≤ p by omega) 2).trans
    (Nat.minFac_sq_le_self (by omega) hnot))

private def good (n r a : ℕ) : Bool :=
  let x := mpow n a 450 ((n-1)/5)
  decide (1 < n ∧ 0 < r ∧ n < 8^450 ∧ 5^r ∣ n-1 ∧ n < (5^r)^2 ∧
    x^5 % n = 1 ∧ Nat.gcd n (x-1) = 1)

private theorem good_prime {n r a : ℕ} (ok : good n r a) : n.Prime := by
  unfold good at ok
  dsimp only at ok
  obtain ⟨hn, hr, hu, hd, hb, h5, hc⟩ := of_decide_eq_true ok
  exact prime5 n r a hn hr hd hb _
    (mpow_eq n a 450 _ ((Nat.div_le_self _ _).trans_lt (by omega))) h5 hc

/-- Store the six-digit prefix, the number of extra zeros, the small
difference numeral, and two bases for the primality tests. -/
private def test (n A t B a b : ℕ) : Bool :=
  decide (0 < A ∧ (Nat.digits 10 A).length + t + 2 = n ∧ dd (10*A) = B ∧
    good (A * 10^(t+2)+1) (t+2) a ∧ good (B * 10^(t+1)+1) (t+1) b)

private def existsPair (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧ (dd p).Prime

private theorem test_ok (n A t B a b : ℕ) (h : test n A t B a b) : existsPair n := by
  unfold test at h
  obtain ⟨hA, hn, hB, hp, hq⟩ := of_decide_eq_true h
  obtain ⟨hl, hdd⟩ := shape A t hA
  refine ⟨_, good_prime hp, hl.trans hn, ?_⟩
  rw [hdd, hB]
  exact good_prime hq

private def check : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, (A,t,B,a,b) :: xs => test n A t B a b && check (n+1) xs

private theorem check_ok (s : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (ok : check s L)
    (d : ℕ) (hl : s ≤ d) (hu : d < s + L.length) : existsPair d := by
  induction L generalizing s with
  | nil => simp at hu; omega
  | cons row L ih =>
    obtain ⟨A,t,B,a,b⟩ := row
    simp only [check, Bool.and_eq_true] at ok
    simp only [List.length_cons] at hu
    rcases hl.eq_or_lt with h | h
    · subst d
      exact test_ok _ _ _ _ _ _ ok.1
    · exact ih (s+1) ok.2 (by omega) (by omega)

private def rows101 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(101083, 93, 111853, 2, 7),
   (112602, 94, 14622, 2, 2),
   (103956, 95, 136416, 2, 3),
   (102795, 96, 125245, 2, 2),
   (113505, 97, 22555, 3, 2),
   (126340, 98, 143140, 3, 2),
   (122089, 99, 102819, 2, 2),
   (102642, 100, 124222, 2, 2),
   (114094, 101, 34954, 2, 2),
   (137076, 102, 247716, 2, 2)]

set_option maxRecDepth 5000 in
private theorem block101 : check 101 rows101 := by decide +kernel

private def rows111 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(101142, 103, 110322, 2, 2),
   (106026, 104, 166246, 2, 2),
   (101464, 105, 113224, 2, 2),
   (115255, 106, 43305, 2, 2),
   (157597, 107, 422427, 2, 2),
   (117328, 108, 64168, 2, 2),
   (120624, 109, 126424, 3, 2),
   (104779, 110, 143029, 2, 2),
   (116787, 111, 51117, 2, 2),
   (102219, 112, 120189, 3, 5)]

set_option maxRecDepth 5000 in
private theorem block111 : check 111 rows111 := by decide +kernel

private def rows121 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(128542, 113, 163122, 2, 2),
   (151461, 114, 443251, 2, 2),
   (111388, 115, 2508, 2, 3),
   (149305, 116, 356355, 2, 2),
   (118882, 117, 70062, 2, 2),
   (133108, 118, 202188, 2, 2),
   (116347, 119, 53137, 2, 2),
   (101691, 120, 115381, 2, 2),
   (161823, 121, 557613, 3, 3),
   (109431, 122, 195121, 2, 2)]

set_option maxRecDepth 5000 in
private theorem block121 : check 121 rows121 := by decide +kernel

private def rows131 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(102966, 123, 127306, 2, 2),
   (105631, 124, 151321, 2, 2),
   (118825, 125, 70635, 2, 2),
   (127323, 126, 154113, 3, 5),
   (132054, 127, 212514, 2, 2),
   (105648, 128, 151248, 2, 2),
   (102186, 129, 121726, 2, 2),
   (102333, 130, 121003, 2, 2),
   (109758, 131, 192238, 2, 2),
   (101277, 132, 111507, 3, 3)]

set_option maxRecDepth 5000 in
private theorem block131 : check 131 rows131 := by decide +kernel

private def rows141 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(141046, 133, 331426, 3, 2),
   (104133, 134, 143203, 2, 2),
   (118102, 135, 77122, 2, 3),
   (116989, 136, 53119, 2, 2),
   (156192, 137, 415872, 2, 2),
   (136495, 138, 232545, 2, 2),
   (129402, 139, 175422, 3, 2),
   (124455, 140, 120105, 2, 2),
   (101295, 141, 111745, 2, 2),
   (154392, 142, 411672, 2, 2)]

set_option maxRecDepth 5000 in
private theorem block141 : check 141 rows141 := by decide +kernel

private def rows151 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(102754, 143, 125214, 3, 2),
   (107928, 144, 172768, 2, 2),
   (112924, 145, 17724, 2, 2),
   (137425, 146, 243235, 3, 2),
   (102294, 147, 120754, 2, 2),
   (108024, 148, 188224, 2, 7),
   (124846, 149, 124426, 2, 2),
   (148489, 150, 344419, 3, 2),
   (102706, 151, 125766, 2, 2),
   (102606, 152, 124666, 2, 2)]

set_option maxRecDepth 5000 in
private theorem block151 : check 151 rows151 := by decide +kernel

private def rows161 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(224769, 153, 23139, 2, 3),
   (127561, 154, 152151, 3, 3),
   (113485, 155, 21435, 2, 2),
   (149034, 156, 359314, 2, 2),
   (120855, 157, 128305, 2, 2),
   (110466, 158, 14206, 2, 2),
   (139018, 159, 269178, 2, 2),
   (143641, 160, 313231, 2, 3),
   (123423, 161, 111213, 2, 2),
   (197122, 162, 826102, 3, 2)]

set_option maxRecDepth 5000 in
private theorem block161 : check 161 rows161 := by decide +kernel

private def rows171 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(104736, 163, 143436, 2, 2),
   (208000, 164, 288000, 2, 2),
   (100677, 165, 106107, 2, 2),
   (128137, 166, 167247, 2, 2),
   (100062, 167, 100642, 2, 2),
   (104425, 168, 140235, 2, 2),
   (135018, 169, 225178, 2, 2),
   (143994, 170, 316054, 2, 5),
   (120405, 171, 124455, 2, 2),
   (128742, 172, 161322, 2, 2)]

set_option maxRecDepth 5000 in
private theorem block171 : check 171 rows171 := by decide +kernel

private def rows181 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(113302, 173, 20322, 2, 2),
   (130584, 174, 235344, 3, 2),
   (143667, 175, 313017, 2, 2),
   (196387, 176, 833517, 2, 2),
   (105451, 177, 151141, 3, 2),
   (105037, 178, 155347, 2, 2),
   (140070, 179, 340770, 2, 5),
   (104931, 180, 145621, 2, 2),
   (147636, 181, 331336, 2, 2),
   (100419, 182, 104389, 3, 3)]

set_option maxRecDepth 5000 in
private theorem block181 : check 181 rows181 := by decide +kernel

private def rows191 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(102186, 183, 121726, 2, 2),
   (238950, 184, 151450, 2, 2),
   (113373, 185, 20443, 2, 2),
   (104176, 186, 143616, 2, 2),
   (153313, 187, 420223, 2, 2),
   (152179, 188, 431629, 5, 2),
   (107577, 189, 172207, 2, 3),
   (144079, 190, 304729, 2, 2),
   (107283, 191, 175653, 2, 2),
   (127762, 192, 150142, 2, 2)]

set_option maxRecDepth 5000 in
private theorem block191 : check 191 rows191 := by decide +kernel

private def rows201 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(174264, 193, 632424, 2, 2),
   (115549, 194, 40159, 2, 2),
   (136876, 195, 232116, 3, 2),
   (145065, 196, 315615, 3, 2),
   (161211, 197, 551101, 2, 2),
   (103761, 198, 134151, 2, 2),
   (107035, 199, 177325, 3, 3),
   (102766, 200, 125106, 2, 3),
   (102403, 201, 122433, 2, 2),
   (179989, 202, 620119, 2, 3)]

set_option maxRecDepth 5000 in
private theorem block201 : check 201 rows201 := by decide +kernel

private def rows211 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(112657, 203, 14127, 2, 3),
   (142093, 204, 322963, 2, 3),
   (152770, 205, 435070, 2, 3),
   (127884, 206, 151044, 2, 2),
   (124629, 207, 122479, 2, 2),
   (107382, 208, 174562, 2, 2),
   (175560, 209, 620160, 2, 2),
   (157239, 210, 425169, 2, 2),
   (113386, 211, 20526, 2, 2),
   (123040, 212, 113440, 3, 2)]

set_option maxRecDepth 5000 in
private theorem block211 : check 211 rows211 := by decide +kernel

private def rows221 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(118078, 213, 78718, 2, 2),
   (123673, 214, 113143, 2, 2),
   (118663, 215, 72033, 2, 2),
   (129567, 216, 174117, 2, 2),
   (101356, 217, 112216, 2, 2),
   (142153, 218, 321423, 2, 2),
   (142263, 219, 320433, 2, 2),
   (172278, 220, 650518, 3, 2),
   (109659, 221, 193149, 3, 3),
   (128532, 222, 163212, 3, 2)]

set_option maxRecDepth 5000 in
private theorem block221 : check 221 rows221 := by decide +kernel

private def rows231 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(145242, 223, 313222, 2, 2),
   (177010, 224, 607110, 3, 2),
   (167583, 225, 512353, 3, 2),
   (149208, 226, 357288, 2, 2),
   (107965, 227, 172315, 2, 2),
   (102666, 228, 124006, 2, 3),
   (152455, 229, 432105, 2, 2),
   (126601, 230, 140611, 2, 2),
   (147558, 231, 332038, 2, 3),
   (213568, 232, 122128, 2, 3)]

set_option maxRecDepth 5000 in
private theorem block231 : check 231 rows231 := by decide +kernel

private def rows241 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(273130, 233, 542230, 3, 2),
   (106951, 234, 163441, 2, 2),
   (134907, 235, 215977, 2, 2),
   (120568, 236, 125128, 2, 2),
   (317163, 237, 266533, 2, 2),
   (129907, 238, 170977, 2, 2),
   (213840, 239, 125440, 2, 2),
   (161053, 240, 551523, 2, 2),
   (149188, 241, 358708, 2, 2),
   (209485, 242, 295435, 2, 3)]

set_option maxRecDepth 5000 in
private theorem block241 : check 241 rows241 := by decide +kernel

private def rows251 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(125656, 243, 131116, 3, 2),
   (130810, 244, 238710, 2, 2),
   (134550, 245, 211050, 2, 2),
   (234604, 246, 112644, 2, 3),
   (133084, 247, 203844, 2, 2),
   (217011, 248, 167101, 2, 2),
   (151524, 249, 444324, 3, 2),
   (216724, 250, 151524, 3, 3),
   (115167, 251, 44517, 2, 2),
   (115479, 252, 41329, 2, 2)]

set_option maxRecDepth 5000 in
private theorem block251 : check 251 rows251 := by decide +kernel

private def rows261 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(286149, 253, 625359, 2, 2),
   (166146, 254, 505326, 2, 2),
   (306327, 255, 363157, 3, 2),
   (106180, 256, 165780, 2, 3),
   (109315, 257, 196245, 3, 3),
   (201327, 258, 212157, 3, 2),
   (144550, 259, 301050, 2, 2),
   (180987, 260, 789117, 2, 2),
   (144577, 261, 301207, 2, 2),
   (334716, 262, 13656, 2, 7)]

set_option maxRecDepth 5000 in
private theorem block261 : check 261 rows261 := by decide +kernel

private def rows271 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(106251, 263, 164341, 2, 2),
   (134425, 264, 210235, 2, 3),
   (213177, 265, 122607, 3, 2),
   (128857, 266, 160327, 2, 2),
   (198294, 267, 816754, 3, 2),
   (313566, 268, 222106, 2, 3),
   (139671, 269, 263161, 3, 2),
   (112404, 270, 12444, 2, 3),
   (100741, 271, 107331, 2, 3),
   (105370, 272, 152470, 2, 2)]

set_option maxRecDepth 5000 in
private theorem block271 : check 271 rows271 := by decide +kernel

private def rows281 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(103333, 273, 130003, 2, 2),
   (108615, 274, 182545, 7, 2),
   (106834, 275, 162514, 2, 2),
   (158305, 276, 435355, 2, 2),
   (121960, 277, 118360, 2, 2),
   (157648, 278, 421248, 2, 2),
   (203967, 279, 236317, 2, 2),
   (239185, 280, 168735, 2, 2),
   (148956, 281, 341416, 2, 2),
   (212067, 282, 112617, 2, 2)]

set_option maxRecDepth 5000 in
private theorem block281 : check 281 rows281 := by decide +kernel

private def rows291 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(109648, 283, 193248, 2, 2),
   (154980, 284, 415180, 2, 5),
   (134034, 285, 214314, 3, 2),
   (124707, 286, 123777, 2, 2),
   (114835, 287, 34525, 2, 2),
   (194202, 288, 852222, 2, 2),
   (145092, 289, 315972, 2, 2),
   (139978, 290, 260218, 2, 2),
   (159813, 291, 441723, 2, 2),
   (159168, 292, 448528, 2, 2)]

set_option maxRecDepth 5000 in
private theorem block291 : check 291 rows291 := by decide +kernel

private def rows301 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(388398, 293, 505618, 2, 3),
   (391798, 294, 686218, 2, 2),
   (193762, 295, 864142, 2, 5),
   (214614, 296, 132534, 2, 2),
   (232666, 297, 114006, 3, 3),
   (141001, 298, 331011, 2, 2),
   (160285, 299, 562635, 2, 3),
   (116233, 300, 54103, 5, 2),
   (116820, 301, 52620, 2, 2),
   (351808, 302, 247888, 5, 2)]

set_option maxRecDepth 5000 in
private theorem block301 : check 301 rows301 := by decide +kernel

private def rows311 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(113104, 303, 22144, 2, 2),
   (187633, 304, 711303, 2, 2),
   (229653, 305, 73123, 2, 5),
   (100410, 306, 104310, 2, 2),
   (190770, 307, 897070, 2, 2),
   (243855, 308, 215305, 2, 2),
   (421618, 309, 215578, 3, 2),
   (259969, 310, 340339, 2, 2),
   (278974, 311, 511234, 3, 2),
   (210820, 312, 118620, 2, 2)]

set_option maxRecDepth 5000 in
private theorem block311 : check 311 rows311 := by decide +kernel

private def rows321 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(129927, 313, 170757, 2, 2),
   (283377, 314, 650407, 2, 2),
   (177106, 315, 606166, 5, 2),
   (272025, 316, 552235, 2, 2),
   (223318, 317, 10278, 2, 3),
   (366066, 318, 306606, 2, 2),
   (138285, 319, 256635, 2, 2),
   (153000, 320, 423000, 2, 2),
   (146460, 321, 322260, 2, 2),
   (130764, 322, 237124, 2, 2)]

set_option maxRecDepth 5000 in
private theorem block321 : check 321 rows321 := by decide +kernel

private def rows331 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(185508, 323, 730588, 2, 3),
   (118773, 324, 71043, 3, 2),
   (449196, 325, 58836, 2, 2),
   (397848, 326, 621448, 2, 3),
   (398749, 327, 611359, 3, 2),
   (280375, 328, 683425, 2, 2),
   (282199, 329, 661809, 3, 3),
   (123387, 330, 110517, 2, 3),
   (162903, 331, 547933, 2, 2),
   (117343, 332, 64113, 2, 2)]

set_option maxRecDepth 5000 in
private theorem block331 : check 331 rows331 := by decide +kernel

private def rows341 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(206305, 333, 263355, 2, 2),
   (162930, 334, 547630, 2, 5),
   (125937, 335, 134647, 3, 5),
   (174307, 336, 631377, 2, 2),
   (181656, 337, 775116, 2, 2),
   (189657, 338, 713127, 2, 2),
   (101617, 339, 115567, 5, 2),
   (352464, 340, 232224, 2, 2),
   (203722, 341, 234502, 5, 2),
   (193860, 342, 865260, 3, 2)]

set_option maxRecDepth 5000 in
private theorem block341 : check 341 rows341 := by decide +kernel

private def rows351 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(165534, 343, 510214, 2, 2),
   (104607, 344, 142677, 2, 3),
   (232297, 345, 110727, 2, 5),
   (108007, 346, 188077, 3, 2),
   (232797, 347, 115227, 2, 2),
   (131070, 348, 221770, 2, 3),
   (174739, 349, 633469, 3, 3),
   (137379, 350, 244429, 5, 2),
   (187794, 351, 710254, 2, 5),
   (207334, 352, 274014, 2, 2)]

set_option maxRecDepth 5000 in
private theorem block351 : check 351 rows351 := by decide +kernel

private def rows361 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(307831, 353, 371521, 5, 3),
   (108270, 354, 186570, 2, 2),
   (350508, 355, 255588, 2, 2),
   (265251, 356, 413341, 3, 2),
   (130728, 357, 237568, 2, 2),
   (109455, 358, 195105, 2, 2),
   (720093, 359, 520963, 2, 2),
   (268308, 360, 425388, 2, 2),
   (313645, 361, 223215, 2, 2),
   (125436, 362, 131136, 2, 2)]

set_option maxRecDepth 5000 in
private theorem block361 : check 361 rows361 := by decide +kernel

private def rows371 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(118572, 363, 73252, 2, 3),
   (331569, 364, 24139, 2, 3),
   (102460, 365, 122260, 2, 2),
   (310791, 366, 217281, 2, 11),
   (309025, 367, 399235, 2, 3),
   (101973, 368, 118243, 3, 2),
   (147679, 369, 331129, 2, 2),
   (269157, 370, 438427, 2, 2),
   (117013, 371, 67123, 5, 7),
   (338017, 372, 58167, 2, 2)]

set_option maxRecDepth 5000 in
private theorem block371 : check 371 rows371 := by decide +kernel

private def rows381 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(166072, 373, 506752, 2, 3),
   (401430, 374, 413130, 2, 2),
   (125175, 375, 134625, 2, 2),
   (429126, 376, 278146, 2, 2),
   (263023, 377, 433213, 2, 2),
   (211965, 378, 108315, 2, 5),
   (109540, 379, 194140, 2, 2),
   (299643, 380, 703213, 3, 2),
   (406995, 381, 463045, 2, 2),
   (225460, 382, 31260, 2, 2)]

set_option maxRecDepth 5000 in
private theorem block381 : check 381 rows381 := by decide +kernel

private def rows391 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(395364, 383, 642324, 2, 2),
   (440215, 384, 42145, 2, 2),
   (112612, 385, 14512, 2, 3),
   (209295, 386, 297745, 3, 2),
   (115645, 387, 41215, 3, 2),
   (390052, 388, 690532, 2, 2),
   (302917, 389, 327867, 2, 2),
   (338928, 390, 51768, 3, 2),
   (229320, 391, 76120, 2, 2),
   (191358, 392, 882238, 2, 3)]

set_option maxRecDepth 5000 in
private theorem block391 : check 391 rows391 := by decide +kernel

private theorem extend {s k : ℕ} {L : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (h : check s L) (hk : k = s + L.length)
    (rest : ∀ d, k ≤ d → d ≤ 400 → existsPair d) :
    ∀ d, s ≤ d → d ≤ 400 → existsPair d := by
  intro d hd hmax
  rcases lt_or_ge d k with hl | hl
  · exact check_ok s L h d hd (by omega)
  · exact rest d hl hmax

private theorem all_pairs : ∀ d, 101 ≤ d → d ≤ 400 → existsPair d := by
  refine extend (k:=111) block101 (by decide +kernel) ?_
  refine extend (k:=121) block111 (by decide +kernel) ?_
  refine extend (k:=131) block121 (by decide +kernel) ?_
  refine extend (k:=141) block131 (by decide +kernel) ?_
  refine extend (k:=151) block141 (by decide +kernel) ?_
  refine extend (k:=161) block151 (by decide +kernel) ?_
  refine extend (k:=171) block161 (by decide +kernel) ?_
  refine extend (k:=181) block171 (by decide +kernel) ?_
  refine extend (k:=191) block181 (by decide +kernel) ?_
  refine extend (k:=201) block191 (by decide +kernel) ?_
  refine extend (k:=211) block201 (by decide +kernel) ?_
  refine extend (k:=221) block211 (by decide +kernel) ?_
  refine extend (k:=231) block221 (by decide +kernel) ?_
  refine extend (k:=241) block231 (by decide +kernel) ?_
  refine extend (k:=251) block241 (by decide +kernel) ?_
  refine extend (k:=261) block251 (by decide +kernel) ?_
  refine extend (k:=271) block261 (by decide +kernel) ?_
  refine extend (k:=281) block271 (by decide +kernel) ?_
  refine extend (k:=291) block281 (by decide +kernel) ?_
  refine extend (k:=301) block291 (by decide +kernel) ?_
  refine extend (k:=311) block301 (by decide +kernel) ?_
  refine extend (k:=321) block311 (by decide +kernel) ?_
  refine extend (k:=331) block321 (by decide +kernel) ?_
  refine extend (k:=341) block331 (by decide +kernel) ?_
  refine extend (k:=351) block341 (by decide +kernel) ?_
  refine extend (k:=361) block351 (by decide +kernel) ?_
  refine extend (k:=371) block361 (by decide +kernel) ?_
  refine extend (k:=381) block371 (by decide +kernel) ?_
  refine extend (k:=391) block381 (by decide +kernel) ?_
  refine extend (k:=401) block391 (by decide +kernel) ?_
  intro d hd hu
  omega

end DigitPairs400

theorem OMA.solution : OMA.R_oeis_a087595_R1_H2_R1.H1 := by
  intro d hlo hhi
  exact DigitPairs400.all_pairs d hlo hhi
