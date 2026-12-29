import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H2_R1_H2_R1

/-!
Proof of `CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H2.R3.H2.R1.H2.R1.H1`.

For each admissible `q` with `300 < q ≤ 600`, `q % 3 ≠ 2`, and `q % 16 ∉ {4, 5, 9, 11, 13}`,
the 2-adic decompositions `138 + 19683 * q = 2 ^ k * u` (`u` odd) and `3 ^ k * u = 2 ^ e * v + 1`
(`v` odd) are unique. The table `OMA_rows` records `(q, k, u, e, v, m)` for all 138 admissible `q`
in `[301, 600]` (with `m = 0` for the 3 vacuous rows where `39 + 10 * k ≤ 17 * e`, and `m ≤ 114`
for the 135 non-vacuous rows). A single linear sweep checks the decompositions and the even-step
count along the `collatzStep` orbit via a tail-recursive step counter.
-/

open CollatzConjecture

private def OMA_fastStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

private theorem OMA_fastStep_eq (n : ℕ) : OMA_fastStep n = collatzStep n := by
  unfold OMA_fastStep collatzStep
  by_cases h : n % 2 = 0
  · have he : Even n := Nat.even_iff.mpr h
    simp [h, he]
  · have he : ¬ Even n := by rw [Nat.even_iff]; exact h
    simp [h, he]

private def OMA_evAcc : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | x, m + 1, acc => OMA_evAcc (OMA_fastStep x) m (if x % 2 = 0 then acc + 1 else acc)

private theorem OMA_evAcc_add (x m acc : ℕ) :
    OMA_evAcc x m acc = OMA_evAcc x m 0 + acc := by
  induction m generalizing x acc with
  | zero => simp [OMA_evAcc]
  | succ m ih =>
    simp only [OMA_evAcc]
    rw [ih (OMA_fastStep x) (if x % 2 = 0 then acc + 1 else acc),
        ih (OMA_fastStep x) (if x % 2 = 0 then 1 else 0)]
    split_ifs <;> omega

private theorem OMA_evAcc_eq_sum (x m : ℕ) :
    OMA_evAcc x m 0 = ∑ i ∈ Finset.range m, (1 - collatzStep^[i] x % 2) := by
  induction m generalizing x with
  | zero => simp [OMA_evAcc]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
    rw [← ih (collatzStep x), ← OMA_fastStep_eq x, OMA_evAcc]
    rw [OMA_evAcc_add (OMA_fastStep x) m (if x % 2 = 0 then 1 else 0)]
    split_ifs <;> omega

private theorem OMA_evAcc_eq_card (x m : ℕ) :
    ((Finset.range m).filter (fun i => collatzStep^[i] x % 2 = 0)).card = OMA_evAcc x m 0 := by
  rw [Finset.card_filter, OMA_evAcc_eq_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> omega

private theorem OMA_pow2_mul_odd_eq {a b x y : ℕ}
    (hx : x % 2 = 1) (hy : y % 2 = 1) (h : 2 ^ a * x = 2 ^ b * y) : a = b ∧ x = y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp at h; exact ⟨rfl, h⟩
    | succ b =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at h
      omega
  | succ a ih =>
    cases b with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at h
      omega
    | succ b =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at h
      have h' : 2 ^ a * x = 2 ^ b * y := by omega
      obtain ⟨hab, hxy⟩ := ih h'
      exact ⟨congrArg Nat.succ hab, hxy⟩

private def OMA_isAdm (q : ℕ) : Bool :=
  decide (q % 3 ≠ 2) &&
    !(decide (q % 16 = 4) || decide (q % 16 = 5) || decide (q % 16 = 9) ||
      decide (q % 16 = 11) || decide (q % 16 = 13))

private def OMA_checkRow (q k u e v m : ℕ) : Bool :=
  (138 + 19683 * q == 2 ^ k * u) &&
  (u % 2 == 1) &&
  (3 ^ k * u == 2 ^ e * v + 1) &&
  (v % 2 == 1) &&
  (decide (39 + 10 * k ≤ 17 * e) ||
    decide (27 * m + 39 + 10 * k ≤ 44 * OMA_evAcc v m 0 + 17 * e))

private def OMA_checkRange : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | _, 0, _ => true
  | q, n + 1, rows =>
    if OMA_isAdm q then
      match rows with
      | [] => false
      | (q', k, u, e, v, m) :: rest =>
        (q == q') && OMA_checkRow q k u e v m && OMA_checkRange (q + 1) n rest
    else
      OMA_checkRange (q + 1) n rows

private theorem OMA_checkRange_sound :
    ∀ (n q : ℕ) (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)),
      OMA_checkRange q n rows = true →
      ∀ t, q ≤ t → t < q + n → OMA_isAdm t = true →
        ∃ k u e v m, OMA_checkRow t k u e v m = true := by
  intro n
  induction n with
  | zero =>
    intro q rows _ t h1 h2
    omega
  | succ n ih =>
    intro q rows hchk t h1 h2 hadm
    simp only [OMA_checkRange] at hchk
    by_cases hq : OMA_isAdm q = true
    · simp only [hq, ↓reduceIte] at hchk
      cases rows with
      | nil => simp at hchk
      | cons r rest =>
        rcases r with ⟨q', k, u, e, v, m⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨⟨rfl, hrow⟩, hrest⟩ := hchk
        by_cases ht : t = q
        · subst ht; exact ⟨k, u, e, v, m, hrow⟩
        · exact ih (q + 1) rest hrest t (by omega) (by omega) hadm
    · have hqf : OMA_isAdm q = false := Bool.eq_false_iff.mpr hq
      simp only [hqf, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases ht : t = q
      · subst ht; simp [hqf] at hadm
      · exact ih (q + 1) rows hchk t (by omega) (by omega) hadm

private def OMA_rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (303, 0, 5964087, 1, 2982043, 35), (304, 1, 2991885, 1, 4487827, 15),
  (306, 5, 188223, 2, 11434547, 27), (307, 0, 6042819, 1, 3021409, 15),
  (310, 2, 1525467, 1, 6864601, 11), (312, 1, 3070617, 1, 4605925, 5),
  (316, 1, 3109983, 2, 2332487, 22), (318, 2, 1564833, 3, 1760437, 4),
  (319, 0, 6279015, 1, 3139507, 10), (321, 0, 6318381, 2, 1579595, 9),
  (322, 4, 396129, 4, 2005403, 32), (327, 0, 6436479, 1, 3218239, 48),
  (328, 1, 3228081, 1, 4842121, 28), (330, 3, 811941, 1, 10961203, 16),
  (334, 2, 1643565, 2, 3698021, 5), (336, 1, 3306813, 1, 4960219, 31),
  (337, 0, 6633309, 2, 1658327, 9), (339, 0, 6672675, 1, 3336337, 7),
  (342, 2, 1682931, 1, 7573189, 8), (343, 0, 6751407, 1, 3375703, 12),
  (346, 3, 851307, 3, 2873161, 14), (348, 1, 3424911, 2, 2568683, 45),
  (351, 0, 6908871, 1, 3454435, 7), (352, 1, 3464277, 1, 5196415, 72),
  (354, 4, 435495, 1, 17637547, 30), (355, 0, 6987603, 1, 3493801, 30),
  (358, 2, 1761663, 1, 7927483, 18), (360, 1, 3543009, 1, 5314513, 13),
  (364, 1, 3582375, 2, 2686781, 4), (366, 2, 1801029, 2, 4052315, 20),
  (367, 0, 7223799, 1, 3611899, 48), (369, 0, 7263165, 2, 1815791, 63),
  (370, 5, 227589, 1, 27652063, 36), (375, 0, 7381263, 1, 3690631, 12),
  (376, 1, 3700473, 1, 5550709, 5), (378, 3, 930039, 2, 6277763, 10),
  (382, 2, 1879761, 3, 2114731, 11), (384, 1, 3779205, 1, 5668807, 23),
  (385, 0, 7578093, 2, 1894523, 14), (387, 0, 7617459, 1, 3808729, 10),
  (390, 2, 1919127, 1, 8636071, 26), (391, 0, 7696191, 1, 3848095, 85),
  (394, 3, 969405, 1, 13086967, 58), (396, 1, 3897303, 2, 2922977, 17),
  (399, 0, 7853655, 1, 3926827, 12), (400, 1, 3936669, 1, 5905003, 18),
  (402, 8, 30909, 2, 50698487, 24), (403, 0, 7932387, 1, 3966193, 7),
  (406, 2, 1997859, 1, 8990365, 29), (408, 1, 4015401, 1, 6023101, 46),
  (412, 1, 4054767, 2, 3041075, 9), (414, 2, 2037225, 4, 1145939, 0),
  (415, 0, 8168583, 1, 4084291, 7), (417, 0, 8207949, 2, 2051987, 6),
  (418, 4, 514227, 1, 20826193, 20), (423, 0, 8326047, 1, 4163023, 46),
  (424, 1, 4172865, 1, 6259297, 15), (426, 3, 1048137, 1, 14149849, 11),
  (430, 2, 2115957, 2, 4760903, 61), (432, 1, 4251597, 1, 6377395, 10),
  (433, 0, 8522877, 2, 2130719, 21), (435, 0, 8562243, 1, 4281121, 12),
  (438, 2, 2155323, 1, 9698953, 26), (439, 0, 8640975, 1, 4320487, 43),
  (442, 3, 1087503, 2, 7340645, 5), (444, 1, 4369695, 2, 3277271, 9),
  (447, 0, 8798439, 1, 4399219, 12), (448, 1, 4409061, 1, 6613591, 13),
  (450, 4, 553593, 3, 5605129, 31), (451, 0, 8877171, 1, 4438585, 20),
  (454, 2, 2234055, 1, 10053247, 83), (456, 1, 4487793, 1, 6731689, 49),
  (460, 1, 4527159, 2, 3395369, 17), (462, 2, 2273421, 2, 5115197, 12),
  (463, 0, 9113367, 1, 4556683, 33), (465, 0, 9152733, 2, 2288183, 47),
  (466, 6, 143319, 1, 52239775, 49), (471, 0, 9270831, 1, 4635415, 10),
  (472, 1, 4645257, 1, 6967885, 8), (474, 3, 1166235, 3, 3936043, 12),
  (478, 2, 2352153, 5, 661543, 0), (480, 1, 4723989, 1, 7085983, 36),
  (481, 0, 9467661, 2, 2366915, 6), (483, 0, 9507027, 1, 4753513, 17),
  (486, 2, 2391519, 1, 10761835, 39), (487, 0, 9585759, 1, 4792879, 108),
  (490, 3, 1205601, 1, 16275613, 16), (492, 1, 4842087, 2, 3631565, 4),
  (495, 0, 9743223, 1, 4871611, 17), (496, 1, 4881453, 1, 7322179, 13),
  (498, 5, 306321, 1, 37218001, 33), (499, 0, 9821955, 1, 4910977, 17),
  (502, 2, 2470251, 1, 11116129, 16), (504, 1, 4960185, 1, 7440277, 5),
  (508, 1, 4999551, 2, 3749663, 19), (510, 2, 2509617, 3, 2823319, 9),
  (511, 0, 10058151, 1, 5029075, 33), (513, 0, 10097517, 2, 2524379, 16),
  (514, 4, 632325, 2, 12804581, 29), (519, 0, 10215615, 1, 5107807, 25),
  (520, 1, 5117649, 1, 7676473, 41), (522, 3, 1284333, 1, 17338495, 50),
  (526, 2, 2588349, 2, 5823785, 43), (528, 1, 5196381, 1, 7794571, 20),
  (529, 0, 10412445, 2, 2603111, 24), (531, 0, 10451811, 1, 5225905, 7),
  (534, 2, 2627715, 1, 11824717, 8), (535, 0, 10530543, 1, 5265271, 12),
  (538, 3, 1323699, 5, 1116871, 0), (540, 1, 5314479, 2, 3985859, 7),
  (543, 0, 10688007, 1, 5344003, 7), (544, 1, 5353845, 1, 8030767, 39),
  (546, 4, 671691, 1, 27203485, 35), (547, 0, 10766739, 1, 5383369, 12),
  (550, 2, 2706447, 1, 12179011, 13), (552, 1, 5432577, 1, 8148865, 44),
  (556, 1, 5471943, 2, 4103957, 4), (558, 2, 2745813, 2, 6178079, 17),
  (559, 0, 11002935, 1, 5501467, 33), (561, 0, 11042301, 2, 2760575, 24),
  (562, 5, 345687, 2, 21000485, 58), (567, 0, 11160399, 1, 5580199, 28),
  (568, 1, 5590041, 1, 8385061, 5), (570, 3, 1402431, 2, 9466409, 114),
  (574, 2, 2824545, 3, 3177613, 4), (576, 1, 5668773, 1, 8503159, 15),
  (577, 0, 11357229, 2, 2839307, 9), (579, 0, 11396595, 1, 5698297, 15),
  (582, 2, 2863911, 1, 12887599, 75), (583, 0, 11475327, 1, 5737663, 74),
  (586, 3, 1441797, 1, 19464259, 22), (588, 1, 5786871, 2, 4340153, 12),
  (591, 0, 11632791, 1, 5816395, 10), (592, 1, 5826237, 1, 8739355, 23),
  (594, 6, 182685, 2, 33294341, 20), (595, 0, 11711523, 1, 5855761, 7),
  (598, 2, 2942643, 1, 13241893, 26), (600, 1, 5904969, 1, 8857453, 15)
]

private theorem OMA_table_ok : OMA_checkRange 301 300 OMA_rows = true := by
  decide +kernel

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro q k u e v hlo hhi _ h3 h16 hN hu hM hv he
  have hadm : OMA_isAdm q = true := by
    simp only [OMA_isAdm, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨h3, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h16
    exact ⟨⟨⟨⟨h16.1, h16.2.1⟩, h16.2.2.1⟩, h16.2.2.2.1⟩, h16.2.2.2.2⟩
  obtain ⟨k', u', e', v', m, hrow⟩ :=
    OMA_checkRange_sound 300 301 OMA_rows OMA_table_ok q (by omega) (by omega) hadm
  simp only [OMA_checkRow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨hN', hu'⟩, hM'⟩, hv'⟩, hineq⟩ := hrow
  have ⟨hk_eq, hu_eq⟩ := OMA_pow2_mul_odd_eq hu hu' (hN.symm.trans hN')
  subst hk_eq
  subst hu_eq
  have hpow : 2 ^ e * v = 2 ^ e' * v' := by omega
  have ⟨he_eq, hv_eq⟩ := OMA_pow2_mul_odd_eq hv hv' hpow
  subst he_eq
  subst hv_eq
  rcases hineq with hvac | hok
  · omega
  · refine ⟨m, ?_⟩
    rw [OMA_evAcc_eq_card]
    exact hok
