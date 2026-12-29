import OMAStatements.S_mo_156846_c2

namespace OMA.P_mo_156846_c2

open OMA.S_mo_156846_c2 Matrix Finset

lemma H_zero (p : ℕ) : H p 0 = 0 := by simp [H]

lemma H_succ (p m : ℕ) : H p (m + 1) = H p m + 1 / ((m : ℝ) + 1) ^ p := by
  unfold H
  rw [Finset.sum_Icc_succ_top (by omega)]
  push_cast
  rfl

lemma C_sum (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℝ) / ((i : ℝ) + 1)
    = (n : ℝ) + 1 - H 1 n - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [H_zero]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, H_succ]
    push_cast
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

lemma C_eq (n : ℕ) : C n = 2 / ((n : ℝ) * ((n : ℝ) + 1)) *
    ((n : ℝ) + 1 - H 1 n - 1 / ((n : ℝ) + 1)) := by
  rw [C, C_sum]

lemma row_sum (n i : ℕ) (hi : i < n) (g : ℕ → ℝ) :
    ∑ j : Fin n, (if n ≤ i + (j : ℕ) + 1 then 1 / ((i : ℝ) + 1) else 0) * g ((j : ℕ) + 1)
      = (∑ l ∈ range (i + 1), g (n - l)) / ((i : ℝ) + 1) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j => (if n ≤ i + j + 1 then 1 / ((i : ℝ) + 1) else 0) * g (j + 1)) n,
    ← Finset.sum_range_reflect, Finset.sum_div]
  symm
  rw [← Finset.sum_subset (s₁ := range (i + 1)) (s₂ := range n)]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [mem_range] at hl
    rw [if_pos (by omega), show n - 1 - l + 1 = n - l by omega]
    ring
  · intro x hx
    rw [mem_range] at *
    omega
  · intro x hx hx'
    rw [mem_range] at *
    rw [if_neg (by omega), zero_mul]

lemma step (n i : ℕ) (hi : i < n) :
    ((i : ℝ) + 1) * entry n (i + 1) - (i : ℝ) * entry n i
      = entry n (n - i) + 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) - C n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = i + m + 1 := ⟨n - i - 1, by omega⟩
  have e1 : i + m + 1 - (i + 1) = m := by omega
  have e2 : i + m + 1 - i = m + 1 := by omega
  have e3 : i + m + 1 - (m + 1) = i := by omega
  unfold entry
  rw [e2, e1, e3, C_eq]
  generalize shift (i + m + 1) = κ
  have hh : i = 0 → H 1 (i + m + 1) = H 1 m + 1 / ((m : ℝ) + 1) := by
    rintro rfl
    rw [zero_add, H_succ, pow_one]
  generalize H 1 (i + m + 1) = h at *
  simp only [H_succ]
  push_cast
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hx1 : (i : ℝ) + 1 ≠ 0 := by positivity
  have hx2 : (i : ℝ) + 2 ≠ 0 := by positivity
  have hs : (i : ℝ) + m + 1 ≠ 0 := by positivity
  have hs2 : (i : ℝ) + m + 2 ≠ 0 := by positivity
  rw [show (i : ℝ) + m + 1 + 1 - i = m + 2 by ring,
    show (i : ℝ) + m + 1 + 1 - (i + 1) = m + 1 by ring,
    show (i : ℝ) + m + 1 + 1 - (m + 1) = i + 1 by ring,
    show (i : ℝ) + m + 1 + 1 = i + m + 2 by ring,
    show (i : ℝ) + 1 + 1 = i + 2 by ring, show (m : ℝ) + 1 + 1 = m + 2 by ring]
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · have hh' := hh h0
    clear hh
    subst h0
    subst hh'
    simp only [H_zero]
    push_cast
    simp only [zero_add] at *
    field_simp
    ring
  · have hx : (i : ℝ) ≠ 0 := by positivity
    generalize H 1 i = a
    generalize H 1 m = b
    generalize H 2 i = a2
    generalize H 2 m = b2
    generalize (i : ℝ) = x at *
    generalize (m : ℝ) = y at *
    field_simp
    ring

lemma partial_sum (n i : ℕ) (hi : i ≤ n) :
    (i : ℝ) * entry n i - ∑ l ∈ range i, entry n (n - l) = (i : ℝ) / ((i : ℝ) + 1) - i * C n := by
  induction i with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := step n k (by omega)
    rw [Finset.sum_range_succ]
    push_cast
    have e : ((k : ℝ) + 1) / ((k : ℝ) + 1 + 1) = (k : ℝ) / ((k : ℝ) + 1)
        + 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      have hx1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hx2 : (k : ℝ) + 2 ≠ 0 := by positivity
      rw [show (k : ℝ) + 1 + 1 = k + 2 by ring]
      field_simp
      ring
    rw [e]
    linarith

lemma solves (n : ℕ) : (1 - P n) *ᵥ closedForm n = rhs n (C n) := by
  ext i
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  have h1 := partial_sum n ((i : ℕ) + 1) i.2
  have h2 := row_sum n i i.2 (entry n)
  have h3 : (P n *ᵥ closedForm n) i = (∑ l ∈ range ((i : ℕ) + 1), entry n (n - l)) / ((i : ℝ) + 1) := by
    rw [← h2]
    rfl
  rw [h3]
  unfold closedForm rhs
  push_cast at h1
  have hx : ((i : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hx2 : ((i : ℕ) : ℝ) + 1 + 1 ≠ 0 := by positivity
  have h4 : ∑ l ∈ range ((i : ℕ) + 1), entry n (n - l) = ((i : ℕ) + 1 : ℝ) * entry n ((i : ℕ) + 1)
      - (((i : ℕ) : ℝ) + 1) / (((i : ℕ) : ℝ) + 1 + 1) + (((i : ℕ) : ℝ) + 1) * C n := by linarith
  rw [h4]
  field_simp
  ring

/-! Sums of harmonic numbers. -/

lemma sum_H1 (n : ℕ) : ∑ i ∈ range (n + 1), H 1 i = ((n : ℝ) + 1) * H 1 n - n := by
  induction n with
  | zero => simp [H_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, H_succ]
    push_cast
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

lemma sum_H2 (n : ℕ) : ∑ i ∈ range (n + 1), H 2 i = ((n : ℝ) + 1) * H 2 n - H 1 n := by
  induction n with
  | zero => simp [H_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, H_succ, H_succ]
    push_cast
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

lemma sum_sq (n : ℕ) : ∑ i ∈ range (n + 1), H 1 i ^ 2
    = ((n : ℝ) + 1) * H 1 n ^ 2 - (2 * n + 1) * H 1 n + 2 * n := by
  induction n with
  | zero => simp [H_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, H_succ]
    push_cast
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

lemma sum_inv (n : ℕ) : ∑ i ∈ range n, 1 / ((i : ℝ) + 1) = H 1 n := by
  induction n with
  | zero => simp [H_zero]
  | succ k ih => rw [Finset.sum_range_succ, ih, H_succ, pow_one]

lemma sum_inv' (n : ℕ) : ∑ i ∈ range n, 1 / ((n : ℝ) - i) = H 1 n := by
  rw [← sum_inv, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [Nat.sub_sub, Nat.cast_sub (by omega)]
  push_cast
  congr 1
  ring

lemma conv_inv (n : ℕ) : ∑ j ∈ range n, H 1 (n - 1 - j) / ((j : ℝ) + 1) = H 1 n ^ 2 - H 2 n := by
  induction n with
  | zero => simp [H_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, show k + 1 - 1 - k = 0 by omega, H_zero, zero_div, add_zero]
    have h : ∀ j ∈ range k, H 1 (k + 1 - 1 - j) / ((j : ℝ) + 1) = H 1 (k - 1 - j) / ((j : ℝ) + 1)
        + (1 / ((k : ℝ) + 1)) * (1 / ((j : ℝ) + 1) + 1 / ((k : ℝ) - j)) := by
      intro j hj
      rw [mem_range] at hj
      obtain ⟨m, rfl⟩ : ∃ m, k = j + m + 1 := ⟨k - j - 1, by omega⟩
      rw [show j + m + 1 + 1 - 1 - j = m + 1 by omega, show j + m + 1 - 1 - j = m by omega, H_succ]
      push_cast
      rw [show (j : ℝ) + m + 1 - j = m + 1 by ring]
      have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h3 : (j : ℝ) + m + 1 + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ih, ← Finset.mul_sum,
      Finset.sum_add_distrib, sum_inv, sum_inv', H_succ, H_succ]
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

lemma conv (n : ℕ) : ∑ i ∈ range (n + 1), H 1 i * H 1 (n - i)
    = ((n : ℝ) + 1) * (H 1 n ^ 2 - H 2 n) - 2 * n * H 1 n + 2 * n := by
  induction n with
  | zero => simp [H_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, H_zero, mul_zero, add_zero]
    have h : ∀ i ∈ range (k + 1), H 1 i * H 1 (k + 1 - i)
        = H 1 i * H 1 (k - i) + H 1 i * (1 / ((k : ℝ) - i + 1)) := by
      intro i hi
      rw [mem_range] at hi
      rw [show k + 1 - i = (k - i) + 1 by omega, H_succ, Nat.cast_sub (by omega), pow_one]
      ring
    have h2 : ∑ i ∈ range (k + 1), H 1 i * (1 / ((k : ℝ) - i + 1))
        = H 1 (k + 1) ^ 2 - H 2 (k + 1) := by
      rw [← conv_inv, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [show k + 1 - 1 - i = k - i by omega, Nat.cast_sub (by omega)]
      rw [show (k : ℝ) - (k - i) + 1 = i + 1 by ring]
      ring
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ih, h2, H_succ, H_succ]
    push_cast
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

lemma refl_sum (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (n + 1), f (n - i) = ∑ i ∈ range (n + 1), f i := by
  rw [← Finset.sum_range_reflect f]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show n + 1 - 1 - i = n - i by omega]

lemma sym_sum (n : ℕ) (f : ℕ → ℝ) (hf : ∀ i ≤ n, f (n - i) = f i) :
    ∑ i ∈ range (n + 1), (i : ℝ) * f i = (n : ℝ) / 2 * ∑ i ∈ range (n + 1), f i := by
  have h := refl_sum n (fun i => (i : ℝ) * f i)
  have h2 : ∑ i ∈ range (n + 1), ((n - i : ℕ) : ℝ) * f (n - i)
      = ∑ i ∈ range (n + 1), ((n : ℝ) * f i - (i : ℝ) * f i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [hf i (by omega), Nat.cast_sub (by omega)]
    ring
  rw [h2, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  linarith

lemma frac_sum (n : ℕ) : ∑ i ∈ range (n + 1), (i : ℝ) / ((n : ℝ) + 1 - i)
    = ((n : ℝ) + 1) * H 1 (n + 1) - (n + 1) := by
  have h := sum_inv' (n + 1)
  rw [← h, Finset.mul_sum]
  have : ((n : ℝ) + 1) = ∑ i ∈ range (n + 1), (1 : ℝ) := by simp
  have e : ∀ x : ℝ, x - ((n : ℝ) + 1) = x - ∑ i ∈ range (n + 1), (1 : ℝ) := fun x => by rw [← this]
  rw [e, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  push_cast
  have h1 : (i : ℝ) + 1 ≤ n + 1 := by exact_mod_cast hi
  have h2 : (n : ℝ) + 1 - i ≠ 0 := by intro h; linarith
  field_simp
  ring

lemma normal (n : ℕ) (hn : 1 ≤ n) : weight n ⬝ᵥ closedForm n = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h0 : weight n ⬝ᵥ closedForm n = ∑ i ∈ range (n + 1), (i : ℝ) * entry n i := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [← Fin.sum_univ_eq_sum_range (fun i => ((i + 1 : ℕ) : ℝ) * entry n (i + 1)) n]
    simp only [dotProduct, weight, closedForm]
    push_cast
    rfl
  have h1 : ∀ i ∈ range (n + 1), (i : ℝ) * entry n i =
      1 - 1 / ((i : ℝ) + 1) - 1 / ((n : ℝ) + 1) * ((i : ℝ) / ((n : ℝ) + 1 - i))
      - 1 / (n : ℝ) * (H 1 n + H 1 i - H 1 (n - i))
      - C n / 2 * ((i : ℝ) * (H 1 i + H 1 (n - i)))
      + 1 / (2 * (n : ℝ) * ((n : ℝ) + 1)) *
        ((i : ℝ) * ((H 1 i - H 1 (n - i)) ^ 2 + H 2 i + H 2 (n - i)))
      + shift n * ((i : ℝ) * 1) := by
    intro i hi
    rw [mem_range] at hi
    have h1 : (i : ℝ) + 1 ≤ n + 1 := by exact_mod_cast hi
    have h2 : (n : ℝ) + 1 - i ≠ 0 := by intro h; linarith
    have h3 : (i : ℝ) + 1 ≠ 0 := by positivity
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      simp [H_zero]
    · have hx : (i : ℝ) ≠ 0 := by positivity
      unfold entry
      field_simp
      ring
  have s1 : ∑ i ∈ range (n + 1), (H 1 i + H 1 (n - i)) = 2 * (((n : ℝ) + 1) * H 1 n - n) := by
    rw [Finset.sum_add_distrib, refl_sum n (H 1), sum_H1]; ring
  have s2 : ∑ i ∈ range (n + 1), ((H 1 i - H 1 (n - i)) ^ 2 + H 2 i + H 2 (n - i))
      = 4 * (((n : ℝ) + 1) * H 2 n - H 1 n) := by
    have : ∀ i ∈ range (n + 1), (H 1 i - H 1 (n - i)) ^ 2 + H 2 i + H 2 (n - i)
        = H 1 i ^ 2 + H 1 (n - i) ^ 2 - 2 * (H 1 i * H 1 (n - i)) + H 2 i + H 2 (n - i) := by
      intro i _; ring
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [refl_sum n (H 2), refl_sum n (fun i => H 1 i ^ 2), sum_sq, sum_H2, conv]
    ring
  have s3 : ∑ i ∈ range (n + 1), (H 1 n + H 1 i - H 1 (n - i)) = ((n : ℝ) + 1) * H 1 n := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, refl_sum n (H 1)]
    simp
  have s4 := sum_inv (n + 1)
  have r : ∀ i ≤ n, n - (n - i) = i := fun i hi => by omega
  rw [h0, Finset.sum_congr rfl h1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sym_sum n (fun i => H 1 i + H 1 (n - i)) (fun i hi => by simp only [r i hi]; ring),
    sym_sum n (fun i => (H 1 i - H 1 (n - i)) ^ 2 + H 2 i + H 2 (n - i))
      (fun i hi => by simp only [r i hi]; ring),
    sym_sum n (fun _ => 1) (fun _ _ => rfl)]
  rw [s1, s2, s4, frac_sum]
  have s3' := s3
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at s3'
  rw [s3']
  rw [shift, C_eq, H_succ]
  simp only [Finset.sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-! Uniqueness, by the maximum principle. -/

lemma P_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ P n i j := by
  simp only [P, Matrix.of_apply]
  split_ifs
  · positivity
  · exact le_rfl

lemma P_row (n : ℕ) (i : Fin n) : ∑ j, P n i j = 1 := by
  have h := row_sum n i i.2 (fun _ => 1)
  simp only [mul_one, Finset.sum_const, card_range, nsmul_eq_mul] at h
  have hx : ((i : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  push_cast at h
  rw [div_self hx] at h
  exact h

lemma row_diff (n : ℕ) (v : Fin n → ℝ) (t : ℝ) (h : (1 - P n) *ᵥ v = fun _ => t) (i : Fin n) :
    ∑ j, P n i j * (v i - v j) = t := by
  have h1 := congrFun h i
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at h1
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P_row, one_mul]
  exact h1

lemma last (n : ℕ) (v : Fin n → ℝ) (i l : Fin n) (hl : (l : ℕ) + 1 = n)
    (h0 : ∀ j, v j ≤ v i) (h : ∑ j, P n i j * (v i - v j) = 0) : v l = v i := by
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (P_nonneg n i j) (sub_nonneg.2 (h0 j)))] at h
  have h1 := h l (mem_univ l)
  have h2 : P n i l ≠ 0 := by
    simp only [P, Matrix.of_apply]
    rw [if_pos (by omega)]
    positivity
  rcases mul_eq_zero.1 h1 with h3 | h3
  · exact absurd h3 h2
  · linarith

lemma unique (n : ℕ) (hn : 1 ≤ n) (v : Fin n → ℝ) (t : ℝ) (h : (1 - P n) *ᵥ v = fun _ => t)
    (h' : weight n ⬝ᵥ v = 0) : t = 0 ∧ v = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max v
  obtain ⟨k, hk⟩ := Finite.exists_min v
  have a1 := row_diff n v t h i
  have a2 := row_diff n v t h k
  have b1 : 0 ≤ t := by
    rw [← a1]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (P_nonneg n i j) (sub_nonneg.2 (hi j))
  have b2 : t ≤ 0 := by
    rw [← a2]
    exact Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (P_nonneg n k j) (sub_nonpos.2 (hk j))
  have ht : t = 0 := le_antisymm b2 b1
  subst ht
  let l : Fin n := ⟨n - 1, by omega⟩
  have hl : (l : ℕ) + 1 = n := by simp only [l]; omega
  have c1 := last n v i l hl hi a1
  have c2 := last n (fun j => - v j) k l hl (fun j => neg_le_neg (hk j)) (by
    have : ∀ j ∈ (univ : Finset (Fin n)), P n k j * (- v k - - v j) = - (P n k j * (v k - v j)) := by
      intro j _; ring
    rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib, a2, neg_zero])
  have c3 : ∀ j, v j = v l := fun j => by
    have := hi j
    have := hk j
    linarith
  have hv : v l = 0 := by
    have e : weight n ⬝ᵥ v = (∑ j, weight n j) * v l := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [c3 j]
    have pos : 0 < ∑ j, weight n j :=
      Finset.sum_pos (fun j _ => by unfold weight; positivity) univ_nonempty
    rw [e] at h'
    exact (mul_eq_zero.1 h').resolve_left pos.ne'
  exact ⟨rfl, funext fun j => by rw [c3 j, hv]; rfl⟩

end OMA.P_mo_156846_c2

open OMA.S_mo_156846_c2 OMA.P_mo_156846_c2 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_156846_c2.main := by
  intro n hn c w
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : (1 - P n) *ᵥ (w - closedForm n) = fun _ => C n - c := by
      rw [Matrix.mulVec_sub, h1, solves]
      ext i
      simp only [Pi.sub_apply, rhs]
      ring
    have h4 : weight n ⬝ᵥ (w - closedForm n) = 0 := by
      rw [dotProduct_sub, h2, normal n hn, sub_zero]
    obtain ⟨h5, h6⟩ := unique n hn _ _ h3 h4
    exact ⟨by linarith, sub_eq_zero.1 h6⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨solves n, normal n hn⟩
