import OMAReductions.R_Erdos1049_erdos_1049_R1_H2_R3

/-!
# Erdos1049.erdos_1049.R1.H2.R3.H1: rational moment kernel construction

With `V = r ^ ((m + 1) ^ 2) / (1 - r ^ ((m + 1) ^ 2))`, put
`A = (V + 1) ∏ (1 - r ^ (i + 1) X) - V ∏ (1 - X / r ^ i)`, a polynomial of degree at most `m`.
Lagrange interpolation of `A` at the nodes `r ^ (-(k + 1))` gives the coefficients of `P`.
-/

open Polynomial Finset in
theorem OMA.solution : OMA.R_Erdos1049_erdos_1049_R1_H2_R3.H1 :=
by
  intro r hr0 hr1 m
  have h1 {n : ℕ} (h : n ≠ 0) : 1 - r^n ≠ 0 := sub_ne_zero.2 (pow_lt_one₀ hr0.le hr1 h).ne'
  set V := r^((m+1)^2) / (1 - r^((m+1)^2)) with hV
  have hr := hr0.ne'
  have hA (w) (b : ℕ → ℚ) : (C w * ∏ i ∈ range (m+1), (1 - C (b i) * X)).natDegree ≤ m+1 ∧
      (C w * ∏ i ∈ range (m+1), (1 - C (b i) * X)).coeff (m+1) = w * ∏ i ∈ range (m+1), -b i := by
    have h (i) : (1 - C (b i) * X).natDegree ≤ 1 := by compute_degree
    refine ⟨(natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ((sum_le_sum fun i _ => h i).trans (by simp))), ?_⟩
    have := coeff_prod_of_natDegree_le (s := range (m+1)) _ 1 fun i _ => h i
    simp [coeff_one] at this
    rw [coeff_C_mul, this]
  let A := C (V+1) * ∏ i ∈ range (m+1), (1 - C (r^(i+1)) * X) -
    C V * ∏ i ∈ range (m+1), (1 - C (r^i)⁻¹ * X)
  have hd : A.natDegree ≤ m := by
    refine natDegree_le_pred (n := m+1) ((natDegree_sub_le_of_le (hA _ _).1 (hA _ _).1).trans (max_self _).le) ?_
    have hN (n : ℕ) : ∏ i ∈ range n, (r^(i+1) * r^i) = r^(n^2) := by
      induction n <;> simp [prod_range_succ, *]
      ring
    have : (V+1) * ∏ i ∈ range (m+1), r^(i+1) = V * (∏ i ∈ range (m+1), r^i)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (prod_ne_zero_iff.2 fun i _ => pow_ne_zero i hr), mul_assoc, ← prod_mul_distrib, hN, hV]
      field_simp [h1 (pow_ne_zero 2 m.succ_ne_zero)]
      ring
    rw [coeff_sub, (hA _ _).2, (hA _ _).2]
    simp only [prod_neg, prod_inv_distrib, card_range]
    linear_combination (-1)^(m+1) * this
  let v := fun k : ℕ => (r^(k+1))⁻¹
  let c := fun k => A.eval (v k) * (Lagrange.basis (range (m+1)) v k).eval 0
  have hL (x : ℚ) : A.eval x = ∑ k ∈ range (m+1), c k * ∏ i ∈ (range (m+1)).erase k, (1 - r^(i+1) * x) := by
    conv_lhs => rw [Lagrange.eq_interpolate (f := A) (s := range (m+1)) (v := v) (fun i _ j _ h => by simpa using pow_right_injective₀ hr0 hr1.ne (inv_injective h)) (degree_le_natDegree.trans_lt (by rw [card_range]; exact_mod_cast Nat.lt_succ_of_le hd)), Lagrange.interpolate_apply, eval_finsetSum]
    refine sum_congr rfl fun k _ => ?_
    simp only [c, eval_mul, eval_C, mul_assoc, Lagrange.basis, eval_prod, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    simp only [Lagrange.basisDivisor, v, eval_mul, eval_C, eval_sub, eval_X, mul_assoc]
    congr 1
    field_simp
    ring
  have hc : ∑ k ∈ range (m+1), c k = 1 := by
    simpa [A, eval_prod] using (hL 0).symm
  have hm (j) (hj : j ∈ range (m+1)) : ∑ k ∈ range (m+1), c k * (r^(j+k+1) / (1 - r^(j+k+1))) = V := by
    have hD (i : ℕ) : 1 - r^(i+1) * r^j ≠ 0 := by
      rw [← pow_add]; exact h1 (by omega)
    have (k : ℕ) : c k * (r^(j+k+1) / (1 - r^(j+k+1))) = c k / (1 - r^(k+1) * r^j) - c k := by
      have := h1 (j+k).succ_ne_zero
      rw [← pow_add, show k+1+j = j+k+1 by omega]
      field_simp
      ring
    rw [sum_congr rfl fun k _ => this k, sum_sub_distrib, hc, sub_eq_iff_eq_add]
    apply mul_left_cancel₀ (prod_ne_zero_iff.2 fun i _ => hD i : ∏ i ∈ range (m+1), (1 - r^(i+1) * r^j) ≠ 0)
    rw [mul_sum]
    trans A.eval (r^j)
    · rw [hL]
      refine sum_congr rfl fun k hk => ?_
      rw [← mul_prod_erase _ _ hk]
      field_simp [hD k]
    · have : ∏ i ∈ range (m+1), (1 - (r^i)⁻¹ * r^j) = 0 := prod_eq_zero hj (by simp [hr])
      simp [A, eval_prod, this]
      ring
  let P := ∑ k ∈ range (m+1), monomial k (c k)
  have hP : P.eval 1 = 1 := by simp [P, eval_finsetSum, hc]
  obtain ⟨B, hB⟩ := X_sub_C_dvd_sub_C_eval (a := (1:ℚ)) (p := P^2)
  rw [eval_pow, hP, one_pow, map_one] at hB
  refine ⟨P, B, natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_monomial_le _).trans (mem_range_succ_iff.1 hk), hP, by linear_combination hB, ?_⟩
  change lsum (fun k => LinearMap.mulRight ℚ (r^(k+1) / (1 - r^(k+1)))) (P^2) = V
  simp only [sq, P, sum_mul_sum, monomial_mul_monomial, map_sum, lsum_apply, zero_mul,
    sum_monomial_index, LinearMap.mulRight_apply, mul_assoc, ← mul_sum]
  rw [sum_congr rfl fun j hj => congrArg (c j * ·) (hm j hj), ← sum_mul, hc, one_mul]
