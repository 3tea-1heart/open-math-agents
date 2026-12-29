import OMAStatements.S_mo_163302

section

open Complex Real Polynomial Filter Topology

/-- The q-Pochhammer partial product. -/
noncomputable def pp (q : ℂ) (m : ℕ) : ℂ := ∏ i ∈ Finset.range m, (1 - q ^ (i + 1))

/-- q-binomial coefficients from the functional equation of the product. -/
lemma coeff_rec (q : ℂ) (N : ℕ) (Q : ℂ[X]) (h : Q.comp (C q * X) * (1 + X) = Q * (1 + C (q ^ N) * X))
    (h0 : Q.coeff 0 = 1) : ∀ k ≤ N, Q.coeff k * pp q k * pp q (N - k) = q ^ k.choose 2 * pp q N := by
  intro k
  induction k with
  | zero => simp [pp, h0]
  | succ k ih =>
    intro hk
    obtain ⟨r, rfl⟩ : ∃ r, N = k + 1 + r := ⟨N - (k + 1), by omega⟩
    have e := congrArg (coeff · (k + 1)) h
    simp only [mul_add, mul_one, coeff_add, ← mul_assoc, coeff_mul_X, coeff_mul_C, comp_C_mul_X_coeff] at e
    have ih := ih (by omega)
    have s : ∀ m, pp q (m + 1) = pp q m * (1 - q ^ (m + 1)) := fun m => Finset.prod_range_succ _ _
    rw [show k + 1 + r - k = r + 1 by omega, s r] at ih
    rw [show k + 1 + r - (k + 1) = r by omega, s k, Nat.choose_succ_succ, Nat.choose_one_right, pow_add]
    linear_combination q ^ k * ih - pp q k * pp q r * e

lemma shift_prod (q x : ℂ) (hq : q ≠ 0) (hx : x ≠ 0) (n : ℕ) :
    q ^ (n + 1).choose 2 * ∏ i ∈ Finset.range (2 * n), (1 + x * (q ^ n)⁻¹ * q ^ i) =
      x ^ n * ∏ i ∈ Finset.range n, ((1 + x * q ^ i) * (1 + q ^ (i + 1) / x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ∀ i, x * (q ^ (n + 1))⁻¹ * q ^ (i + 1) = x * (q ^ n)⁻¹ * q ^ i := fun i => by
      field_simp
      ring
    have e2 : x * (q ^ n)⁻¹ * q ^ (2 * n) = x * q ^ n := by
      field_simp
      ring
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.prod_range_succ' _ (2 * n + 1),
      Finset.prod_range_succ _ (2 * n), Finset.prod_range_succ _ n, Nat.choose_succ_succ,
      Nat.choose_one_right]
    simp only [e]
    rw [e2, pow_zero, mul_one, pow_add]
    generalize ∏ i ∈ Finset.range (2 * n), (1 + x * (q ^ n)⁻¹ * q ^ i) = P at *
    generalize ∏ i ∈ Finset.range n, ((1 + x * q ^ i) * (1 + q ^ (i + 1) / x)) = R at *
    field_simp
    linear_combination (1 + x * q ^ n) * (q ^ (n + 1) + x) * x * ih

lemma term_id (z w : ℂ) (n m : ℕ) :
    (cexp (2 * π * I * (w + z / 2)) ^ n)⁻¹ * cexp (2 * π * I * z) ^ (n + 1).choose 2 *
      (cexp (2 * π * I * z) ^ m.choose 2 *
        (cexp (2 * π * I * (w + z / 2)) * (cexp (2 * π * I * z) ^ n)⁻¹) ^ m) =
      jacobiTheta₂_term (-n + m) w z := by
  unfold jacobiTheta₂_term
  simp only [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  push_cast [Nat.cast_choose_two]
  ring

lemma finite_theta (z w : ℂ) (hz : 0 < z.im) (n : ℕ) :
    ∏ i ∈ Finset.range n, ((1 + cexp (2 * π * I * (w + z / 2)) * cexp (2 * π * I * z) ^ i) *
        (1 + cexp (2 * π * I * z) ^ (i + 1) / cexp (2 * π * I * (w + z / 2)))) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        pp (cexp (2 * π * I * z)) (2 * n) * (pp (cexp (2 * π * I * z)) (n + k).toNat)⁻¹ *
          (pp (cexp (2 * π * I * z)) (n - k).toNat)⁻¹ * jacobiTheta₂_term k w z := by
  have ht := term_id z w n
  have hp : ∀ m, pp (cexp (2 * π * I * z)) m ≠ 0 := fun m => Finset.prod_ne_zero_iff.mpr fun i _ => by
    simpa [ModularForm.eta_q_eq_pow] using ModularForm.one_sub_eta_q_ne_zero i hz
  have hx0 := Complex.exp_ne_zero (2 * π * I * (w + z / 2))
  have hq0 := Complex.exp_ne_zero (2 * π * I * z)
  generalize cexp (2 * π * I * (w + z / 2)) = x at *
  generalize cexp (2 * π * I * z) = q at *
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ[X], Q = ∏ i ∈ Finset.range (2 * n), (1 + C (q ^ i) * X) := ⟨_, rfl⟩
  have hy : ∏ i ∈ Finset.range (2 * n), (1 + x * (q ^ n)⁻¹ * q ^ i) = Q.eval (x * (q ^ n)⁻¹) := by
    simp [hQ, eval_prod, mul_comm]
  have hd : Q.natDegree < 2 * n + 1 := by
    rw [hQ]
    exact Nat.lt_succ_of_le ((natDegree_prod_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => by compute_degree).trans (by simp)))
  rw [← mul_right_inj' (pow_ne_zero n hx0), ← shift_prod q x hq0 hx0, Int.Icc_eq_finset_map,
    Finset.sum_map, show (n + 1 - (-n : ℤ)).toNat = 2 * n + 1 by omega, hy, eval_eq_sum_range' hd,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e := coeff_rec q (2 * n) Q
    (by rw [hQ, ← Finset.prod_range_succ, Finset.prod_range_succ']; simp [prod_comp, pow_succ, mul_assoc])
    (by simp [hQ, coeff_zero_prod]) m (Finset.mem_range_succ_iff.mp hm)
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  rw [show (n + (-n + m) : ℤ).toNat = m by omega, show (n - (-n + m) : ℤ).toNat = 2 * n - m by omega, ← ht,
    show Q.coeff m = q ^ m.choose 2 * pp q (2 * n) * (pp q m)⁻¹ * (pp q (2 * n - m))⁻¹ by
      rw [← e]; field_simp [hp]]
  field_simp

lemma key_a (z u : ℂ) (hz : 0 < z.im) :
    (∏' i : ℕ, (1 - cexp (2 * π * I * u) * cexp (2 * π * I * z) ^ i)) *
      (∏' i : ℕ, (1 - cexp (2 * π * I * z) ^ (i + 1) / cexp (2 * π * I * u))) *
      (∏' i : ℕ, (1 - cexp (2 * π * I * z) ^ (i + 1))) =
      jacobiTheta₂ (u + 1 / 2 - z / 2) z := by
  have e := finite_theta z (u + 1 / 2 - z / 2) hz
  rw [show 2 * (π : ℂ) * I * (u + 1 / 2 - z / 2 + z / 2) = 2 * π * I * u + π * I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one] at e
  simp only [neg_mul, div_neg, ← sub_eq_add_neg] at e
  have hq : ‖cexp (2 * π * I * z)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨z, hz⟩
  have hP : (∏' i : ℕ, (1 - cexp (2 * π * I * z) ^ (i + 1))) ≠ 0 := by
    simpa [ModularForm.eta_q_eq_pow] using ModularForm.eta_tprod_ne_zero hz
  generalize cexp (2 * π * I * z) = q at *
  generalize cexp (2 * π * I * u) = a at *
  have m : ∀ c : ℂ, Multipliable fun i : ℕ => 1 - c * q ^ i := fun c => by
    simpa [sub_eq_add_neg] using multipliable_one_add_of_summable (f := fun i : ℕ => -(c * q ^ i))
      (by simpa using (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left ‖c‖)
  have m2 : Multipliable fun i : ℕ => 1 - q ^ (i + 1) / a := (m (q / a)).congr fun i => by ring
  have h1 : Tendsto (pp q) atTop (𝓝 (∏' i : ℕ, (1 - q ^ (i + 1)))) :=
    (ModularForm.multipliable_one_sub_pow hq).hasProd.tendsto_prod_nat
  generalize (∏' i : ℕ, (1 - q ^ (i + 1))) = P at *
  obtain ⟨A, hA⟩ := h1.norm.bddAbove_range
  obtain ⟨B, hB⟩ := (h1.inv₀ hP).norm.bddAbove_range
  have hl : ∀ j : ℤ, Tendsto (fun n : ℕ => ((n : ℤ) + j).toNat) atTop atTop := fun j =>
    tendsto_atTop_mono (fun n => by omega) (tendsto_sub_atTop_nat j.natAbs)
  have h : Tendsto (fun n => ∏ i ∈ Finset.range n, ((1 - a * q ^ i) * (1 - q ^ (i + 1) / a))) atTop
      (𝓝 (P⁻¹ * jacobiTheta₂ (u + 1 / 2 - z / 2) z)) := by
    simp_rw [e, sum_eq_tsum_indicator _ _]
    rw [jacobiTheta₂, ← tsum_mul_left]
    refine tendsto_tsum_of_dominated_convergence
      ((summable_norm_iff.mpr (hasSum_jacobiTheta₂_term _ hz).summable).mul_left (A * B * B))
      (fun k => ?_) (.of_forall fun n k => (norm_indicator_le_norm_self _ _).trans
        (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (hA ⟨_, rfl⟩) (hB ⟨_, rfl⟩))
          (hB ⟨_, rfl⟩)) le_rfl))
    rw [show P⁻¹ = P * P⁻¹ * P⁻¹ by field_simp]
    refine ((((h1.comp (tendsto_id.const_mul_atTop' two_pos)).mul ((h1.comp (hl k)).inv₀ hP)).mul
      ((h1.comp (hl (-k))).inv₀ hP)).mul_const _).congr' ?_
    filter_upwards [eventually_ge_atTop k.natAbs] with n hn
    simp [show -(n : ℤ) ≤ k ∧ k ≤ n by omega, sub_eq_add_neg]
  rw [tendsto_nhds_unique ((m a).hasProd.mul m2.hasProd).tendsto_prod_nat h]
  field_simp

theorem solution_aux : type_of% @OMA.S_mo_163302.main := by
  intro z u q q' a a' hz hq hq' ha ha'
  subst hq hq' ha ha'
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  rw [key_a z u hz, key_a (-1 / z) (u / z)
      (by simpa [neg_div, inv_neg] using UpperHalfPlane.im_inv_neg_coe_pos ⟨z, hz⟩),
    show u / z + 1 / 2 - -1 / z / 2 = (u + 1 / 2 - z / 2) / z + 1 by field_simp; ring, jacobiTheta₂_add_left,
    show u + (1 - z) / 2 = u + 1 / 2 - z / 2 by ring, jacobiTheta₂_functional_equation (u + 1 / 2 - z / 2)]
  have : (-(I * z)) ^ (1 / 2 : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, hz0]
  simp only [neg_mul, neg_div, Complex.exp_neg]
  field_simp

end

theorem OMA.solution : type_of% @OMA.S_mo_163302.main := solution_aux
