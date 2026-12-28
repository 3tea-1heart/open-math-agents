import OMAStatements.S_mo_489345

namespace OMA.P489345

open OMA.S_mo_489345 PowerSeries

lemma mk_cauchyMul {K : Type*} [CommRing K] (f g : ℕ → K) :
    mk (cauchyMul f g) = mk f * mk g := by
  ext n
  simp [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, cauchyMul]

lemma deriv_mk {K : Type*} [CommRing K] (f : ℕ → K) :
    d⁄dX K (mk f) = mk (serDeriv f) := by
  ext n
  simp [coeff_derivative, serDeriv, mul_comm]

lemma mk_formPull {K : Type*} [CommRing K] (p : ℕ) (hp : p ≠ 0) (a : ℕ → K) :
    mk (formPull p a) = expand p hp (mk a) * d⁄dX K (X ^ p) := by
  ext n
  rw [derivative_pow, derivative_X, mul_one, mul_left_comm, ← map_natCast (C (R := K)),
    coeff_C_mul, coeff_mul_X_pow', coeff_mk, formPull]
  rcases le_or_gt (p - 1) n with h | h
  · have e : n + 1 = n - (p - 1) + p := by omega
    rw [if_pos h, coeff_expand]
    simp only [e, Nat.dvd_add_self_right, Nat.add_div_right _ (Nat.pos_of_ne_zero hp),
      Nat.add_sub_cancel, coeff_mk, mul_ite, mul_zero]
  · rw [if_neg (by omega : ¬ p - 1 ≤ n), mul_zero, if_neg]
    exact fun h' => by
      have := Nat.le_of_dvd (by omega) h'
      omega

lemma ode_zero {K : Type*} [Field K] [CharZero K] (A D : PowerSeries K) (h : d⁄dX K D = A * D)
    (h0 : constantCoeff D = 0) : D = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simpa using h0
    · have h1 := congrArg (coeff n) h
      rw [coeff_derivative, coeff_mul, Finset.sum_eq_zero] at h1
      · exact (mul_eq_zero.1 h1).resolve_right n.cast_add_one_ne_zero
      · intro x hx
        rw [ih x.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx; omega), map_zero, mul_zero]

theorem dwork_bound (p : ℕ) [hp : Fact p.Prime] (φ y : ℕ → ℚ_[p]) (hφc : DiscAnalytic p φ)
    (h0 : φ 0 ≠ 0) (hy0 : y 0 = 1)
    (hrel : ∀ n, φ 0 * y n = cauchyMul φ (frobPull p y) n) : DiscAnalytic p y := by
  intro ρ hρ hρ1
  have hp1 := hp.out.one_lt
  have hψ : ∀ r : ℝ, 0 < r → r < 1 → ∃ C, 0 < C ∧ ∀ i, ‖φ i / φ 0‖ * r ^ i ≤ C := by
    intro r hr hr1
    obtain ⟨C, hC⟩ := hφc r hr hr1
    refine ⟨max (C / ‖φ 0‖) 1, lt_max_of_lt_right one_pos, fun i => le_max_of_le_left ?_⟩
    rw [norm_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hC ⟨i, rfl⟩) (norm_nonneg _)
  have key : ∀ (r C B : ℝ) n, 0 < r → 0 ≤ C → 0 ≤ B → (∀ i, ‖φ i / φ 0‖ * r ^ i ≤ C) →
      (∀ j ≤ n, p ∣ j → ‖y (j / p)‖ * r ^ j ≤ B) → ‖y n‖ * r ^ n ≤ C * B := by
    intro r C B n hr hC hB hψC hyB
    have hyn : y n = ∑ i ∈ Finset.range (n + 1), φ i / φ 0 * frobPull p y (n - i) := by
      rw [← mul_right_inj' h0, hrel, Finset.mul_sum, cauchyMul]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [← le_div_iff₀ (pow_pos hr n), hyn]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
    rw [le_div_iff₀ (pow_pos hr _), norm_mul, Nat.add_sub_cancel_left, pow_add, mul_mul_mul_comm]
    refine mul_le_mul (hψC i) ?_ (by positivity) hC
    unfold frobPull
    split_ifs with hd
    · exact hyB j (by omega) hd
    · simpa
  have main : ∀ k (r : ℝ), 0 < r → r < 1 → (∀ i, ‖φ i / φ 0‖ * (r ^ p ^ k) ^ i ≤ 1) →
      ∃ B, ∀ n, ‖y n‖ * r ^ n ≤ B := by
    intro k
    induction k with
    | zero =>
      intro r hr hr1 h
      refine ⟨1, fun n => ?_⟩
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [hy0]
        refine (key r 1 1 n hr zero_le_one zero_le_one (by simpa using h)
          fun j hj _ => ?_).trans_eq (one_mul 1)
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1.le (Nat.div_le_self j p))
          (norm_nonneg _)).trans
            (ih _ ((Nat.div_le_div_right hj).trans_lt (Nat.div_lt_self hn hp1)))
    | succ k ih =>
      intro r hr hr1 h
      obtain ⟨B, hB⟩ := ih (r ^ p) (pow_pos hr p) (pow_lt_one₀ hr.le hr1 (by omega))
        (by simpa only [← pow_mul, ← pow_succ'] using h)
      obtain ⟨C, hC, hψC⟩ := hψ r hr hr1
      have hB0 : 0 ≤ B := le_trans (by positivity) (hB 0)
      refine ⟨C * B, fun n => key r C B n hr hC.le hB0 hψC fun j _ hd => ?_⟩
      have := hB (j / p)
      rwa [← pow_mul, Nat.mul_div_cancel' hd] at this
  obtain ⟨C, hC, hψC⟩ := hψ ρ hρ hρ1
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hC) hρ1
  obtain ⟨B, hB⟩ := main N ρ hρ hρ1 fun i => by
    rcases i with _ | i
    · simp [h0]
    obtain ⟨M, hM⟩ : ∃ M, p ^ N = M + 1 := ⟨p ^ N - 1, by
      have := pow_pos hp.out.pos N
      omega⟩
    have hNM : N ≤ M := by
      have := Nat.lt_pow_self (n := N) hp1
      omega
    rw [hM, pow_succ' ρ, mul_pow, ← mul_assoc]
    calc _ ≤ C * ρ ^ N := mul_le_mul (hψC _) ((pow_le_of_le_one (by positivity)
          (pow_le_one₀ hρ.le hρ1.le) i.succ_ne_zero).trans
          (pow_le_pow_of_le_one hρ.le hρ1.le hNM)) (by positivity) hC.le
      _ ≤ C * C⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hC.ne'
  exact ⟨B, Set.forall_mem_range.2 hB⟩

end OMA.P489345

section
open OMA.S_mo_489345 OMA.P489345 PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_489345.main := by
  refine ⟨fun p _ a φ y _ hφc h0 hφ hy0 hy => ?_, fun p _ => ?_⟩
  · have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    refine dwork_bound p φ y hφc h0 hy0 fun n => ?_
    have hY : d⁄dX _ (mk y) = -(mk a * mk y) := by
      rw [deriv_mk, ← mk_cauchyMul]
      ext n
      simp [hy n]
    have hΦ : d⁄dX _ (mk φ) = (mk (formPull p a) - mk a) * mk φ := by
      rw [deriv_mk, funext hφ]
      exact mk_cauchyMul _ _
    have hE : d⁄dX _ (expand p hp0 (mk y)) = -(mk (formPull p a) * expand p hp0 (mk y)) := by
      rw [mk_formPull p hp0, expand_apply p hp0 (mk y), derivative_subst (HasSubst.X_pow hp0),
        ← expand_apply p hp0, ← expand_apply p hp0, hY, map_neg, map_mul]
      ring
    have h := ode_zero (-mk a) (mk φ * expand p hp0 (mk y) - C (φ 0) * mk y) (by
      rw [map_sub, Derivation.leibniz, Derivation.leibniz, derivative_C, hE, hY, hΦ]
      simp only [smul_eq_mul]
      ring) (by simp)
    have hF : expand p hp0 (mk y) = mk (frobPull p y) := by
      ext
      simp [coeff_expand, frobPull]
    have h' := congrArg (coeff n) (sub_eq_zero.1 h)
    rwa [coeff_C_mul, coeff_mk, hF, ← mk_cauchyMul, coeff_mk, eq_comm] at h'
  · refine ⟨fun ρ _ _ => ⟨1, ?_⟩, fun y hy0 hy hconv => ?_⟩
    · rintro _ ⟨_ | n, rfl⟩ <;> simp
    have hstep : ∀ n, y n = ((n + 1 : ℕ) : ℚ_[p]) * y (n + 1) := fun n => by
      have h := hy n
      simp [serDeriv, cauchyMul, ite_mul] at h
      push_cast
      exact h.symm
    have hmono : Monotone fun n => ‖y n‖ := monotone_nat_of_le_succ fun n => by
      rw [hstep n, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hgrow : ∀ m, (p : ℝ) ^ m ≤ ‖y (p * m)‖ := fun m => by
      induction m with
      | zero => simp [hy0]
      | succ m ih =>
        have h := (ih.trans (hmono (Nat.le_add_right _ (p - 1)))).trans_eq
          (congrArg norm (hstep _))
        rw [show p * m + (p - 1) + 1 = p * (m + 1) by
          have := (Fact.out : p.Prime).pos
          rw [mul_add]
          omega, Nat.cast_mul, norm_mul, norm_mul, Padic.norm_p, mul_assoc] at h
        rw [pow_succ', ← le_inv_mul_iff₀ (by positivity)]
        exact h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
          (IsUltrametricDist.norm_natCast_le_one _ _)) (by positivity))
    obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ p * t = 1 / 4 :=
      ⟨1 / (4 * p), by positivity, by field_simp⟩
    have ht1 : t < 1 := by nlinarith
    have hb := one_add_mul_le_pow (a := -t) (by linarith) p
    rw [mul_neg, ht, ← sub_eq_add_neg, ← sub_eq_add_neg] at hb
    obtain ⟨B, hB⟩ := hconv (1 - t) (by linarith) (by linarith)
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B
      (show 1 < (p : ℝ) * (1 - t) ^ p by nlinarith)
    refine hm.not_ge (le_trans ?_ (hB ⟨p * m, rfl⟩))
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (hgrow m) (pow_nonneg (by linarith) _)

end
