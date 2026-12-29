import OMAReductions.R_mo_344265_R1
import Mathlib

-- Step mo-344265.R1.H1: Lindemann 1882, pi is transcendental over the rationals.
-- Algebraic part (Galois-invariant subset sums of conjugates of pi*I, integrality) proved here;
-- analytic part from Mathlib (LindemannWeierstrass.exp_polynomial_approx).
-- If pi were algebraic, the nonzero subset sums of the conjugates of pi*I are permuted by Galois;
-- f is any integer polynomial vanishing on them with f(0) nonzero.

section

open Polynomial

theorem OMA.solution : OMA.R_mo_344265_R1.H1 := by
  intro hpi
  classical
  let K := algebraicClosure ℚ ℂ
  have : IsAlgClosure ℚ K := algebraicClosure.isAlgClosure ℚ ℂ
  have : Algebra.IsAlgebraic ℚ K := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic ℤ K := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 this
  let α : K := ⟨_, mem_algebraicClosure_iff.2 (hpi.mul OMA.R_mo_344265_R1.isAlgebraic_I)⟩
  let R := ((minpoly ℚ α).rootSet K).toFinset
  let T := R.powerset.filter fun S => ∑ x ∈ S, x ≠ 0
  have hα : α ∈ R := by
    rw [Set.mem_toFinset, mem_rootSet]
    exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral α), minpoly.aeval ℚ α⟩
  have hR : ∀ σ : K ≃ₐ[ℚ] K, R.map σ.toEquiv.toEmbedding = R := fun σ =>
    Finset.map_eq_of_subset fun y => by simp [R, mem_rootSet, aeval_algHom_apply]
  have hT : ∀ σ : K ≃ₐ[ℚ] K, ∀ S, S ∈ T ↔ σ.toEquiv.finsetCongr S ∈ T := fun σ S => by
    conv_rhs => rw [Finset.mem_filter, Finset.mem_powerset, Equiv.finsetCongr_apply, ← hR σ,
      Finset.map_subset_map, Finset.sum_map]
    simp [T, ← map_sum σ, -map_sum]
  obtain ⟨N, hN, hint⟩ :=
    Algebra.IsAlgebraic.exists_integral_multiples ℤ (T.image fun S => ∑ x ∈ S, x)
  have : ∀ r : K, r ≠ 0 → ∃ q : ℤ[X], q.coeff 0 ≠ 0 ∧ aeval (r : ℂ) q = 0 := fun r h =>
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℤ) r).algebraMap).exists_nonzero_coeff_and_aeval_eq_zero
      (mem_nonZeroDivisors_of_ne_zero (by simpa))
  choose! q hq0 hq using this
  let f := ∏ S ∈ T, q (∑ x ∈ S, x)
  have hf0 : f.eval 0 ≠ 0 := by
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro S hS
    rw [← coeff_zero_eq_eval_zero]
    exact hq0 _ (Finset.mem_filter.1 hS).2
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  let k := (R.powerset.filter fun S => ∑ x ∈ S, x = 0).card
  have hk : 0 < k := Finset.card_pos.2 ⟨∅, by simp⟩
  let C0 : ℝ := |(N : ℝ)| ^ f.natDegree * |c|
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.1
    (((FloorSemiring.tendsto_pow_div_factorial_atTop C0).const_mul (T.card * C0)).eventually_lt_const
      (u := 1) (by simp))
  obtain ⟨p, hpge, hpp⟩ := Nat.exists_infinite_primes (L + (k * N).natAbs + (eval 0 f).natAbs + 2)
  have hkN : 0 < (k * N).natAbs := Int.natAbs_pos.2 (mul_ne_zero (by omega) hN)
  obtain ⟨n, hn, gp, hgp, hbound⟩ := hc p (by omega) hpp
  let U : K := N ^ gp.natDegree * ∑ S ∈ T, aeval (∑ x ∈ S, x) gp
  have hfix : ∀ σ : K ≃ₐ[ℚ] K, σ U = U := fun σ => by
    simp only [U, map_mul, map_pow, map_intCast, map_sum]
    congr 1
    refine Finset.sum_equiv _ (hT σ) fun S _ => ?_
    simp [← map_sum σ, -map_sum]
    exact (aeval_algHom_apply ((σ : K →ₐ[ℚ] K).restrictScalars ℤ) _ _).symm
  have hi : IsIntegral ℤ U := by
    simp only [U, Finset.mul_sum]
    refine IsIntegral.sum _ fun S hS => ?_
    have h := scaleRoots_eval₂_mul (p := gp) (algebraMap ℤ K) (∑ x ∈ S, x) N
    simp only [eq_intCast, ← zsmul_eq_mul (∑ x ∈ S, x)] at h
    rw [aeval_def, ← h]
    exact adjoin_le_integralClosure (hint _ (Finset.mem_image_of_mem _ hS))
      (aeval_mem_adjoin_singleton ℤ _)
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) U).2 hfix
  rw [← hy, isIntegral_algebraMap_iff (algebraMap ℚ K).injective,
    IsIntegrallyClosed.isIntegral_iff] at hi
  obtain ⟨t, ht⟩ := hi
  have hU : (t : ℂ) = N ^ gp.natDegree * ∑ S ∈ T, aeval ((∑ x ∈ S, x : K) : ℂ) gp := by
    rw [← ht] at hy
    simpa [U, ← IntermediateField.aeval_coe] using congrArg (algebraMap K ℂ) hy
  have hexp : ∑ S ∈ T, Complex.exp ((∑ x ∈ S, x : K) : ℂ) = -k := by
    have h0 : ∏ x ∈ R, (1 + Complex.exp x) = 0 :=
      Finset.prod_eq_zero hα (by simp [α, Complex.exp_pi_mul_I])
    have h1 : ∀ S : Finset K, ∏ x ∈ S, Complex.exp x = Complex.exp ((∑ x ∈ S, x : K) : ℂ) :=
      fun S => by rw [← Complex.exp_sum, AddSubmonoidClass.coe_finsetSum]
    simp_rw [Finset.prod_one_add, h1] at h0
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun S => ∑ x ∈ S, x = 0),
      Finset.sum_eq_card_nsmul (b := 1) (s := R.powerset.filter fun S => ∑ x ∈ S, x = 0)
        fun S hS => by rw [(Finset.mem_filter.1 hS).2]; simp] at h0
    exact eq_neg_of_add_eq_zero_right (by simpa using h0)
  have herr : ‖∑ S ∈ T, (n • Complex.exp ((∑ x ∈ S, x : K) : ℂ) -
      p • aeval ((∑ x ∈ S, x : K) : ℂ) gp)‖ ≤ T.card * (|c| ^ p / (p - 1).factorial) :=
    (norm_sum_le_of_le _ fun S hS => (hbound (mem_aroots.2 ⟨fun h => hf0 (by simp [h]), by
      rw [map_prod]
      exact Finset.prod_eq_zero hS (hq _ (Finset.mem_filter.1 hS).2)⟩)).trans
      (show _ ≤ |c| ^ p / _ by rw [← abs_pow]; gcongr; exact le_abs_self _)).trans_eq (by simp)
  have hZ0 : (n * k * N ^ gp.natDegree + p * t : ℤ) ≠ 0 := fun h => by
    have hp := Nat.prime_iff_prime_int.1 hpp
    have h1 : (p : ℤ) ∣ n * (k * N ^ gp.natDegree) := by
      rw [← mul_assoc]
      exact (Int.dvd_add_left (dvd_mul_right _ _)).1 (h ▸ dvd_zero _)
    have h2 : (p : ℤ) ∣ k * N := (hp.dvd_or_dvd ((hp.dvd_or_dvd h1).resolve_left hn)).elim
      (dvd_mul_of_dvd_left · _) fun h => dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h) _
    have := Nat.le_of_dvd hkN (Int.natCast_dvd.1 h2)
    omega
  have hZc : ((n * k * N ^ gp.natDegree + p * t : ℤ) : ℂ) = -(N ^ gp.natDegree *
      ∑ S ∈ T, (n • Complex.exp ((∑ x ∈ S, x : K) : ℂ) - p • aeval ((∑ x ∈ S, x : K) : ℂ) gp)) := by
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hexp]
    push_cast [hU, zsmul_eq_mul, nsmul_eq_mul]
    ring
  have h1 : (1 : ℝ) ≤ ‖((n * k * N ^ gp.natDegree + p * t : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hZ0
  rw [hZc, norm_neg, norm_mul, norm_pow, Complex.norm_intCast] at h1
  have e : T.card * C0 * (C0 ^ (p - 1) / (p - 1).factorial) =
      |(N : ℝ)| ^ (p * f.natDegree) * (T.card * (|c| ^ p / (p - 1).factorial)) := by
    rw [mul_assoc, mul_div_assoc', mul_pow_sub_one hpp.ne_zero, mul_pow, ← pow_mul,
      mul_comm f.natDegree]
    ring
  linarith [h1.trans (mul_le_mul (pow_le_pow_right₀
    (by exact_mod_cast Int.one_le_abs hN : (1 : ℝ) ≤ |(N : ℝ)|) (by omega : gp.natDegree ≤ p * f.natDegree))
    herr (norm_nonneg _) (by positivity)), hL (p - 1) (by omega)]

end
