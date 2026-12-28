import OMAReductions.R_mo_338884_R1
import Mathlib

-- Credit: @longvvy
-- The Lindemann argument below is adapted from the merged proof mo-344265.R1.H1.
-- It uses Galois-invariant subset sums and Mathlib's exponential approximation.

open Polynomial in
theorem OMA.solution : OMA.R_mo_338884_R1.H1 := by
  intro hpi
  classical
  let K := algebraicClosure ℚ ℂ
  have : IsAlgClosure ℚ K := algebraicClosure.isAlgClosure ℚ ℂ
  have : Algebra.IsAlgebraic ℤ K :=
    (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  have hα : (Real.pi * Complex.I : ℂ) ∈ K :=
    mem_algebraicClosure_iff.2 ((hpi.algebraMap (A := ℂ)).mul
      (Complex.isIntegral_int_I.tower_top (A := ℚ)).isAlgebraic)
  let α : K := ⟨_, hα⟩
  set R := ((minpoly ℚ α).aroots K).toFinset with hR
  set F := R.powerset.filter (fun S => ∑ x ∈ S, x ≠ 0) with hF
  have hinv (σ : K ≃ₐ[ℚ] K) : F.map σ.toEquiv.finsetCongr.toEmbedding = F := by
    refine Finset.map_eq_of_subset fun T hT => ?_
    obtain ⟨S, hS, rfl⟩ := Finset.mem_map.1 hT
    rw [hF, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    refine ⟨fun y hy => ?_, fun h => hS.2 (σ.injective (by rw [map_sum, map_zero]; simpa using h))⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    have h := hS.1 hx
    rw [hR, Multiset.mem_toFinset, mem_aroots] at h ⊢
    exact ⟨h.1, (aeval_algHom_apply σ.toAlgHom x _).trans (by rw [h.2, map_zero])⟩
  let a (S : Finset K) : ℂ := algebraMap K ℂ (∑ x ∈ S, x)
  have hQ (h : ℤ[X]) : ∃ Q : ℚ[X], Q.map (algebraMap ℚ ℂ) = ∏ S ∈ F, (X - C (aeval (a S) h)) := by
    obtain ⟨Q, hQ⟩ : ∏ S ∈ F, (X - C (aeval (∑ x ∈ S, x) h)) ∈ lifts (algebraMap ℚ K) := by
      refine (lifts_iff_coeff_lifts _).2 fun n =>
        (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ => ?_
      refine (coeff_map (σ : K →+* K) n).symm.trans (congr_arg (coeff · n) ?_)
      conv_rhs => rw [← hinv σ, Finset.prod_map]
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun S _ => ?_
      simpa using (aeval_algHom_apply ((σ : K →ₐ[ℚ] K).restrictScalars ℤ) (∑ x ∈ S, x) h).symm
    refine ⟨Q, ?_⟩
    rw [IsScalarTower.algebraMap_eq ℚ K ℂ, ← Polynomial.map_map, ← coe_mapRingHom (algebraMap ℚ K),
      hQ, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun S _ => by
      rw [Polynomial.map_sub, map_X, map_C, ← aeval_algebraMap_apply]
  obtain ⟨P, hP⟩ := hQ X
  simp only [aeval_X] at hP
  have hαR : α ∈ R := by
    rw [hR, Multiset.mem_toFinset, mem_aroots]
    exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral α), minpoly.aeval ℚ α⟩
  set k := (R.powerset.filter (fun S => ¬ ∑ x ∈ S, x ≠ 0)).card
  have hk0 : 0 < k := Finset.card_pos.2 ⟨∅, by simp⟩
  have hexp : ∑ S ∈ F, Complex.exp (a S) = -k := by
    have h0 : ∑ S ∈ R.powerset, Complex.exp (a S) = 0 := by
      simp only [a, map_sum, Complex.exp_sum]
      rw [← Finset.prod_one_add]
      exact Finset.prod_eq_zero hαR (by simp [α, Complex.exp_pi_mul_I])
    have h1 : ∀ S ∈ R.powerset.filter (fun S => ¬ ∑ x ∈ S, x ≠ 0), Complex.exp (a S) = 1 :=
      fun S hS => by simp only [a, not_not.1 (Finset.mem_filter.1 hS).2, map_zero, Complex.exp_zero]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun S => ∑ x ∈ S, x ≠ 0), Finset.sum_congr rfl h1,
      Finset.sum_const, nsmul_one] at h0
    exact eq_neg_of_add_eq_zero_left h0
  obtain ⟨N, hN0, hN⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ R
  have hint : ∀ S ∈ F, IsIntegral ℤ ((N : ℂ) * a S) := fun S hS => by
    have h : IsIntegral ℤ (∑ x ∈ S, N • x) := .sum _ fun x hx =>
      hN x (Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1 hx)
    simpa [a, Finset.mul_sum] using h.map (algebraMap K ℂ).toIntAlgHom
  have int (q : ℚ) (h : IsIntegral ℤ (algebraMap ℚ ℂ q)) : ∃ z : ℤ, algebraMap ℚ ℂ q = z := by
    obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1
      ((isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).1 h)
    exact ⟨z, by simp⟩
  set Fp := ∏ S ∈ F, (C (N : ℂ) * (X - C (a S)))
  have hFp2 : Fp = C ((N : ℂ) ^ F.card) * P.map (algebraMap ℚ ℂ) := by
    rw [hP, C_pow, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  obtain ⟨f, hf⟩ : Fp ∈ lifts (Int.castRingHom ℂ) := by
    refine (lifts_iff_coeff_lifts _).2 fun n => ?_
    obtain ⟨G, hG⟩ : Fp ∈ lifts (algebraMap (integralClosure ℤ ℂ) ℂ) := prod_mem fun S hS =>
      ⟨C (N : integralClosure ℤ ℂ) * X - C ⟨_, hint S hS⟩, by simp [mul_sub]⟩
    have e : Fp.coeff n = algebraMap ℚ ℂ (N ^ F.card * P.coeff n) := by
      rw [hFp2, coeff_C_mul, coeff_map, map_mul, map_pow, map_intCast]
    have hI : IsIntegral ℤ (Fp.coeff n) := by
      rw [← hG, coe_mapRingHom, coeff_map]; exact (G.coeff n).2
    rw [e] at hI
    obtain ⟨z, hz⟩ := int _ hI
    exact ⟨z, by rw [e, hz]; rfl⟩
  rw [coe_mapRingHom] at hf
  have hf0 : f.eval 0 ≠ 0 := fun h0 => by
    have h : Fp.eval 0 = 0 := by rw [← hf, eval_zero_map, h0, map_zero]
    rw [eval_prod, Finset.prod_eq_zero_iff] at h
    obtain ⟨S, hS, h⟩ := h
    have : a S ≠ 0 := (_root_.map_ne_zero _).2 (Finset.mem_filter.1 hS).2
    simp [hN0, this] at h
  have hroot : ∀ S ∈ F, a S ∈ f.aroots ℂ := fun S hS =>
    mem_aroots.2 ⟨fun h => hf0 (h ▸ eval_zero), by
      rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq, hf, eval_prod]
      exact Finset.prod_eq_zero hS (by simp)⟩
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  set d := f.natDegree
  set C0 : ℝ := |(N : ℝ)| ^ d * |c| with hC0
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.1 <|
    ((FloorSemiring.tendsto_pow_div_factorial_atTop C0).const_mul (F.card * C0)).eventually
      (gt_mem_nhds (show F.card * C0 * 0 < 1 by simp))
  obtain ⟨p, hpge, hpp⟩ := Nat.exists_infinite_primes (L + k + N.natAbs + (eval 0 f).natAbs + 2)
  obtain ⟨n, hn, gp, hgp, hbound⟩ := hc p (by omega) hpp
  set D := p * d - 1
  have hTint : IsIntegral ℤ ((N : ℂ) ^ D * ∑ S ∈ F, aeval (a S) gp) := by
    rw [Finset.mul_sum]
    refine IsIntegral.sum _ fun S hS => ?_
    have h := scaleRoots_eval₂_mul (p := gp) (Int.castRingHom ℂ) (a S) N
    rw [eq_intCast, ← algebraMap_int_eq, ← aeval_def, ← aeval_def] at h
    rw [← Nat.sub_add_cancel hgp, pow_add, mul_assoc, ← h]
    exact ((isIntegral_intCast N).pow _).mul
      (adjoin_le_integralClosure (hint S hS) (aeval_mem_adjoin_singleton ℤ _))
  obtain ⟨Q, hQ'⟩ := hQ gp
  have hq := prod_X_sub_C_nextCoeff (s := F) fun S => aeval (a S) gp
  rw [← hQ', nextCoeff_map (algebraMap ℚ ℂ).injective] at hq
  have e : (N : ℂ) ^ D * ∑ S ∈ F, aeval (a S) gp = algebraMap ℚ ℂ (-(N ^ D * Q.nextCoeff)) := by
    rw [map_neg, map_mul, hq]; simp
  rw [e] at hTint
  obtain ⟨t, ht⟩ := int _ hTint
  rw [← e] at ht
  have hZc : ((n * k * N ^ D + p * t : ℤ) : ℂ) =
      -((N : ℂ) ^ D * ∑ S ∈ F, (n • Complex.exp (a S) - p • aeval (a S) gp)) := by
    simp only [zsmul_eq_mul, nsmul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hexp]
    push_cast [← ht]
    ring
  have hZ0 : n * k * N ^ D + p * t ≠ 0 := fun h => by
    have hp := Nat.prime_iff_prime_int.1 hpp
    rcases hp.dvd_or_dvd ((dvd_add_left (dvd_mul_right _ t)).1 (h ▸ dvd_zero _)) with h | h
    rcases hp.dvd_or_dvd h with h | h
    · exact hn h
    · have := Int.le_of_dvd (by omega) h; omega
    · have := Nat.le_of_dvd (Int.natAbs_pos.2 hN0) (Int.natCast_dvd.1 (hp.dvd_of_dvd_pow h))
      omega
  have hZ1 : (1 : ℝ) ≤ ‖((n * k * N ^ D + p * t : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hZ0
  rw [hZc, norm_neg, norm_mul, norm_pow, Complex.norm_intCast] at hZ1
  have herr : ‖∑ S ∈ F, (n • Complex.exp (a S) - p • aeval (a S) gp)‖ ≤
      F.card * (|c| ^ p / (p - 1).factorial) := by
    rw [← nsmul_eq_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun S hS => ?_)
    refine (hbound (hroot S hS)).trans ?_
    rw [← abs_pow]; gcongr; exact le_abs_self _
  refine (hL (p - 1) (by omega)).not_ge (hZ1.trans ?_)
  rw [mul_assoc, ← mul_div_assoc C0, mul_pow_sub_one (by omega), hC0, mul_pow, ← pow_mul]
  calc _ ≤ |(N : ℝ)| ^ (d * p) * (F.card * (|c| ^ p / (p - 1).factorial)) := by
        gcongr
        · exact_mod_cast Int.one_le_abs hN0
        · exact (Nat.sub_le _ _).trans_eq (mul_comm _ _)
    _ = _ := by ring
