import OMAReductions.R_mo_154661_R1_H2_R1

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_mo_154661_R1_H2_R1.H1 := by
  intro s hlo hhi hz hd
  have hr_pos : 0 < (1 - s).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hr_lt : (1 - s).re < 1 := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hs_one : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hhi
    linarith
  have h1s_one : 1 - s ≠ 1 := by
    intro h
    have : (1 - s).re = 1 := by rw [h, Complex.one_re]
    linarith
  have h_not_neg_nat (z : ℂ) (hp : 0 < z.re) (n : ℕ) : z ≠ -(n : ℂ) := by
    intro e
    rw [e, Complex.neg_re, Complex.natCast_re] at hp
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))) hp
  let p : ℂ := Real.pi
  have hp : p ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hp2 : 2 * p ≠ 0 := mul_ne_zero (by norm_num) hp
  let C (z : ℂ) : ℂ := 2 * (2 * p) ^ (-z) * Complex.Gamma z * Complex.cos (p * z / 2)
  have hFE_pt : riemannZeta (1 - s) = C s * riemannZeta s := by
    simpa only [C, p] using riemannZeta_one_sub (h_not_neg_nat s hlo) hs_one
  have hzr : riemannZeta (1 - s) = 0 := by
    rw [hFE_pt, hz, mul_zero]
  have hC_diff : DifferentiableAt ℂ C s := by
    have hpow : DifferentiableAt ℂ (fun z : ℂ => (2 * p) ^ (-z)) s :=
      (differentiableAt_id.neg).const_cpow (Or.inl hp2)
    have hgam : DifferentiableAt ℂ Complex.Gamma s :=
      Complex.differentiableAt_Gamma s (h_not_neg_nat s hlo)
    have hcos : DifferentiableAt ℂ (fun z : ℂ => Complex.cos (p * z / 2)) s := by
      change DifferentiableAt ℂ (Complex.cos ∘ fun z : ℂ => p * z / 2) s
      exact Complex.differentiable_cos.differentiableAt.comp s
        ((differentiableAt_id.const_mul p).div_const 2)
    exact ((hpow.const_mul 2).mul hgam).mul hcos
  have hFE_nhds : (fun z : ℂ => riemannZeta (1 - z)) =ᶠ[𝓝 s]
      (fun z : ℂ => C z * riemannZeta z) := by
    have hpos : ∀ᶠ z : ℂ in 𝓝 s, 0 < z.re :=
      (Complex.continuous_re.tendsto s).eventually (lt_mem_nhds hlo)
    filter_upwards [hpos, eventually_ne_nhds hs_one] with z hzpos hzone
    simpa only [C, p] using riemannZeta_one_sub (h_not_neg_nat z hzpos) hzone
  have hzeta_der : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
    (differentiableAt_riemannZeta hs_one).hasDerivAt
  have hprod : HasDerivAt (fun z : ℂ => C z * riemannZeta z) 0 s := by
    simpa only [hz, hd, mul_zero, add_zero] using hC_diff.hasDerivAt.fun_mul hzeta_der
  have hright := hprod.congr_of_eventuallyEq hFE_nhds
  have hrefl : HasDerivAt (fun z : ℂ => 1 - z) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (1 : ℂ)
  have hleft := (differentiableAt_riemannZeta h1s_one).hasDerivAt.comp s hrefl
  have heq : deriv riemannZeta (1 - s) * (-1) = 0 := hleft.unique hright
  have hdr : deriv riemannZeta (1 - s) = 0 :=
    (mul_eq_zero.mp heq).resolve_right (by norm_num)
  exact ⟨hr_pos, hr_lt, hzr, hdr⟩
