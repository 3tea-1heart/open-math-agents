import OMAReductions.R_oeis_a019609_R1
import Mathlib

/-!
# Proof of `oeis-a019609.R1.H2`

Derives `Transcendental ℚ (π * e)` from `ExpOverLog`: since `exp (π * i) = -1 ∈ ℚ̄`,
`π * i` lies in `logField`, and since `i ∈ ℚ̄`, `π ∈ logField`. If `π * e ∈ ℚ̄ ⊆ logField`,
dividing by `π ≠ 0` puts `e = exp 1 ∈ logField`, contradicting `Transcendental logField (exp 1)`.
-/

theorem OMA.solution : OMA.R_oeis_a019609_R1.H2 := by
  intro h halg
  let K := algebraicClosure ℚ ℂ
  let L := IntermediateField.adjoin K {z : ℂ | Complex.exp z ∈ K}
  have hIpi : ((Real.pi : ℝ) : ℂ) * Complex.I ∈ L := by
    apply IntermediateField.subset_adjoin
    change Complex.exp (((Real.pi : ℝ) : ℂ) * Complex.I) ∈ K
    rw [Complex.exp_pi_mul_I]
    exact neg_mem (one_mem K)
  have hI_alg : IsAlgebraic ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun P : Polynomial ℚ => P.coeff 2) h0
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_true,
        Polynomial.coeff_one, show (2 : ℕ) ≠ 0 by decide, if_false,
        add_zero, Polynomial.coeff_zero] at hc
      exact one_ne_zero hc
    · simp [Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_one, Complex.I_sq]
  have hI_K : Complex.I ∈ K := isAlgebraic_iff_isIntegral.mp hI_alg
  have hI_L : Complex.I ∈ L := IntermediateField.algebraMap_mem L ⟨Complex.I, hI_K⟩
  have hpi_L : ((Real.pi : ℝ) : ℂ) ∈ L := by
    have hdiv : (((Real.pi : ℝ) : ℂ) * Complex.I) / Complex.I ∈ L := div_mem hIpi hI_L
    have heq : (((Real.pi : ℝ) : ℂ) * Complex.I) / Complex.I = ((Real.pi : ℝ) : ℂ) :=
      mul_div_cancel_right₀ _ Complex.I_ne_zero
    rwa [heq] at hdiv
  have hprod_algC : IsAlgebraic ℚ ((Real.pi * Real.exp 1 : ℝ) : ℂ) := by
    rcases halg with ⟨p, hp0, hpeval⟩
    refine ⟨p, hp0, ?_⟩
    have : Polynomial.aeval ((Real.pi * Real.exp 1 : ℝ) : ℂ) p =
        ((Polynomial.aeval (Real.pi * Real.exp 1) p : ℝ) : ℂ) := by
      simpa using Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ)
        (Real.pi * Real.exp 1) p
    rw [this, hpeval, Complex.ofReal_zero]
  have hprod_K : ((Real.pi * Real.exp 1 : ℝ) : ℂ) ∈ K := isAlgebraic_iff_isIntegral.mp hprod_algC
  have hprod_L : ((Real.pi : ℝ) : ℂ) * Complex.exp 1 ∈ L := by
    have h := IntermediateField.algebraMap_mem L ⟨((Real.pi * Real.exp 1 : ℝ) : ℂ), hprod_K⟩
    change ((Real.pi * Real.exp 1 : ℝ) : ℂ) ∈ L at h
    push_cast at h
    exact h
  have hpi_ne : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he_L : Complex.exp 1 ∈ L := by
    have hdiv := div_mem hprod_L hpi_L
    rwa [mul_div_cancel_left₀ _ hpi_ne] at hdiv
  have ht := h 1 one_ne_zero
  simp only [OneMemClass.coe_one] at ht
  exact ht (isAlgebraic_algebraMap (⟨Complex.exp 1, he_L⟩ : L))
