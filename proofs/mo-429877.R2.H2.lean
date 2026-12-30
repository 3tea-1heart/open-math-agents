import OMAReductions.R_mo_429877_R2
import Mathlib

/-!
# Proof of `mo-429877.R2.H2`

Elementary derivation of `¬ ∃ a b : ℚ, a + b * e = 1 / log 2` from the transcendence
of `e = exp 1` over the field generated over `ℚ̄` by complex logarithms of algebraic numbers.
-/

private theorem _bridge_429877
    {R : Type*} [Field R] [Algebra R ℂ]
    (y : R) (hy : algebraMap R ℂ y = ((Real.log 2 : ℝ) : ℂ))
    (ht : Transcendental R (Complex.exp 1)) :
    ¬ ∃ a b : ℚ, (a : ℝ) + (b : ℝ) * Real.exp 1 = 1 / Real.log 2 := by
  rintro ⟨a, b, hab⟩
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  by_cases hb : b = 0
  · subst hb
    simp only [Rat.cast_zero, zero_mul, add_zero] at hab
    have ha_pos : (0 : ℝ) < (a : ℝ) := by rw [hab]; exact div_pos one_pos hlog2_pos
    have ha_posQ : (0 : ℚ) < a := by exact_mod_cast ha_pos
    have ha_num_pos : 0 < a.num := Rat.num_pos.mpr ha_posQ
    have ha_den_pos : 0 < a.den := a.den_pos
    have hmul : (a.num : ℝ) * Real.log 2 = (a.den : ℝ) := by
      have h1 : (a : ℝ) * Real.log 2 = 1 := by
        rw [hab, one_div_mul_cancel hlog2_pos.ne']
      have h2 : (a : ℝ) = (a.num : ℝ) / (a.den : ℝ) := by exact_mod_cast (Rat.num_div_den a).symm
      rw [h2] at h1
      have hd : (a.den : ℝ) ≠ 0 := by exact_mod_cast ha_den_pos.ne'
      field_simp [hd] at h1
      linarith
    have hexp_eq : (Real.exp 1) ^ a.den = (2 : ℝ) ^ a.num.toNat := by
      have hnum : (a.num.toNat : ℝ) = (a.num : ℝ) := by
        have h1 : (a.num.toNat : ℤ) = a.num := Int.toNat_of_nonneg ha_num_pos.le
        exact_mod_cast h1
      calc (Real.exp 1) ^ a.den = Real.exp (a.den : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
        _ = Real.exp ((a.num.toNat : ℝ) * Real.log 2) := by rw [hnum, hmul]
        _ = (Real.exp (Real.log 2)) ^ a.num.toNat := by rw [Real.exp_nat_mul]
        _ = (2 : ℝ) ^ a.num.toNat := by rw [Real.exp_log (by norm_num)]
    have hexpC : (Complex.exp 1) ^ a.den = ((2 ^ a.num.toNat : ℕ) : ℂ) := by
      have h1 := congrArg (fun x : ℝ => (x : ℂ)) hexp_eq
      push_cast at h1
      simpa [Complex.ofReal_exp] using h1
    apply ht
    refine ⟨Polynomial.X ^ a.den - Polynomial.C ((2 ^ a.num.toNat : ℕ) : R), ?_, ?_⟩
    · intro h0
      have hcoeff := congrArg (fun P : Polynomial R => P.coeff a.den) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_true, Polynomial.coeff_C,
        if_neg ha_den_pos.ne', sub_zero, Polynomial.coeff_zero] at hcoeff
      exact one_ne_zero hcoeff
    · simp only [Polynomial.aeval_sub, map_pow, Polynomial.aeval_X,
        map_natCast, hexpC, sub_self]
  · have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have hexpR : Real.exp 1 = (1 / Real.log 2 - (a : ℝ)) / (b : ℝ) := by
      have h1 : Real.exp 1 * (b : ℝ) = 1 / Real.log 2 - (a : ℝ) := by linarith
      exact eq_div_of_mul_eq hbR h1
    have hexpC : Complex.exp 1 = (1 / ((Real.log 2 : ℝ) : ℂ) - ((a.num : ℂ) / (a.den : ℂ))) / ((b.num : ℂ) / (b.den : ℂ)) := by
      have h1 := congrArg (fun x : ℝ => (x : ℂ)) hexpR
      have ha_eq : (a : ℂ) = (a.num : ℂ) / (a.den : ℂ) := by exact_mod_cast (Rat.num_div_den a).symm
      have hb_eq : (b : ℂ) = (b.num : ℂ) / (b.den : ℂ) := by exact_mod_cast (Rat.num_div_den b).symm
      push_cast at h1
      rw [ha_eq, hb_eq] at h1
      simpa [Complex.ofReal_exp] using h1
    let z : R := (1 / y - ((a.num : R) / (a.den : R))) / ((b.num : R) / (b.den : R))
    have hz : algebraMap R ℂ z = Complex.exp 1 := by
      simp only [z, map_div₀, map_sub, map_one, map_intCast, map_natCast, hy, hexpC]
    rw [← hz] at ht
    exact ht (isAlgebraic_algebraMap z)

theorem OMA.solution : OMA.R_mo_429877_R2.H2 := by
  intro h
  have hlog2 :
      ((Real.log (2 : ℝ) : ℝ) : ℂ) ∈
        IntermediateField.adjoin (algebraicClosure ℚ ℂ) {z : ℂ | Complex.exp z ∈ algebraicClosure ℚ ℂ} := by
    apply IntermediateField.subset_adjoin
    change Complex.exp ((Real.log (2 : ℝ) : ℝ) : ℂ) ∈ algebraicClosure ℚ ℂ
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (algebraicClosure ℚ ℂ).algebraMap_mem (2 : ℚ)
  have ht := h 1 one_ne_zero
  simp only [OneMemClass.coe_one] at ht
  exact _bridge_429877 ⟨((Real.log (2 : ℝ) : ℝ) : ℂ), hlog2⟩ rfl ht
