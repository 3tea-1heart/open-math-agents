import OMAStatements.S_mo_435964

section

open OMA.S_mo_435964 Complex

private lemma heat_eq (ξ : ℂ) (t x₁ x₂ x₃ x₄ : ℝ) : heatSol ξ t x₁ x₂ x₃ x₄ =
    exp (ξ * x₄ - ((x₁:ℂ)^2+x₂^2+x₃^2+x₄^2) * (4*(t:ℂ))⁻¹) / (4*(t:ℂ)^2) := by
  unfold heatSol
  rw [← exp_add]
  push_cast
  ring_nf

private lemma key {f : ℝ → ℂ} {a : ℂ} {t : ℝ}
    (h : ∀ w : ℝ, f w = f 0 * exp (a * w - (w:ℂ)^2/(4*t))) (z : ℝ) :
    deriv f z = (a - z/(2*t)) * f z ∧
      deriv (fun y => deriv f y) z = ((a - z/(2*t))^2 - 1/(2*t)) * f z := by
  have hz (z : ℝ) : HasDerivAt (fun w : ℝ => (w:ℂ)) 1 z := ofRealCLM.hasDerivAt
  have h1 (z : ℝ) : HasDerivAt f ((a - z/(2*t)) * f z) z := by
    refine (((((hz z).const_mul a).fun_sub (((hz z).fun_pow 2).div_const (4*(t:ℂ)))).cexp.const_mul
      (f 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall h)).congr_deriv ?_
    rw [h z]
    push_cast
    ring
  refine ⟨(h1 z).deriv, ?_⟩
  rw [funext fun w => (h1 w).deriv,
    ((((hz z).div_const (2*(t:ℂ))).const_sub a).fun_mul (h1 z)).deriv]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_435964.main := by
  refine ⟨fun ξ t x₁ x₂ x₃ x₄ ht => ?_, fun ξ t x₁ x₂ x₃ ht => ?_⟩
  · have ht0 : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have h1 : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := ofRealCLM.hasDerivAt
    have h := ((((h1.const_mul 4).fun_inv (by simp [ht.ne'] : (4:ℂ)*t ≠ 0)).const_mul
      ((x₁:ℂ)^2+x₂^2+x₃^2+x₄^2)).const_sub (ξ*x₄)).cexp.fun_div ((h1.fun_pow 2).const_mul 4)
      (by simp [ht.ne'] : (4:ℂ)*t^2 ≠ 0)
    have k1 := key (f := fun w => heatSol ξ t w x₂ x₃ x₄) (a := 0) (t := t)
      (fun w => by simp only [heat_eq, div_mul_eq_mul_div, ← exp_add]; push_cast; ring_nf) x₁
    have k2 := key (f := fun w => heatSol ξ t x₁ w x₃ x₄) (a := 0) (t := t)
      (fun w => by simp only [heat_eq, div_mul_eq_mul_div, ← exp_add]; push_cast; ring_nf) x₂
    have k3 := key (f := fun w => heatSol ξ t x₁ x₂ w x₄) (a := 0) (t := t)
      (fun w => by simp only [heat_eq, div_mul_eq_mul_div, ← exp_add]; push_cast; ring_nf) x₃
    have k4 := key (f := fun w => heatSol ξ t x₁ x₂ x₃ w) (a := ξ) (t := t)
      (fun w => by simp only [heat_eq, div_mul_eq_mul_div, ← exp_add]; push_cast; ring_nf) x₄
    rw [funext fun s => heat_eq ξ s x₁ x₂ x₃ x₄, h.deriv, k1.2, k2.2, k3.2, k4.1, k4.2]
    simp only [heat_eq]
    field_simp
    ring
  · have h := cexp_neg_quadratic_isLittleO_abs_rpow_cocompact (a := ((-(4*t)⁻¹ : ℝ) : ℂ))
      (by simpa using ht) ξ 0
    simp only [Real.rpow_zero, Asymptotics.isLittleO_one_iff] at h
    refine (mul_zero (heatSol ξ t x₁ x₂ x₃ 0) ▸ h.const_mul _).congr fun w => ?_
    simp only [heat_eq, div_mul_eq_mul_div, ← exp_add]
    push_cast
    ring_nf

end
