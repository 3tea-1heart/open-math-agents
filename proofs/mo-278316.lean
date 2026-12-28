import OMAStatements.S_mo_278316
import Mathlib

/-! The previous proof derived the divergence theorem from the one on boxes and differentiated the density along a line by hand.
Here the first part is Mathlib's integration by parts `∫ p • ∂ⱼg = -∫ ∂ⱼp • g`, applied once to the whole vector field and read off in coordinate `j`;
`S` gives the integrability of a continuous function times a compactly supported one. In the other two parts `simp` computes the derivatives, with
`fun_prop` discharging differentiability, and `field_simp` finishes. -/

open MeasureTheory Finset Real OMA.S_mo_278316
theorem OMA.solution : type_of% @OMA.S_mo_278316.main := by
  unfold score coordinateDeriv symmetricDensity mixture
  refine ⟨fun d p g P G k q ↦ ?_, fun d m b x j ↦ ?_, fun d n w p x D q _ j ↦ ?_⟩
  · have S {f : Point d → ℝ} {h : Point d → Point d} (c : Continuous f) := (c.locallyIntegrable (μ := volume)).integrable_smul_right_of_hasCompactSupport (g := h)
    have I j := S P.continuous (by fun_prop) (k.fderiv_apply ℝ (Pi.single j 1))
    have J j := S (f := (fderiv ℝ p · (Pi.single j 1))) (by fun_prop) G.continuous k
    convert (integral_finset_sum univ fun j _ ↦ ((I j).add (J j)).eval j).trans (sum_eq_zero fun j _ ↦ by rw [← eval_integral ((I j).add (J j)).eval, integral_add' (I j) (J j), integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (J j) (I j) (S P.continuous G.continuous k) (fun x _ ↦ P.differentiable_one x) fun x _ ↦ G.differentiable_one x]; simp) with x
    have := q x
    simp [fieldDiv, mul_add, mul_sum, sum_add_distrib]
    field_simp
  · simp (disch := fun_prop) [fderiv_fun_mul, fderiv_cosh, fderiv_fun_sum, fderiv_fun_pow, fderiv_apply, div_eq_mul_inv, tanh_eq_sinh_div_cosh, Pi.single_apply]
    field_simp
    ring
  · simp (disch := fun_prop) [fderiv_fun_sum, fderiv_const_mul, sum_div]
    congr with i
    have := q i
    field_simp
