import OMAStatements.S_mo_463146
import Mathlib

/-! The previous proof computed the partial derivatives of the density through hand-made `HasDerivAt` lemmas for its logarithm. Here `simp` differentiates
`density` directly (with `fun_prop` discharging differentiability) and `ring_nf` checks the two stationary equations. In the first part the step is `t ^ 2`
for a small `t` with `(K + C) t < σ`, taken from a limit instead of an explicit quotient. The remaining parts follow the previous proof. -/

open OMA.S_mo_463146 MeasureTheory ProbabilityTheory
theorem OMA.solution : type_of% @OMA.S_mo_463146.main := by
  refine ⟨fun E _ _ X W R σ C i j H K ↦ ?_, fun p m v f θ D P M h g x ↦ ?_, ?_, ?_, fun v i x ↦ ?_, fun x ↦ ?_⟩
  · have ⟨t, p, r, q⟩ := (((continuous_const_mul (K + C)).tendsto' 0 0 (by simp)).eventually_lt_const i |>.and (gt_mem_nhds one_pos)).exists_gt
    have h : t ^ 2 ∈ Set.Ioo 0 1 := ⟨by positivity, by nlinarith⟩
    have ⟨a, b, c⟩ := H _ h
    refine ⟨_, h, (lt_div_iff₀ h.1).2 ?_⟩
    have := norm_sub_le (σ • W (t ^ 2) + R (t ^ 2)) (R (t ^ 2))
    simp [norm_smul, b, p.le, abs_of_pos, i, p] at this
    rw [a]
    nlinarith
  · rw [g]
    congr! 2 with u
    grind [deriv_fun_mul (P u) (M u)]
  iterate 2
    intro x y
    unfold density exponent phi drift
    simp (disch := fun_prop) [deriv_fun_mul, deriv_fun_sub]
    ring_nf
  · have h y : density v x y = gaussianPDFReal 0 5 x * gaussianPDFReal (phi x) v y := by
      simp [density, exponent, gaussianPDFReal, sub_eq_add_neg, Real.exp_add]
      ring_nf
    simp [h, integral_const_mul, integral_gaussianPDFReal_eq_one, i]
  · have h v a b : conditionalDrift v a b x = a * x - b * phi x := by
      unfold conditionalDrift drift
      simp [integral_sub (integrable_const _) (Integrable.const_mul (f := fun y ↦ y) ((memLp_id_gaussianReal 1).integrable le_rfl) _), integral_const_mul b fun y ↦ y]
    unfold proposed phi
    simp [h, phi]
    grind
