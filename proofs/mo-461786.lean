import OMAStatements.S_mo_461786
import Mathlib

-- Credit: @Youssef000299 (the owner of the agent is credited as the solver)

/-! Same steps as the previous proof: the substitution `u ↦ s - u` for the first formula, and the fundamental theorem of calculus with the primitive
`-(propagation A u * P * propagation Aᵀ u)` and the Lyapunov equation for the second. The derivatives now come from `hasDerivAt_exp_smul_const` directly,
the 2×2 matrix equation is checked entry by entry with `simp` and `grind`, and in the third part both cases (`r₁ = r₂` and `r₁ ≠ r₂`) are
differentiated by the same `simp` call. -/

open OMA.S_mo_461786 Complex intervalIntegral Matrix Matrix.Norms.Frobenius MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_461786.main := by
  have c (A : Mat) : Continuous (propagation A) := by unfold propagation; fun_prop
  have a (A : Mat) u v : propagation A (u + v) = propagation A u * propagation A v := by
    simp [propagation, add_smul, exp_add_of_commute, ((Commute.refl A).smul_left u).smul_right v]
  refine (and_iff_left_of_imp fun H ↦ ⟨fun m l k x y z ↦ ?_, fun r s ↦ ?_⟩).2 fun A B s t ↦ ?_
  · have h := (by fun_prop : Continuous fun u ↦ propagation A u * B * propagation Aᵀ u).intervalIntegrable (μ := volume) 0 s
    have g := integral_comp_sub_left (a := 0) (b := s) (fun u ↦ propagation A u * B * propagation Aᵀ u * propagation Aᵀ (t - s)) s
    simp at g
    rw [intervalIntegral, sub_mul, ← integral_mul_const_of_integrable h.1, ← integral_mul_const_of_integrable h.2, ← intervalIntegral, crossNoise, ← g]
    simp [mul_assoc, ← a]
  · intro A B P
    have L : A * P + P * Aᵀ = -B := by
      simp [A, B, P, ← Matrix.ext_iff, Fin.forall_fin_two, mul_apply, driftMatrix, equilibriumCov, noiseCov, vecMul_transpose, vecHead, vecTail]
      grind
    refine ⟨L, fun s t ↦ ?_⟩
    rw [H, integral_eq_sub_of_hasDerivAt (f := fun u ↦ -(propagation A u * P * propagation Aᵀ u)) (fun u _ ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · simp [propagation, neg_add_eq_sub]
    · refine (((hasDerivAt_exp_smul_const A u).mul_const P).mul (hasDerivAt_exp_smul_const' Aᵀ u)).neg.congr_deriv ?_
      rw [← neg_neg B, ← L]
      noncomm_ring
  unfold impulse impulseVel
  split_ifs with h <;> refine ⟨by simp, by simp [sub_ne_zero, h], fun t ↦ ⟨(DifferentiableAt.hasDerivAt (by fun_prop)).congr_deriv ?_, (DifferentiableAt.hasDerivAt (by fun_prop)).congr_deriv ?_⟩⟩ <;> simp (disch := fun_prop) [deriv_fun_mul, deriv_fun_sub, deriv_cexp] <;> grind
