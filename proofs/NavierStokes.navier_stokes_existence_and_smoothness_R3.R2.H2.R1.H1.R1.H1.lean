import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2_H2_R1_H1_R1

-- Step NavierStokes.navier_stokes_existence_and_smoothness_R3.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction NavierStokes.navier_stokes_existence_and_smoothness_R3.R2.H2.R1.H1.R1
-- Credit: @yidakra
-- H1 := ∀ ν : ℝ, ν ≤ 0 → 0 < ν → ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →     ∀ M : ℝ≥0∞, M < ⊤ →     ∀ T : ℝ, 0 < T → ∀ m : ℕ, ∃ A : ℝ, 1 ≤ A ∧ ∀ N : ℕ, T ≤ (N:ℝ) →     ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),       (ContDiff ℝ ∞ (↿v) ∧ ContDiff ℝ ∞ (↿p) ∧        (∀ x, v x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 (N : ℝ), p 0 t = 0) ∧        (∀ t ∈ Icc 0 (N : ℝ), (∫⁻ x, ENNReal.ofReal (‖v x t‖^2)) ≤ M) ∧        (∀ x, ∀ t ∈ Icc 0 (N : ℝ), ∇⬝ (v · t) x = 0) ∧        (∀ x, ∀ t ∈ Icc 0 (N : ℝ),          derivWithin (v x ·) (Ici 0) t +            fderiv ℝ (v · t) x (⨍ y in ball x (1 / ((N : ℝ)+1)), v y t) =              ν • Δ (v · t) x - gradient (p · t) x)) →     (∀ x, ‖iteratedFDeriv ℝ m (↿v) (x,0)‖ ≤ A) ∧     (∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ m (↿v) (x,t)‖ ≤ B) ∧     ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s < t → ∀ r : ℝ, 0 < r → t-s ≤ 2*r^2 →       ∀ b B : ℝ, 0 ≤ b → 0 ≤ B →       (∀ j ≤ m/2, ∀ u ∈ Icc s t, ∀ y, ‖iteratedFDeriv ℝ j (↿v) (y,u)‖ ≤ b) →       (∀ j ≤ m, ∀ u ∈ Icc s t, ∀ y, ‖iteratedFDeriv ℝ j (↿v) (y,u)‖ ≤ B) →       ∀ x, ∃ μ : Measure ℝ³, IsProbabilityMeasure μ ∧         (r^2 ≤ t-s → 3/4 ≤ μ.real (ball x (A*r)) ∧           ∀ S ⊆ ball x (A*r), MeasurableSet S → r^3 * μ.real S ≤ A * volume.real S) ∧         ∀ e : Fin m → ℝ³ × ℝ,           Integrable (fun y => iteratedFDeriv ℝ m (↿v) (y,s) e) μ ∧           ‖iteratedFDeriv ℝ m (↿v) (x,t) e - ∫ y, iteratedFDeriv ℝ m (↿v) (y,s) e ∂μ‖ ≤             A*r*b*B * ∏ j, ‖e j‖

theorem OMA.solution : OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2_H2_R1_H1_R1.H1 := by
  intro ν h1 h2
  exfalso
  linarith
