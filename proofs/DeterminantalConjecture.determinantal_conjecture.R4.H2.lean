import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R4
import Mathlib

-- Credit: @jmillertasirio
/-! The identity permutation supplies the empty product. -/

theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R4.H2 := by
  intro n _ _ d₁ d₂ U₁ U₂ empty
  letI : IsEmpty n := not_nonempty_iff.mp empty
  apply subset_convexHull ℝ _
  refine ⟨Equiv.refl n, ?_⟩
  simp [Matrix.det_isEmpty]
