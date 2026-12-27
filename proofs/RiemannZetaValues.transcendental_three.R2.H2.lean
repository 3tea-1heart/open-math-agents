import OMAReductions.R_RiemannZetaValues_transcendental_three_R2
import Mathlib

/-!
# Direct Bridge Proof `RiemannZetaValues.transcendental_three.R2.H2`

-/

theorem OMA.solution : OMA.R_RiemannZetaValues_transcendental_three_R2.H2 := by
  intro hAI
  have h := hAI.transcendental (some 0)
  have h' : Transcendental ℚ (riemannZeta (2 * (0 : ℕ) + 3)) :=
    h.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  simpa using h'

