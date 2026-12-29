import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R4
import Mathlib

-- Credit: @jmillertasirio
/-!
The monic factor P itself witnesses nonemptiness of the polynomial ring.
-/

theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R4.H2 := by
  intro P _ _ _ _ _ _ _ _ h
  exact False.elim (h ⟨P⟩)
