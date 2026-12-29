import OMAStatements.S_mo_413328
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_413328.main := by
  refine ⟨?_, ?_, ?_, by positivity⟩
  · intro t x y
    simp only [OMA.S_mo_413328.flow]
    nlinarith [Real.sin_sq_add_cos_sq (2*Real.pi*t)]
  · intro x y
    simp [OMA.S_mo_413328.flow]
  · have h : HasDerivAt (fun t : ℝ => 2*Real.pi*t) (2*Real.pi) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_mul (2*Real.pi)
    have := h.sin
    simpa [OMA.S_mo_413328.flow] using this
