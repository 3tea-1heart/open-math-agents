import OMAStatements.S_mo_336187

-- Problem: mo-336187
-- Upstream: formal-conjectures statements/mo-336187.lean (declaration OMA.S_mo_336187.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. test on basis vectors: symmetry gives M01 = M10, the bracket identity gives M10 = -M01 and M11 = 0; the converse by direct computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_336187.main := by
  intro M
  dsimp only
  constructor
  · rintro ⟨hs, hb⟩
    have e1 := hs ![1, 0] ![0, 1]
    have e2 := hb ![1, 0] ![0, 1] ![1, 0]
    have e3 := hb ![1, 0] ![0, 1] ![0, 1]
    simp at e1 e2 e3
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (e1 + e2) / 2
    · linear_combination (e2 - e1) / 2
    · linear_combination e3
  · rintro ⟨h01, h10, h11⟩
    refine ⟨fun u v => ?_, fun u v w => ?_⟩ <;> simp [h01, h10, h11] <;> ring
