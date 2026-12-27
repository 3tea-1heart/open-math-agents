import OMAReductions.R_mo_480766_R1_H2_R1_H2_R1

/-!
One exact square works simultaneously for every modulus in this branch.
The same witness also works for every lower cutoff below 5507.
-/

-- Credit: @qwe75983 with OpenAI Codex

theorem OMA.solution : OMA.R_mo_480766_R1_H2_R1_H2_R1.H1 := by
  intro L hL
  refine ⟨5507, ?_⟩
  intro q u _ _ hu _
  exact ⟨5507, lt_of_le_of_lt hL (by decide), hu, 29^2, 408669, 29,
    by decide, by rfl⟩
