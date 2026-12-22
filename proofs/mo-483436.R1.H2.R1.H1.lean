import OMAReductions.R_mo_483436_R1_H2_R1


theorem OMA.solution : OMA.R_mo_483436_R1_H2_R1.H1 := by
  intro output
  constructor
  · intro hne y
    cases h : output y with
    | nil => exact absurd h (hne y)
    | cons _ _ => simp
  · intro hlen y hnil
    have h := hlen y
    rw [hnil] at h
    simp at h
