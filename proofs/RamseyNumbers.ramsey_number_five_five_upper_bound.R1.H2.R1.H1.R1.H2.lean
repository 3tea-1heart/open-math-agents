import OMAReductions.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H2_R1_H1_R1

-- Step RamseyNumbers.ramsey_number_five_five_upper_bound.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction RamseyNumbers.ramsey_number_five_five_upper_bound.R1.H2.R1.H1.R1
-- Credit: @huurou
-- H2 := ∀ n : ℕ, 321 < n → n ≤ 23 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],     G.CliqueFree 4 → Gᶜ.CliqueFree 5 →     (∀ v, G.degree v ≤ 11) → (∃ v, G.degree v = 11) →     G.edgeFinset.card ≤ if n = 21 then 107 else if n = 22 then 114 else 122

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H2_R1_H1_R1.H2 := by
  intro n hLower hUpper
  omega
