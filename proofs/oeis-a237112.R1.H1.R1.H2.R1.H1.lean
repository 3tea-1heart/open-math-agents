import OMAReductions.R_oeis_a237112_R1_H1_R1_H2_R1

-- Step oeis-a237112.R1.H1.R1.H2.R1.H1
-- Credit: @oneski

/-!
Enumerate r rather than q. Once the filters leave only 359 and 479,
the factorials of 7 and 13 have the required residues 14 and 203.
-/

private theorem classifyFactorialModuli :
    ∀ r : Fin 300, let q := 2 * r.val + 1
      300 < q → q % 8 = 7 → (q % 5 = 1 ∨ q % 5 = 4) →
      r.val.Prime → q.Prime → q = 359 ∨ q = 479 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a237112_R1_H1_R1_H2_R1.H1 := by
  intro q r lo hi hq hr hqr _ h8 h5
  have h : q = 359 ∨ q = 479 := by
    subst q
    exact classifyFactorialModuli ⟨r, by omega⟩ lo h8 h5 hr hq
  rcases h with rfl | rfl
  · refine ⟨7, ?_⟩
    unfold IsSquare
    decide +kernel
  · refine ⟨13, ?_⟩
    unfold IsSquare
    decide +kernel
