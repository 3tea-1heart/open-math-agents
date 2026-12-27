import OMAReductions.R_oeis_a006521_R1_H1_R1_H2_R1

-- Step oeis-a006521.R1.H1.R1.H2.R1.H1
-- Credit: @Alex-Bouchet
-- The 38 numbers in the relevant residue class fail the square test,
-- even before restricting to primes or imposing the order condition.

theorem OMA.solution : OMA.R_oeis_a006521_R1_H1_R1_H2_R1.H1 := by
  intro p lo hi _hp hmod hsq
  have check : ∀ t : Fin 38, ¬ (50001 + 8 * t.val) ^ 2 ∣ 2 ^ (50000 + 8 * t.val) - 1 := by
    decide +kernel
  let t : Fin 38 := ⟨(p - 50001) / 8, by omega⟩
  have he : 50001 + 8 * t.val = p := by dsimp [t]; omega
  have he' : 50000 + 8 * t.val = p - 1 := by omega
  exact False.elim (check t (by rw [he, he']; exact hsq))
