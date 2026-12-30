import OMAReductions.R_oeis_a256855_R1_H3_R1

-- Step: oeis-a256855.R1.H3.R1.H1
-- Method: a bounded witness search for every n, decided by the kernel; z is written as w - 36.

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a256855_R1_H3_R1.H1 := by
  intro n h
  have : ∃ x < (21 : ℕ), ∃ y < (21 : ℕ), ∃ w < (73 : ℕ), (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 +
      3 * (y : ℤ) * (3 * y + 1) / 2 + ((w : ℤ) - 36) * (3 * ((w : ℤ) - 36) + 1) / 2 := by
    interval_cases n <;> decide +kernel
  obtain ⟨x, -, y, -, w, -, h⟩ := this
  exact ⟨x, y, _, h⟩
