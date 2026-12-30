import OMAReductions.R_oeis_a303255_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a303255_R1_H2_R1_H1_R1.H2 := by
  have key : ∀ m < 301, 150 < m → m % 4 = 3 →
      (OMA.S_oeis_a303255.collatz^[150] m = 1 ∨ OMA.S_oeis_a303255.collatz^[150] m = 2 ∨
        OMA.S_oeis_a303255.collatz^[150] m = 4) := by
    decide +kernel
  have cyc : ∀ n x : ℕ, (x = 1 ∨ x = 2 ∨ x = 4) →
      (OMA.S_oeis_a303255.collatz^[n] x = 1 ∨ OMA.S_oeis_a303255.collatz^[n] x = 2 ∨
        OMA.S_oeis_a303255.collatz^[n] x = 4) := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply]
      apply ih
      rcases hx with rfl | rfl | rfl <;> simp [OMA.S_oeis_a303255.collatz]
  intro m p hlo hhi hmod hp heq
  have hfix : OMA.S_oeis_a303255.collatz^[p * 150] m = m := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed heq 150
  obtain ⟨q, hq⟩ : ∃ q, p * 150 = q + 150 := ⟨p * 150 - 150, by omega⟩
  rw [hq, Function.iterate_add_apply] at hfix
  have := cyc q _ (key m (by omega) hlo hmod)
  rw [hfix] at this
  omega
