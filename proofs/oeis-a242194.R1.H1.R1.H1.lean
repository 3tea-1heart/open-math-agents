import OMAReductions.R_oeis_a242194_R1_H1_R1

-- Step oeis-a242194.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a242194.R1.H1.R1
-- Credit: @Whiteoak789
-- H1 := ∀ (e : ℕ → ℤ), e 0 = 0 → e 0 = 1 →     (∀ m : ℕ, 1 ≤ m →       ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * k) : ℤ) * e k = 0) →     ∀ n : ℕ, 8 ≤ n → Even n →       ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ (e n).natAbs ∧ ∀ k < n, ¬ p ∣ (e k).natAbs

theorem OMA.solution : OMA.R_oeis_a242194_R1_H1_R1.H1 := by
  intro e h0 h1
  omega

