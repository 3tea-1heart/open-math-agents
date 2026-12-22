import OMAReductions.R_oeis_a152483_R1

namespace OMA.R_oeis_a152483_R1_H1_R1

/-- Initial range `n ≤ 100`: every positive even `n ≤ 100` outside the 16 exceptions is a sum of two odd semiprimes. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 100 →
    (0 < n ∧ Even n ∧ ¬ ∃ a b : ℕ, _root_.OMA.S_oeis_a152483.IsOddSemiprime a ∧ _root_.OMA.S_oeis_a152483.IsOddSemiprime b ∧ n = a + b) →
    (n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 ∨ n = 20 ∨ n = 22 ∨
      n = 26 ∨ n = 28 ∨ n = 32 ∨ n = 38 ∨ n = 52 ∨ n = 62)

/-- Remaining range `100 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    (0 < n ∧ Even n ∧ ¬ ∃ a b : ℕ, _root_.OMA.S_oeis_a152483.IsOddSemiprime a ∧ _root_.OMA.S_oeis_a152483.IsOddSemiprime b ∧ n = a + b) →
    (n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 ∨ n = 20 ∨ n = 22 ∨
      n = 26 ∨ n = 28 ∨ n = 32 ∨ n = 38 ∨ n = 52 ∨ n = 62)

theorem main : H1 → H2 → OMA.R_oeis_a152483_R1.H1 := by
  intro h1 h2 n hcond
  by_cases hle : n ≤ 100
  · exact h1 n hle hcond
  · exact h2 n (by omega) hcond

end OMA.R_oeis_a152483_R1_H1_R1
