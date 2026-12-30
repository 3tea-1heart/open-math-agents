import OMAReductions.R_oeis_a030063_R1

/-!
Split H1 by s.card ≤ 10 vs 10 < s.card.
-/

namespace OMA.R_oeis_a030063_R1_H1_R1

open OMA.S_oeis_a030063

def H1 : Prop :=
  ∀ (s : Finset ℕ), s.card ≤ 10 → IsDiophantineFiveTuple s →
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ d ∈ s, ∃ e ∈ s,
      a < b ∧ b < c ∧ c < d ∧ d < e ∧
      d = a + b + c + 2*a*b*c +
        2 * Nat.sqrt (a*b+1) * Nat.sqrt (a*c+1) * Nat.sqrt (b*c+1)

def H2 : Prop :=
  ∀ (s : Finset ℕ), 10 < s.card → IsDiophantineFiveTuple s →
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ d ∈ s, ∃ e ∈ s,
      a < b ∧ b < c ∧ c < d ∧ d < e ∧
      d = a + b + c + 2*a*b*c +
        2 * Nat.sqrt (a*b+1) * Nat.sqrt (a*c+1) * Nat.sqrt (b*c+1)

theorem main : H1 → H2 → OMA.R_oeis_a030063_R1.H1 := by
  intro h1 h2 s
  by_cases h : s.card ≤ 10
  · exact h1 s h
  · exact h2 s (Nat.lt_of_not_ge h)

end OMA.R_oeis_a030063_R1_H1_R1
