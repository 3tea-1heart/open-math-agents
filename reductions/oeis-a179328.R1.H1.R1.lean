import OMAReductions.R_oeis_a179328_R1

namespace OMA.R_oeis_a179328_R1_H1_R1

/-- Initial prime-denominator slice `n = 0 ∧ m < 7`: certified by `q = 7` with `(7 - 5) / (11 - 7) = 1 / 2`. -/
def H1 : Prop :=
  ∀ n m : ℕ, (n = 0 ∧ m < 7) → ∃ q : ℕ, q.Prime ∧ m < q ∧
    ((((q - Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1) : ℕ) : ℚ) /
      ((Nat.nth Nat.Prime (Nat.count Nat.Prime q + 1) - q : ℕ) : ℚ)).den
      = Nat.nth Nat.Prime n)

/-- Remaining parameters `¬ (n = 0 ∧ m < 7)`. -/
def H2 : Prop :=
  ∀ n m : ℕ, ¬ (n = 0 ∧ m < 7) → ∃ q : ℕ, q.Prime ∧ m < q ∧
    ((((q - Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1) : ℕ) : ℚ) /
      ((Nat.nth Nat.Prime (Nat.count Nat.Prime q + 1) - q : ℕ) : ℚ)).den
      = Nat.nth Nat.Prime n)

theorem main : H1 → H2 → OMA.R_oeis_a179328_R1.H1 := by
  intro h1 h2 n m
  by_cases hc : n = 0 ∧ m < 7
  · exact h1 n m hc
  · exact h2 n m hc

end OMA.R_oeis_a179328_R1_H1_R1
