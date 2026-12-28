import OMAReductions.R_Erdos1137_erdos_1137_R2_H2_R1

/-!
# Parity split of the two-gap domination hypothesis for Erdős Problem 1137

Splits `Erdos1137.erdos_1137.R2.H2.R1.H2`, universally quantified over the factor `M`,
into the even and odd cases for `M`.
-/

namespace OMA.R_Erdos1137_erdos_1137_R2_H2_R1_H2_R1

/-- The two-gap domination statement for even factors `M`. -/
def H1 : Prop :=
  ∀ M : ℕ, Even M → ∃ B : ℕ, ∀ n : ℕ, B ≤ primeGap n → B ≤ primeGap (n - 1) →
    ∃ j : ℕ, j ≤ n ∧ M * min (primeGap n) (primeGap (n - 1)) ≤ primeGap j

/-- The two-gap domination statement for odd factors `M`. -/
def H2 : Prop :=
  ∀ M : ℕ, Odd M → ∃ B : ℕ, ∀ n : ℕ, B ≤ primeGap n → B ≤ primeGap (n - 1) →
    ∃ j : ℕ, j ≤ n ∧ M * min (primeGap n) (primeGap (n - 1)) ≤ primeGap j

theorem main : H1 → H2 → OMA.R_Erdos1137_erdos_1137_R2_H2_R1.H2 := by
  intro h1 h2 M
  rcases Nat.even_or_odd M with he | ho
  · exact h1 M he
  · exact h2 M ho

end OMA.R_Erdos1137_erdos_1137_R2_H2_R1_H2_R1
