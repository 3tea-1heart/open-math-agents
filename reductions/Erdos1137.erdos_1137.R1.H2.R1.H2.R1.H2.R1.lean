import OMAReductions.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H2_R1

/-- Tail range `303 < K`, even `K`. -/
def H1 : Prop :=
  ∀ K : ℕ, 303 < K → Even K → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ∃ m : ℕ, m < x ∧ ∀ n : ℕ, n < x →
      K * (primeGap n * primeGap (n - 1)) ≤ (primeGap m) ^ 2

/-- Tail range `303 < K`, odd `K`. -/
def H2 : Prop :=
  ∀ K : ℕ, 303 < K → Odd K → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ∃ m : ℕ, m < x ∧ ∀ n : ℕ, n < x →
      K * (primeGap n * primeGap (n - 1)) ≤ (primeGap m) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 K hgt
  rcases Nat.even_or_odd K with he | ho
  · exact h1 K hgt he
  · exact h2 K hgt ho

end OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H2_R1
