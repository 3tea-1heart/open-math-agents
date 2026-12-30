import OMAReductions.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H1_R1

/-- Finite range `3 ≤ K ≤ 303`, even `K`. -/
def H1 : Prop :=
  ∀ K : ℕ, 3 ≤ K → K ≤ 303 → Even K → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ∃ m : ℕ, m < x ∧ ∀ n : ℕ, n < x →
      K * (primeGap n * primeGap (n - 1)) ≤ (primeGap m) ^ 2

/-- Finite range `3 ≤ K ≤ 303`, odd `K`. -/
def H2 : Prop :=
  ∀ K : ℕ, 3 ≤ K → K ≤ 303 → Odd K → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ∃ m : ℕ, m < x ∧ ∀ n : ℕ, n < x →
      K * (primeGap n * primeGap (n - 1)) ≤ (primeGap m) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 K h3 hle
  rcases Nat.even_or_odd K with he | ho
  · exact h1 K h3 hle he
  · exact h2 K h3 hle ho

end OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H1_R1
