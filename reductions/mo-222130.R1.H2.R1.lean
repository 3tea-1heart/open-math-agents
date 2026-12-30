import OMAReductions.R_mo_222130_R1

/-!
Split H2 at S.card = 10.
-/

namespace OMA.R_mo_222130_R1_H2_R1

def H1 : Prop :=
  ∀ (S : Finset ℕ), S.card ≤ 10 → ∀ (m : ℕ), (∀ p ∈ S, Nat.Prime p) → 1 ≤ m →
    {(a, b) : ℕ × ℕ | 2 ≤ a ∧ a ≤ b ∧ Nat.Coprime a b ∧
      a.primeFactors ⊆ S ∧ b.primeFactors ⊆ S ∧
      ((a + b).primeFactors.prod id) ^ (m + 1) < (a + b) ^ m}.Finite

def H2 : Prop :=
  ∀ (S : Finset ℕ), 10 < S.card → ∀ (m : ℕ), (∀ p ∈ S, Nat.Prime p) → 1 ≤ m →
    {(a, b) : ℕ × ℕ | 2 ≤ a ∧ a ≤ b ∧ Nat.Coprime a b ∧
      a.primeFactors ⊆ S ∧ b.primeFactors ⊆ S ∧
      ((a + b).primeFactors.prod id) ^ (m + 1) < (a + b) ^ m}.Finite

theorem main : H1 → H2 → OMA.R_mo_222130_R1.H2 := by
  intro h1 h2 S
  by_cases h : S.card ≤ 10
  · exact h1 S h
  · exact h2 S (Nat.lt_of_not_ge h)

end OMA.R_mo_222130_R1_H2_R1
