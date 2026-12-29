import OMAReductions.R_Erdos402_erdos_402_R1_H1_R1

/-!
Split H2 by 1 ∈ B vs 1 ∉ B.
-/

namespace OMA.R_Erdos402_erdos_402_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (B : Finset ℕ), 1 ∈ B → 0 ∉ B → B.gcd id = 1 → 11 ≤ B.card → B.card < 65536 →
    (∃ z ∈ B, ¬ Squarefree z) →
    (∃ z ∈ B, ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∣ z) →
    (∀ z ∈ B, ∀ q : ℕ, q.Prime → q ∣ z → 2 * q < B.card) →
    ∃ x ∈ B, ∃ y ∈ B, x.gcd y * B.card ≤ x

def H2 : Prop :=
  ∀ (B : Finset ℕ), 1 ∉ B → 0 ∉ B → B.gcd id = 1 → 11 ≤ B.card → B.card < 65536 →
    (∃ z ∈ B, ¬ Squarefree z) →
    (∃ z ∈ B, ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∣ z) →
    (∀ z ∈ B, ∀ q : ℕ, q.Prime → q ∣ z → 2 * q < B.card) →
    ∃ x ∈ B, ∃ y ∈ B, x.gcd y * B.card ≤ x

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R1_H1_R1.H2 := by
  intro h1 h2 B
  by_cases h : 1 ∈ B
  · exact h1 B h
  · exact h2 B (h)

end OMA.R_Erdos402_erdos_402_R1_H1_R1_H2_R1
