import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1_H1_R1_H2_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ {a b s t p : ℕ}, a ≤ 300 → 1 < a → a < b → 0 < s → s < t →
    a.Coprime b → s.Coprime t →
    a.Coprime (s ^ 4 + t ^ 4) → b.Coprime (s ^ 4 + t ^ 4) →
    ((2 ∣ a ∧ b % 2 = 1) ∨ (2 ∣ b ∧ a % 2 = 1)) →
    ((2 ∣ s ∧ t % 2 = 1) ∨ (2 ∣ t ∧ s % 2 = 1)) →
    p.Prime → 5 ≤ p → (p % 4 = 1 ∨ 5 ∣ a * b) →
    2993 ≤ s ^ 4 + t ^ 4 → ¬ 17 ∣ s ^ 4 + t ^ 4 → (s ^ 4 + t ^ 4) % 16 = 1 →
    (¬ ∃ m : ℕ, s ^ 4 + t ^ 4 = m ^ 2) →
    (∀ q : ℕ, q.Prime → q ∣ s ^ 4 + t ^ 4 → 41 ≤ q ∧ q % 8 = 1) →
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 41 ≤ q ∧ 73 ≤ r ∧ q < r ∧
      q ∣ s ^ 4 + t ^ 4 ∧ r ∣ s ^ 4 + t ^ 4) →
    a ^ 4 + b ^ 4 ≠ (s ^ 4 + t ^ 4) ^ p

def H2 : Prop :=
  ∀ {a b s t p : ℕ}, 300 < a → 1 < a → a < b → 0 < s → s < t →
    a.Coprime b → s.Coprime t →
    a.Coprime (s ^ 4 + t ^ 4) → b.Coprime (s ^ 4 + t ^ 4) →
    ((2 ∣ a ∧ b % 2 = 1) ∨ (2 ∣ b ∧ a % 2 = 1)) →
    ((2 ∣ s ∧ t % 2 = 1) ∨ (2 ∣ t ∧ s % 2 = 1)) →
    p.Prime → 5 ≤ p → (p % 4 = 1 ∨ 5 ∣ a * b) →
    2993 ≤ s ^ 4 + t ^ 4 → ¬ 17 ∣ s ^ 4 + t ^ 4 → (s ^ 4 + t ^ 4) % 16 = 1 →
    (¬ ∃ m : ℕ, s ^ 4 + t ^ 4 = m ^ 2) →
    (∀ q : ℕ, q.Prime → q ∣ s ^ 4 + t ^ 4 → 41 ≤ q ∧ q % 8 = 1) →
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 41 ≤ q ∧ 73 ≤ r ∧ q < r ∧
      q ∣ s ^ 4 + t ^ 4 ∧ r ∣ s ^ 4 + t ^ 4) →
    a ^ 4 + b ^ 4 ≠ (s ^ 4 + t ^ 4) ^ p

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 a b s t p
  by_cases h : a ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1
