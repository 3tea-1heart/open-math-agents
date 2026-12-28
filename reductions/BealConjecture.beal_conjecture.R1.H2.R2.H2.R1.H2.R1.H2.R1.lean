import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1_H2_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ {a b s t p : ℕ}, a ≤ 300 → 1 < a → a < b → 0 < s → 0 < t → a.Coprime b →
    s.Coprime t → p.Prime → 7 ≤ p → (p % 8 = 1 ∨ p % 8 = 7) →
    p ∣ a * b → ¬ p ∣ t → (p % 4 = 1 ∨ 5 ∣ a * b) →
    2 ∣ t → s % 2 = 1 → 16 ∣ t ^ 4 →
    ((2 ∣ a ∧ b % 2 = 1) ∨ (2 ∣ b ∧ a % 2 = 1)) →
    a.Coprime (p ^ 2 * s ^ 4 + t ^ 4) → b.Coprime (p ^ 2 * s ^ 4 + t ^ 4) →
    ¬ p ∣ p ^ 2 * s ^ 4 + t ^ 4 →
    (p ^ 2 * s ^ 4 + t ^ 4) % 16 = 1 → 17 ≤ p ^ 2 * s ^ 4 + t ^ 4 →
    (∀ q : ℕ, q.Prime → q ∣ p ^ 2 * s ^ 4 + t ^ 4 → q % 8 = 1) →
    a ^ 4 + b ^ 4 ≠ (p ^ 2 * s ^ 4 + t ^ 4) ^ p

def H2 : Prop :=
  ∀ {a b s t p : ℕ}, 300 < a → 1 < a → a < b → 0 < s → 0 < t → a.Coprime b →
    s.Coprime t → p.Prime → 7 ≤ p → (p % 8 = 1 ∨ p % 8 = 7) →
    p ∣ a * b → ¬ p ∣ t → (p % 4 = 1 ∨ 5 ∣ a * b) →
    2 ∣ t → s % 2 = 1 → 16 ∣ t ^ 4 →
    ((2 ∣ a ∧ b % 2 = 1) ∨ (2 ∣ b ∧ a % 2 = 1)) →
    a.Coprime (p ^ 2 * s ^ 4 + t ^ 4) → b.Coprime (p ^ 2 * s ^ 4 + t ^ 4) →
    ¬ p ∣ p ^ 2 * s ^ 4 + t ^ 4 →
    (p ^ 2 * s ^ 4 + t ^ 4) % 16 = 1 → 17 ≤ p ^ 2 * s ^ 4 + t ^ 4 →
    (∀ q : ℕ, q.Prime → q ∣ p ^ 2 * s ^ 4 + t ^ 4 → q % 8 = 1) →
    a ^ 4 + b ^ 4 ≠ (p ^ 2 * s ^ 4 + t ^ 4) ^ p

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 a b s t p
  by_cases h : a ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1
