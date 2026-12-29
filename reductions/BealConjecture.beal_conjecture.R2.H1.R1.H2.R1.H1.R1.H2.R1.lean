import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H1_R1

/-!
Split H2 at u₀ = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ {u₀ v x b j p l : ℕ}, u₀ ≤ 300 → 0 < u₀ → 0 < v → Odd v → Nat.Coprime (2 * u₀) v →
    3 ≤ x → Odd x → 0 < b → Odd b → 2 ≤ j → Nat.Coprime x (2 * j) →
    Nat.Coprime (2 * u₀ * v) b →
    (¬ ∃ s : ℕ, 0 < s ∧ 2 * u₀ * v = 2 ^ s) → (¬ ∃ s : ℕ, 0 < s ∧ b = 2 ^ s) →
    2 < p → p.Prime → 2 ≤ l →
    (b ^ j + 2 ^ (x - 2) * u₀ ^ x = v ^ x ∨ v ^ x + b ^ j = 2 ^ (x - 2) * u₀ ^ x) →
    v ^ x + 2 ^ (x - 2) * u₀ ^ x ≠ p ^ l

def H2 : Prop :=
  ∀ {u₀ v x b j p l : ℕ}, 300 < u₀ → 0 < u₀ → 0 < v → Odd v → Nat.Coprime (2 * u₀) v →
    3 ≤ x → Odd x → 0 < b → Odd b → 2 ≤ j → Nat.Coprime x (2 * j) →
    Nat.Coprime (2 * u₀ * v) b →
    (¬ ∃ s : ℕ, 0 < s ∧ 2 * u₀ * v = 2 ^ s) → (¬ ∃ s : ℕ, 0 < s ∧ b = 2 ^ s) →
    2 < p → p.Prime → 2 ≤ l →
    (b ^ j + 2 ^ (x - 2) * u₀ ^ x = v ^ x ∨ v ^ x + b ^ j = 2 ^ (x - 2) * u₀ ^ x) →
    v ^ x + 2 ^ (x - 2) * u₀ ^ x ≠ p ^ l

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 u₀ v x b j p l
  by_cases h : u₀ ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H1_R1_H2_R1
