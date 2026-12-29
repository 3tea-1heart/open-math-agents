import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H1_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ {a b i y p k : ℕ}, a ≤ 300 → 0 < a → 0 < b → 2 ≤ i → 3 ≤ y → 3 ≤ k →
    Nat.Coprime a b → Even a → Odd b →
    (¬ ∃ s : ℕ, 0 < s ∧ a = 2 ^ s) → (¬ ∃ s : ℕ, 0 < s ∧ b = 2 ^ s) →
    2 < p → p.Prime → Odd y → Odd k → Nat.Coprime (2 * i) y →
    b % 8 = p % 8 → Nat.ModEq (2 ^ (2 * i)) (b ^ y) (p ^ k) →
    a ^ (2 * i) + b ^ y ≠ p ^ k

def H2 : Prop :=
  ∀ {a b i y p k : ℕ}, 300 < a → 0 < a → 0 < b → 2 ≤ i → 3 ≤ y → 3 ≤ k →
    Nat.Coprime a b → Even a → Odd b →
    (¬ ∃ s : ℕ, 0 < s ∧ a = 2 ^ s) → (¬ ∃ s : ℕ, 0 < s ∧ b = 2 ^ s) →
    2 < p → p.Prime → Odd y → Odd k → Nat.Coprime (2 * i) y →
    b % 8 = p % 8 → Nat.ModEq (2 ^ (2 * i)) (b ^ y) (p ^ k) →
    a ^ (2 * i) + b ^ y ≠ p ^ k

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 a b i y p k
  by_cases h : a ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H1_R1_H1_R1
