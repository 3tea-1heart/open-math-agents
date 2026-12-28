import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H1_R1

/-!
Split H3 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ {a b x y p k : ℕ}, a ≤ 300 → 0 < a → 0 < b → 3 ≤ x → 4 ≤ y → 3 ≤ k →
    Nat.Coprime a b → Even a → Odd b →
    (¬ ∃ s : ℕ, 0 < s ∧ a = 2 ^ s) → (¬ ∃ s : ℕ, 0 < s ∧ b = 2 ^ s) →
    2 < p → p.Prime → Odd x → Even y → Odd k → Nat.Coprime x y →
    p % 8 = 1 →
    (∀ s : ℕ, 1 ≤ s → s + 2 ≤ x → 2 ^ s ∣ y → Nat.ModEq (2 ^ (s + 2)) p 1) →
    a ^ x + b ^ y ≠ p ^ k

def H2 : Prop :=
  ∀ {a b x y p k : ℕ}, 300 < a → 0 < a → 0 < b → 3 ≤ x → 4 ≤ y → 3 ≤ k →
    Nat.Coprime a b → Even a → Odd b →
    (¬ ∃ s : ℕ, 0 < s ∧ a = 2 ^ s) → (¬ ∃ s : ℕ, 0 < s ∧ b = 2 ^ s) →
    2 < p → p.Prime → Odd x → Even y → Odd k → Nat.Coprime x y →
    p % 8 = 1 →
    (∀ s : ℕ, 1 ≤ s → s + 2 ≤ x → 2 ^ s ∣ y → Nat.ModEq (2 ^ (s + 2)) p 1) →
    a ^ x + b ^ y ≠ p ^ k

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 a b x y p k
  by_cases h : a ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H1_R1_H3_R1
