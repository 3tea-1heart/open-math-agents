import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H4_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀ {a b c p q : ℕ}, a ≤ 300 → 0 < a → a < b → 2 ≤ c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → q.Prime → 3 ≤ p → 5 ≤ q → p ≠ q →
    2 ∣ a * b * c → (a + b) % 3 = c % 3 →
    ((2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 8 ∣ a ^ p) ∨
     (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 8 ∣ b ^ p) ∨
     (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 8 ∣ c ^ q)) →
    a ^ p + b ^ p ≠ c ^ q

def H2 : Prop :=
  ∀ {a b c p q : ℕ}, 300 < a → 0 < a → a < b → 2 ≤ c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → q.Prime → 3 ≤ p → 5 ≤ q → p ≠ q →
    2 ∣ a * b * c → (a + b) % 3 = c % 3 →
    ((2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 8 ∣ a ^ p) ∨
     (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 8 ∣ b ^ p) ∨
     (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 8 ∣ c ^ q)) →
    a ^ p + b ^ p ≠ c ^ q

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2 a b c p q
  by_cases h : a ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H4_R1_H1_R1
