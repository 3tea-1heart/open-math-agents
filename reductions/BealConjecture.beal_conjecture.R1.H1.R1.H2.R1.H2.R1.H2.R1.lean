import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H2_R1_H2_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ {a b c p : ℕ}, a ≤ 300 → 0 < a → 0 < b → 2 ≤ c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → 113 ≤ p →
    b % 2 = 1 → c % 2 = 1 → b.Coprime 15 → ¬ 3 ∣ b → ¬ 5 ∣ b → ¬ 3 ∣ c →
    2 ∣ a → ¬ 3 ∣ a → 32 ∣ a ^ 5 → b % 8 = c % 8 → a % 3 = b % 3 → c % 3 ≠ b % 3 →
    a ^ 5 + b ^ p = c ^ 3 →
    (11 ∣ c ∨ 19 ∣ a) ∧ 29 ∣ a * c

def H2 : Prop :=
  ∀ {a b c p : ℕ}, 300 < a → 0 < a → 0 < b → 2 ≤ c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → 113 ≤ p →
    b % 2 = 1 → c % 2 = 1 → b.Coprime 15 → ¬ 3 ∣ b → ¬ 5 ∣ b → ¬ 3 ∣ c →
    2 ∣ a → ¬ 3 ∣ a → 32 ∣ a ^ 5 → b % 8 = c % 8 → a % 3 = b % 3 → c % 3 ≠ b % 3 →
    a ^ 5 + b ^ p = c ^ 3 →
    (11 ∣ c ∨ 19 ∣ a) ∧ 29 ∣ a * c

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 a b c p
  by_cases h : a ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
