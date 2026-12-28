import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H4_R1

/-!
Split H3 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∀ {a b c x y z : ℕ}, a ≤ 300 → 0 < a → 0 < b → 2 ≤ c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    2 < x → x.Prime → x < y → y.Prime → 2 < z → z.Prime → z ≠ x → z ≠ y →
    (x ≠ 5 ∨ y ≤ 109 ∨ z ≠ 3 ∨ b % 2 ≠ 1 ∨ ¬ b.Coprime 15 ∨ 3 ∣ c) →
    2 ∣ a * b * c → (a + b) % 3 = c % 3 →
    ((2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 8 ∣ a ^ x) ∨
     (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 8 ∣ b ^ y) ∨
     (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 8 ∣ c ^ z)) →
    a ^ x + b ^ y ≠ c ^ z

def H2 : Prop :=
  ∀ {a b c x y z : ℕ}, 300 < a → 0 < a → 0 < b → 2 ≤ c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    2 < x → x.Prime → x < y → y.Prime → 2 < z → z.Prime → z ≠ x → z ≠ y →
    (x ≠ 5 ∨ y ≤ 109 ∨ z ≠ 3 ∨ b % 2 ≠ 1 ∨ ¬ b.Coprime 15 ∨ 3 ∣ c) →
    2 ∣ a * b * c → (a + b) % 3 = c % 3 →
    ((2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 8 ∣ a ^ x) ∨
     (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 8 ∣ b ^ y) ∨
     (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 8 ∣ c ^ z)) →
    a ^ x + b ^ y ≠ c ^ z

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro h1 h2 a b c x y z
  by_cases h : a ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H4_R1_H3_R1
