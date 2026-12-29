import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1_H3_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ {a b c z : ℕ}, a ≤ 300 → 0 < a → 0 < b → 2 ≤ c → 2 ≤ max a b →
    a.Coprime b → a.Coprime c → b.Coprime c →
    z.Prime → 7 ≤ z →
    2 ∣ a * b * c → (a + b) % 3 = c % 3 →
    ((2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 8 ∣ a ^ 3) ∨
     (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 32 ∣ b ^ 5 ∧ a ^ 3 % 32 = c ^ z % 32) ∨
     (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 128 ∣ c ^ z ∧ 128 ∣ a ^ 3 + b ^ 5 ∧
       ((a % 8 = 1 ∨ a % 8 = 7) → 16 ∣ a + b) ∧
       ((a % 8 = 3 ∨ a % 8 = 5) → (a + b) % 16 = 8))) →
    (3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ 5 % 27 = c ^ z % 27) →
    (3 ∣ b → (a % 3 = 1 → c % 9 = 1) ∧ (a % 3 = 2 → c % 9 = 8)) →
    (3 ∣ c → (a % 3 = 1 → b % 9 = 8) ∧ (a % 3 = 2 → b % 9 = 1)) →
    a ^ 3 + b ^ 5 ≠ c ^ z

def H2 : Prop :=
  ∀ {a b c z : ℕ}, 300 < a → 0 < a → 0 < b → 2 ≤ c → 2 ≤ max a b →
    a.Coprime b → a.Coprime c → b.Coprime c →
    z.Prime → 7 ≤ z →
    2 ∣ a * b * c → (a + b) % 3 = c % 3 →
    ((2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 8 ∣ a ^ 3) ∨
     (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 32 ∣ b ^ 5 ∧ a ^ 3 % 32 = c ^ z % 32) ∨
     (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 128 ∣ c ^ z ∧ 128 ∣ a ^ 3 + b ^ 5 ∧
       ((a % 8 = 1 ∨ a % 8 = 7) → 16 ∣ a + b) ∧
       ((a % 8 = 3 ∨ a % 8 = 5) → (a + b) % 16 = 8))) →
    (3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ 5 % 27 = c ^ z % 27) →
    (3 ∣ b → (a % 3 = 1 → c % 9 = 1) ∧ (a % 3 = 2 → c % 9 = 8)) →
    (3 ∣ c → (a % 3 = 1 → b % 9 = 8) ∧ (a % 3 = 2 → b % 9 = 1)) →
    a ^ 3 + b ^ 5 ≠ c ^ z

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1_H3_R1.H1 := by
  intro h1 h2 a b c z
  by_cases h : a ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1_H3_R1_H1_R1
