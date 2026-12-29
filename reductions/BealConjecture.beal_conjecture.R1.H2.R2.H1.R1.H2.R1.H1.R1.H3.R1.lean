import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1_H2_R1_H1_R1

/-!
Split H3 at p = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1_H2_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ {p q a b w : ℕ}, p ≤ 300 → p.Prime → q.Prime → 2 < p → p ≤ q →
    0 < a → 0 < b → 2 ≤ w →
    a.Coprime b → a.Coprime w → b.Coprime w →
    (2 ∣ b ∧ a % 2 = 1 ∧ w % 2 = 1 ∧ a % 8 = 1 ∧ 8 ∣ b ^ q) →
    (((4 ≤ q ∨ b % 4 = 0) ∧ a % 16 = 1) ∨ (q = 3 ∧ b % 4 = 2 ∧ a % 16 = 9)) →
    a ^ p + b ^ q ≠ w ^ 4

def H2 : Prop :=
  ∀ {p q a b w : ℕ}, 300 < p → p.Prime → q.Prime → 2 < p → p ≤ q →
    0 < a → 0 < b → 2 ≤ w →
    a.Coprime b → a.Coprime w → b.Coprime w →
    (2 ∣ b ∧ a % 2 = 1 ∧ w % 2 = 1 ∧ a % 8 = 1 ∧ 8 ∣ b ^ q) →
    (((4 ≤ q ∨ b % 4 = 0) ∧ a % 16 = 1) ∨ (q = 3 ∧ b % 4 = 2 ∧ a % 16 = 9)) →
    a ^ p + b ^ q ≠ w ^ 4

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 p q a b w
  by_cases h : p ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1_H2_R1_H1_R1_H3_R1
