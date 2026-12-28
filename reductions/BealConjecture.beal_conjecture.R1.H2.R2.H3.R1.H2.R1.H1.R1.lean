import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H3_R1_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ {p u v w a b : ℕ}, p ≤ 300 → p.Prime → 5 ≤ p → 0 < v → v < u → 5 ≤ a → 0 < b →
    w = a * b → u.Coprime v → u.Coprime w → v.Coprime w →
    u % 2 = 1 → v % 2 = 1 → a % 4 = 1 → b % 4 = 1 →
    (w % 8 = 1 ↔ u ^ 2 % 16 = v ^ 2 % 16) →
    (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ b → q ≠ p → (4 * p) ∣ q - 1) →
    u ^ 2 + v ^ 2 = 2 * a ^ p →
    (u ^ 2) ^ p + (v ^ 2) ^ p ≠ 2 * w ^ p

def H2 : Prop :=
  ∀ {p u v w a b : ℕ}, 300 < p → p.Prime → 5 ≤ p → 0 < v → v < u → 5 ≤ a → 0 < b →
    w = a * b → u.Coprime v → u.Coprime w → v.Coprime w →
    u % 2 = 1 → v % 2 = 1 → a % 4 = 1 → b % 4 = 1 →
    (w % 8 = 1 ↔ u ^ 2 % 16 = v ^ 2 % 16) →
    (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ b → q ≠ p → (4 * p) ∣ q - 1) →
    u ^ 2 + v ^ 2 = 2 * a ^ p →
    (u ^ 2) ^ p + (v ^ 2) ^ p ≠ 2 * w ^ p

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 p u v w a b
  by_cases h : p ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H3_R1_H2_R1_H1_R1
