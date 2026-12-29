import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H4_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H4_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ {p u v w : ℕ}, p ≤ 300 → p.Prime → 5 ≤ p → 0 < u → 0 < v → 25 ≤ w →
    u.Coprime v → u.Coprime w → v.Coprime w →
    (u % 8 = 3 ∨ u % 8 = 5) → w % 16 = 9 → u ^ 2 < w →
    (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    (16 * w) % p = (16 * u ^ 2 + v ^ 2) % p →
    (3 ∣ u ∨ 3 ∣ v ∨ w % 3 = 2) →
    (u ^ 2) ^ p + (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p ≠ w ^ p

def H2 : Prop :=
  ∀ {p u v w : ℕ}, 300 < p → p.Prime → 5 ≤ p → 0 < u → 0 < v → 25 ≤ w →
    u.Coprime v → u.Coprime w → v.Coprime w →
    (u % 8 = 3 ∨ u % 8 = 5) → w % 16 = 9 → u ^ 2 < w →
    (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    (16 * w) % p = (16 * u ^ 2 + v ^ 2) % p →
    (3 ∣ u ∨ 3 ∣ v ∨ w % 3 = 2) →
    (u ^ 2) ^ p + (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p ≠ w ^ p

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H4_R1_H2_R1.H2 := by
  intro h1 h2 p u v w
  by_cases h : p ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H4_R1_H2_R1_H2_R1
