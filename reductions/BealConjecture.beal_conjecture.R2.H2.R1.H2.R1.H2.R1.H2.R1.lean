import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at u = 600.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ u v : ℕ, 300 < u → u ≤ 600 → ∀ t : ℤ, 0 < u → 1 < v → u.Coprime v → ¬ 3 ∣ v →
    (∀ q : ℕ, q.Prime → q ∣ v → q % 6 = 1) →
    4 * (v : ℤ) ^ 23 ≠ 3 ^ 43 * (u : ℤ) ^ 46 + t ^ 2

def H2 : Prop :=
  ∀ u v : ℕ, 600 < u → ∀ t : ℤ, 0 < u → 1 < v → u.Coprime v → ¬ 3 ∣ v →
    (∀ q : ℕ, q.Prime → q ∣ v → q % 6 = 1) →
    4 * (v : ℤ) ^ 23 ≠ 3 ^ 43 * (u : ℤ) ^ 46 + t ^ 2

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 u v hlo
  by_cases h : u ≤ 600
  · exact h1 u v hlo h
  · exact h2 u v (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1
