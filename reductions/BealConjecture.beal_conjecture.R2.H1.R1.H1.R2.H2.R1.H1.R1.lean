import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p r s v : ℕ, p ≤ 300 → p.Prime → Odd p → 5 ≤ p →
    0 < r → r < s → 0 < v → Odd r → Odd s → Odd v → v % 4 = 1 →
    r.Coprime s → r.Coprime v → s.Coprime v →
    (r ^ 2) ^ p + (s ^ 2) ^ p ≠ 2 * v ^ p

def H2 : Prop :=
  ∀ p r s v : ℕ, 300 < p → p.Prime → Odd p → 5 ≤ p →
    0 < r → r < s → 0 < v → Odd r → Odd s → Odd v → v % 4 = 1 →
    r.Coprime s → r.Coprime v → s.Coprime v →
    (r ^ 2) ^ p + (s ^ 2) ^ p ≠ 2 * v ^ p

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 p r s v
  by_cases h : p ≤ 300
  · exact h1 p r s v h
  · exact h2 p r s v (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H2_R1_H1_R1
