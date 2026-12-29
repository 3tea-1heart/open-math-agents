import OMAReductions.R_mse_1148543_R2

/-!
Split H1 at p = 300.
-/

namespace OMA.R_mse_1148543_R2_H1_R1

open OMA.S_mse_1148543

def H1 : Prop :=
  ∀ p : Nat, p ≤ 300 → p.Prime → (p + 2).Prime → 12 < p + (p + 2) → 10000 ≤ p →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p

def H2 : Prop :=
  ∀ p : Nat, 300 < p → p.Prime → (p + 2).Prime → 12 < p + (p + 2) → 10000 ≤ p →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p

theorem main : H1 → H2 → OMA.R_mse_1148543_R2.H1 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_mse_1148543_R2_H1_R1
