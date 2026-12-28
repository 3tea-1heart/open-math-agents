import OMAReductions.R_oeis_a035312_R2

/-!
Split H2 at T 0 0 = 300.
-/

namespace OMA.R_oeis_a035312_R2_H2_R1

open OMA.S_oeis_a035312

def H1 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, T 0 0 ≤ 300 → IsZorach T → ∀ m : ℕ, 100 < m →
    ∃ n k : ℕ, k ≤ n ∧ T n k = m

def H2 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, 300 < T 0 0 → IsZorach T → ∀ m : ℕ, 100 < m →
    ∃ n k : ℕ, k ≤ n ∧ T n k = m

theorem main : H1 → H2 → OMA.R_oeis_a035312_R2.H2 := by
  intro h1 h2 T
  by_cases h : T 0 0 ≤ 300
  · exact h1 T h
  · exact h2 T (Nat.lt_of_not_ge h)

end OMA.R_oeis_a035312_R2_H2_R1
