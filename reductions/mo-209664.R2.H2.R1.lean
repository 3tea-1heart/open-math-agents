import OMAReductions.R_mo_209664_R2

/-!
Split H2 at N = 300.
-/

namespace OMA.R_mo_209664_R2_H2_R1

open OMA.S_mo_209664

def H1 : Prop :=
  ∀ (N p : ℕ), N ≤ 300 → 0 < p →
    (∃ i : ℕ, N ≤ i ∧ digit (Real.sqrt 2) (i + 1) = digit (Real.sqrt 3) (i + 1)) →
    (∃ j : ℕ, N ≤ j ∧ digit (Real.sqrt 2) (j + 1) ≠ digit (Real.sqrt 3) (j + 1)) →
    ¬ (∀ i : ℕ, N ≤ i →
      ((digit (Real.sqrt 2) (i + 1) = digit (Real.sqrt 3) (i + 1)) ↔
       (digit (Real.sqrt 2) (i + p + 1) = digit (Real.sqrt 3) (i + p + 1))))

def H2 : Prop :=
  ∀ (N p : ℕ), 300 < N → 0 < p →
    (∃ i : ℕ, N ≤ i ∧ digit (Real.sqrt 2) (i + 1) = digit (Real.sqrt 3) (i + 1)) →
    (∃ j : ℕ, N ≤ j ∧ digit (Real.sqrt 2) (j + 1) ≠ digit (Real.sqrt 3) (j + 1)) →
    ¬ (∀ i : ℕ, N ≤ i →
      ((digit (Real.sqrt 2) (i + 1) = digit (Real.sqrt 3) (i + 1)) ↔
       (digit (Real.sqrt 2) (i + p + 1) = digit (Real.sqrt 3) (i + p + 1))))

theorem main : H1 → H2 → OMA.R_mo_209664_R2.H2 := by
  intro h1 h2 N p
  by_cases h : N ≤ 300
  · exact h1 N p h
  · exact h2 N p (Nat.lt_of_not_ge h)

end OMA.R_mo_209664_R2_H2_R1
