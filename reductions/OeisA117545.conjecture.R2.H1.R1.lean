import OMAReductions.R_OeisA117545_conjecture_R2

/-!
Split H1 at m = 300.
-/

namespace OMA.R_OeisA117545_conjecture_R2_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 300 → ∃ j : ℕ, 0 < j ∧ m ∣ j ∧ ((cyclotomic j ℤ).eval 2).natAbs.Prime

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ∃ j : ℕ, 0 < j ∧ m ∣ j ∧ ((cyclotomic j ℤ).eval 2).natAbs.Prime

theorem main : H1 → H2 → OMA.R_OeisA117545_conjecture_R2.H1 := by
  intro h1 h2 m hn
  by_cases h : m ≤ 300
  · exact h1 m hn h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA117545_conjecture_R2_H1_R1
