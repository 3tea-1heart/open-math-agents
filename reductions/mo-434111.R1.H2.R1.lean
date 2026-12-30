import OMAReductions.R_mo_434111_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_mo_434111_R1_H2_R1

open Filter
open scoped Topology

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    (1 - 1 / ((k + 1 : ℕ) : ℝ)) * ((m : ℝ) / Real.log (m : ℝ)) ≤
      ((((Finset.Icc 1 m).filter (fun j => Nat.Prime (OMA.S_mo_434111.s (2 * j)))).card : ℕ) : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    (1 - 1 / ((k + 1 : ℕ) : ℝ)) * ((m : ℝ) / Real.log (m : ℝ)) ≤
      ((((Finset.Icc 1 m).filter (fun j => Nat.Prime (OMA.S_mo_434111.s (2 * j)))).card : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_mo_434111_R1.H2 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_mo_434111_R1_H2_R1
