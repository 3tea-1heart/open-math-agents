import OMAReductions.R_Erdos979_erdos_979_R1_H2_R1_H2_R1

/-!
Refine H2 at M = 600.
-/

namespace OMA.R_Erdos979_erdos_979_R1_H2_R1_H2_R1_H2_R1

open Erdos979

def H1 : Prop :=
  ∀ M N : ℕ, 300 < M → M ≤ 600 → ∃ n : ℕ, N ≤ n ∧
    ∃ T : Finset (Multiset ℕ), M ≤ T.card ∧
      ∀ P ∈ T, P.card = 3 ∧ (∀ p ∈ P, p.Prime) ∧ n = (P.map (· ^ 3)).sum

def H2 : Prop :=
  ∀ M N : ℕ, 600 < M → ∃ n : ℕ, N ≤ n ∧
    ∃ T : Finset (Multiset ℕ), M ≤ T.card ∧
      ∀ P ∈ T, P.card = 3 ∧ (∀ p ∈ P, p.Prime) ∧ n = (P.map (· ^ 3)).sum

theorem main : H1 → H2 → OMA.R_Erdos979_erdos_979_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 M N hlo
  by_cases h : M ≤ 600
  · exact h1 M N hlo h
  · exact h2 M N (Nat.lt_of_not_ge h)

end OMA.R_Erdos979_erdos_979_R1_H2_R1_H2_R1_H2_R1
