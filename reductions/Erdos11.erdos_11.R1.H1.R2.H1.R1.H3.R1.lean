import OMAReductions.R_Erdos11_erdos_11_R1_H1_R2_H1_R1

/-!
Split H3 by 2 ∈ S vs 2 ∉ S.
-/

namespace OMA.R_Erdos11_erdos_11_R1_H1_R2_H1_R1_H3_R1

open Nat Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ (S : Finset ℕ), 2 ∈ S → (∀ p ∈ S, p.Prime ∧ 1048576 < p ∧ p * p ∣ 2 ^ (p - 1) - 1) →
    ∑ p ∈ S, (1 : ℝ) / (orderOf (2 : ZMod (p * p)) : ℝ) ≤ 1 / 16

def H2 : Prop :=
  ∀ (S : Finset ℕ), 2 ∉ S → (∀ p ∈ S, p.Prime ∧ 1048576 < p ∧ p * p ∣ 2 ^ (p - 1) - 1) →
    ∑ p ∈ S, (1 : ℝ) / (orderOf (2 : ZMod (p * p)) : ℝ) ≤ 1 / 16

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_R1_H1_R2_H1_R1.H3 := by
  intro h1 h2 S
  by_cases h : 2 ∈ S
  · exact h1 S h
  · exact h2 S (h)

end OMA.R_Erdos11_erdos_11_R1_H1_R2_H1_R1_H3_R1
