import OMAReductions.R_mo_206188_R3_H3_R1

/-!
Split H4 at Nat.card G = 100.
-/

namespace OMA.R_mo_206188_R3_H3_R1_H4_R1

open Subgroup MulAction
open scoped Pointwise

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsSimpleGroup N], Nat.card G ≤ 100 → (∀ L : Subgroup G, L.Normal → L ≠ ⊥ → N ≤ L) →
    3 < (Nat.card N).primeFactors.card →
    ∀ T : Finset (Subgroup G), (∀ M ∈ T, IsCoatom M ∧ ¬ N ≤ M) →
      (∑ M ∈ T, (1 : ℚ)/(M.index : ℚ)^2) < 100/101

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsSimpleGroup N], 100 < Nat.card G → (∀ L : Subgroup G, L.Normal → L ≠ ⊥ → N ≤ L) →
    3 < (Nat.card N).primeFactors.card →
    ∀ T : Finset (Subgroup G), (∀ M ∈ T, IsCoatom M ∧ ¬ N ≤ M) →
      (∑ M ∈ T, (1 : ℚ)/(M.index : ℚ)^2) < 100/101

theorem main : H1 → H2 → OMA.R_mo_206188_R3_H3_R1.H4 := by
  intro h1 h2 G _ _ N _ _
  by_cases h : Nat.card G ≤ 100
  · exact h1 G N h
  · exact h2 G N (Nat.lt_of_not_ge h)

end OMA.R_mo_206188_R3_H3_R1_H4_R1
