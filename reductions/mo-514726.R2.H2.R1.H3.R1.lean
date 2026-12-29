import OMAReductions.R_mo_514726_R2_H2_R1

/-!
Split H3 at Nat.card G = 100.
-/

namespace OMA.R_mo_514726_R2_H2_R1_H3_R1

open scoped commutatorElement
open Subgroup OMA.S_mo_514726
open OMA.R_mo_514726_R2 (hasWitness_iff_equation)

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 100 → (¬ Group.IsSolvable G ∧ ∀ K : Subgroup G, K ≠ ⊤ → Group.IsSolvable K) →
    Group.IsPerfect G → ∀ (N : Subgroup G) [N.Normal],
    (N ≠ ⊥ ∧ N ≤ frattini G ∧
      ∀ K : Subgroup G, K ≤ N → K.Normal → K ≠ ⊥ → K = N) →
    ¬ N ≤ center G → HasWitness (G ⧸ N) →
    (∀ x a b : G, x ∉ N → x⁻¹ * ⁅MulAut.conj a x, MulAut.conj b x⁆ ∈ N →
      (∃ u : N, (u : G) * x = x * u ∧ u ≠ 1) ∧
      ∃ u v : N, u ≠ v ∧
        (x * u)⁻¹ * ⁅MulAut.conj a (x * u), MulAut.conj b (x * u)⁆ =
        (x * v)⁻¹ * ⁅MulAut.conj a (x * v), MulAut.conj b (x * v)⁆) →
    HasWitness G

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], 100 < Nat.card G → (¬ Group.IsSolvable G ∧ ∀ K : Subgroup G, K ≠ ⊤ → Group.IsSolvable K) →
    Group.IsPerfect G → ∀ (N : Subgroup G) [N.Normal],
    (N ≠ ⊥ ∧ N ≤ frattini G ∧
      ∀ K : Subgroup G, K ≤ N → K.Normal → K ≠ ⊥ → K = N) →
    ¬ N ≤ center G → HasWitness (G ⧸ N) →
    (∀ x a b : G, x ∉ N → x⁻¹ * ⁅MulAut.conj a x, MulAut.conj b x⁆ ∈ N →
      (∃ u : N, (u : G) * x = x * u ∧ u ≠ 1) ∧
      ∃ u v : N, u ≠ v ∧
        (x * u)⁻¹ * ⁅MulAut.conj a (x * u), MulAut.conj b (x * u)⁆ =
        (x * v)⁻¹ * ⁅MulAut.conj a (x * v), MulAut.conj b (x * v)⁆) →
    HasWitness G

theorem main : H1 → H2 → OMA.R_mo_514726_R2_H2_R1.H3 := by
  intro h1 h2 G _ _
  by_cases h : Nat.card G ≤ 100
  · exact h1 G h
  · exact h2 G (Nat.lt_of_not_ge h)

end OMA.R_mo_514726_R2_H2_R1_H3_R1
