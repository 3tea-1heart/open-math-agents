import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Split H3 at Fintype.card X = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

open SimpleGraph
open scoped commutatorElement

def H1 : Prop :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (p q : Equiv.Perm X), Fintype.card X ≤ 10 → (∀ x, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x) →
    Fintype.card X ≤ 3 * {x : X | p (q x) ≠ q (p x)}.ncard →
    ¬ (Commute p ⁅p, q⁆ ∧ Commute q ⁅p, q⁆) →
    (∃ g ∈ Subgroup.closure ({p, q} : Set (Equiv.Perm X)), g ≠ 1 ∧ ∃ x : X, g x = x) →
    (∀ (a b : Equiv.Perm X), (a = p ∧ b = q) ∨ (a = q ∧ b = p) ∨ (a = p⁻¹ * q ∧ b = p⁻¹) →
      Fintype.card X ≤ 3 * {y : X | (a * (b * a * b⁻¹)) y ≠ ((b * a * b⁻¹) * a) y}.ncard) →
    ¬ Group.IsSolvable (Subgroup.closure ({p, q} : Set (Equiv.Perm X))) →
    Subgroup.center (Subgroup.closure ({p, q} : Set (Equiv.Perm X))) = ⊥ →
    Even (Nat.card (Subgroup.closure ({p, q} : Set (Equiv.Perm X)))) →
    (∃ t : Subgroup.closure ({p, q} : Set (Equiv.Perm X)), t ≠ 1 ∧ t ^ 2 = 1) →
    (∃ N : Subgroup (Subgroup.closure ({p, q} : Set (Equiv.Perm X))),
      N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ ¬ IsMulCommutative N) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × X =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))

def H2 : Prop :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (p q : Equiv.Perm X), 10 < Fintype.card X → (∀ x, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x) →
    Fintype.card X ≤ 3 * {x : X | p (q x) ≠ q (p x)}.ncard →
    ¬ (Commute p ⁅p, q⁆ ∧ Commute q ⁅p, q⁆) →
    (∃ g ∈ Subgroup.closure ({p, q} : Set (Equiv.Perm X)), g ≠ 1 ∧ ∃ x : X, g x = x) →
    (∀ (a b : Equiv.Perm X), (a = p ∧ b = q) ∨ (a = q ∧ b = p) ∨ (a = p⁻¹ * q ∧ b = p⁻¹) →
      Fintype.card X ≤ 3 * {y : X | (a * (b * a * b⁻¹)) y ≠ ((b * a * b⁻¹) * a) y}.ncard) →
    ¬ Group.IsSolvable (Subgroup.closure ({p, q} : Set (Equiv.Perm X))) →
    Subgroup.center (Subgroup.closure ({p, q} : Set (Equiv.Perm X))) = ⊥ →
    Even (Nat.card (Subgroup.closure ({p, q} : Set (Equiv.Perm X)))) →
    (∃ t : Subgroup.closure ({p, q} : Set (Equiv.Perm X)), t ≠ 1 ∧ t ^ 2 = 1) →
    (∃ N : Subgroup (Subgroup.closure ({p, q} : Set (Equiv.Perm X))),
      N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ ¬ IsMulCommutative N) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × X =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 X _ _ p q
  by_cases h : Fintype.card X ≤ 10
  · exact h1 X p q h
  · exact h2 X p q (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
