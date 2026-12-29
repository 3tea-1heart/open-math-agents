import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R2_H1_R1

/-!
Split H2 at Fintype.card A = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1

open SimpleGraph
open scoped commutatorElement
open OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2 (adj_mod cycle_from_period)
open OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R2

def H1 : Prop :=
  ∀ (A : Type) [Group A] [Fintype A] (a b : A), Fintype.card A ≤ 10 → Subgroup.closure ({a,b} : Set A) = ⊤ → a ≠ 1 → b ≠ 1 → a ≠ b → Odd (Nat.card A) →
    (∀ N : Subgroup A, N.Normal → IsMulCommutative N → N.index ≠ 11) →
    (∃ x y : commutator A, x * y ≠ y * x) →
    (∀ N : Subgroup A, N.Normal → N ≠ ⊤ →
      (∀ u ∈ N, ∀ v ∈ N, ∀ w ∈ N, Commute ⁅u,v⁆ w) → a ∉ N ∧ b ∉ N ∧ a⁻¹*b ∉ N) →
    (∀ N : Subgroup A, N.Normal →
      (∀ u ∈ N, ∀ v ∈ N, ∀ w ∈ N, Commute ⁅u,v⁆ w) → N.index ≠ 3) →
    ¬ Group.IsNilpotent A →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ (SimpleGraph.fromRel (fun u v : Bool × A =>
      u.1=false ∧ v.1=true ∧ (v.2=u.2 ∨ v.2=a*u.2 ∨ v.2=b*u.2)))

open OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2 (adj_mod cycle_from_period)

def H2 : Prop :=
  ∀ (A : Type) [Group A] [Fintype A] (a b : A), 10 < Fintype.card A → Subgroup.closure ({a,b} : Set A) = ⊤ → a ≠ 1 → b ≠ 1 → a ≠ b → Odd (Nat.card A) →
    (∀ N : Subgroup A, N.Normal → IsMulCommutative N → N.index ≠ 11) →
    (∃ x y : commutator A, x * y ≠ y * x) →
    (∀ N : Subgroup A, N.Normal → N ≠ ⊤ →
      (∀ u ∈ N, ∀ v ∈ N, ∀ w ∈ N, Commute ⁅u,v⁆ w) → a ∉ N ∧ b ∉ N ∧ a⁻¹*b ∉ N) →
    (∀ N : Subgroup A, N.Normal →
      (∀ u ∈ N, ∀ v ∈ N, ∀ w ∈ N, Commute ⁅u,v⁆ w) → N.index ≠ 3) →
    ¬ Group.IsNilpotent A →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ (SimpleGraph.fromRel (fun u v : Bool × A =>
      u.1=false ∧ v.1=true ∧ (v.2=u.2 ∨ v.2=a*u.2 ∨ v.2=b*u.2)))

open OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2 (adj_mod cycle_from_period)

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 A _ _ a b
  by_cases h : Fintype.card A ≤ 10
  · exact h1 A a b h
  · exact h2 A a b (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1
