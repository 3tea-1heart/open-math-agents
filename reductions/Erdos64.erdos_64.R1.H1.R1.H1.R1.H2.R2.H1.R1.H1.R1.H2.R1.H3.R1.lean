import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1

/-!
Split H3 at Fintype.card O = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (O : Type) [Fintype O] [Nonempty O] (p q : Equiv.Perm O), Fintype.card O ≤ 10 → ¬ Commute p q →
    (∀ x, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x) →
    Fintype.card O ≤ 3 * {x : O | p (q x) ≠ q (p x)}.ncard →
    MulAction.IsPretransitive (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) O →
    Odd (Nat.card (Subgroup.closure ({p, q} : Set (Equiv.Perm O)))) →
    21 ≤ Nat.card (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) →
    ¬ Group.IsNilpotent (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) →
    Group.IsSolvable (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × O =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))

def H2 : Prop :=
  ∀ (O : Type) [Fintype O] [Nonempty O] (p q : Equiv.Perm O), 10 < Fintype.card O → ¬ Commute p q →
    (∀ x, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x) →
    Fintype.card O ≤ 3 * {x : O | p (q x) ≠ q (p x)}.ncard →
    MulAction.IsPretransitive (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) O →
    Odd (Nat.card (Subgroup.closure ({p, q} : Set (Equiv.Perm O)))) →
    21 ≤ Nat.card (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) →
    ¬ Group.IsNilpotent (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) →
    Group.IsSolvable (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × O =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 O _ _ p q
  by_cases h : Fintype.card O ≤ 10
  · exact h1 O p q h
  · exact h2 O p q (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1
