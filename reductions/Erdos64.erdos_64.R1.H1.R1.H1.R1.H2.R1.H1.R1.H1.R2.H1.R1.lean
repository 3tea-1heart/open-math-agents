import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2

/-!
Split H1 at Nat.card S = 100.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1

open SimpleGraph
open scoped commutatorElement

def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Nat.card S ≤ 100 → Odd (Nat.card S) →
    (∀ L : Subgroup S, L ≠ ⊤ → Group.IsSolvable L) →
    (∀ P : Sylow (Nat.card S).minFac S, ¬ IsCyclic P) →
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card S ∧ ∃ P : Sylow p S,
      Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S)

def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], 100 < Nat.card S → Odd (Nat.card S) →
    (∀ L : Subgroup S, L ≠ ⊤ → Group.IsSolvable L) →
    (∀ P : Sylow (Nat.card S).minFac S, ¬ IsCyclic P) →
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card S ∧ ∃ P : Sylow p S,
      Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S)

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.H1 := by
  intro h1 h2 S _ _ _
  by_cases h : Nat.card S ≤ 100
  · exact h1 S h
  · exact h2 S (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1
