import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R1_H2_R1

/-!
Split H4 at Fintype.card G = 10.
-/

namespace OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R1_H2_R1_H4_R1

open Subgroup ConjClasses ConjugacyClassSizes Finset
open scoped Classical

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G] (a b c : ℕ), Fintype.card G ≤ 10 → 3 ≤ a → 0 < b → 0 < c → Nat.card G = 2^a*3^b*5^c → HasDistinctConjClassSizes G →
    (∃ x : G, orderOf x = 10 ∧ Nat.card (centralizer ({x} : Set G)) = 10) →
    (∃ y : G, orderOf y = 15 ∧ Nat.card (centralizer ({y} : Set G)) = 15) → False

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G] (a b c : ℕ), 10 < Fintype.card G → 3 ≤ a → 0 < b → 0 < c → Nat.card G = 2^a*3^b*5^c → HasDistinctConjClassSizes G →
    (∃ x : G, orderOf x = 10 ∧ Nat.card (centralizer ({x} : Set G)) = 10) →
    (∃ y : G, orderOf y = 15 ∧ Nat.card (centralizer ({y} : Set G)) = 15) → False

theorem main : H1 → H2 → OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R1_H2_R1.H4 := by
  intro h1 h2 G _ _ _ a b c
  by_cases h : Fintype.card G ≤ 10
  · exact h1 G a b c h
  · exact h2 G a b c (Nat.lt_of_not_ge h)

end OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R1_H2_R1_H4_R1
