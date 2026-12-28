import OMAReductions.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1_H1_R1

/-!
Split H2 by Fintype.card V ≤ 10 vs 10 < Fintype.card V.
-/

namespace OMA.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1_H1_R1_H2_R1

open OMA.S_opg_does_the_symmetric_chromatic_function_distinguish_trees
open scoped Classical

def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (T : SimpleGraph V) (T' : SimpleGraph W), Fintype.card V ≤ 10 → Fintype.card V = Fintype.card W → 16 ≤ Fintype.card V → Fintype.card V ≤ 29 →
    T.IsTree → T'.IsTree →
    (∃ v : V, 3 ≤ T.degree v) → (∃ w : W, 3 ≤ T'.degree w) →
    (3 ≤ (Finset.univ.filter fun v : V => 2 ≤ T.degree v).card) →
    (3 ≤ (Finset.univ.filter fun w : W => 2 ≤ T'.degree w).card) →
    (∑ v : V, Nat.choose (T.degree v) 2 = ∑ w : W, Nat.choose (T'.degree w) 2) →
    (∀ k : ℕ,
      (Finset.univ.filter fun I : Finset V => I.card = k ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ T.Adj u v).card =
      (Finset.univ.filter fun I : Finset W => I.card = k ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ T'.Adj u v).card) →
    (∀ d : ℕ →₀ ℕ, chromSymCoeff T d = chromSymCoeff T' d) →
      Nonempty (T ≃g T')

def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (T : SimpleGraph V) (T' : SimpleGraph W), 10 < Fintype.card V → Fintype.card V = Fintype.card W → 16 ≤ Fintype.card V → Fintype.card V ≤ 29 →
    T.IsTree → T'.IsTree →
    (∃ v : V, 3 ≤ T.degree v) → (∃ w : W, 3 ≤ T'.degree w) →
    (3 ≤ (Finset.univ.filter fun v : V => 2 ≤ T.degree v).card) →
    (3 ≤ (Finset.univ.filter fun w : W => 2 ≤ T'.degree w).card) →
    (∑ v : V, Nat.choose (T.degree v) 2 = ∑ w : W, Nat.choose (T'.degree w) 2) →
    (∀ k : ℕ,
      (Finset.univ.filter fun I : Finset V => I.card = k ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ T.Adj u v).card =
      (Finset.univ.filter fun I : Finset W => I.card = k ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ T'.Adj u v).card) →
    (∀ d : ℕ →₀ ℕ, chromSymCoeff T d = chromSymCoeff T' d) →
      Nonempty (T ≃g T')

theorem main : H1 → H2 → OMA.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1_H1_R1.H2 := by
  intro h1 h2 V W _ _ T T'
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V W T T' h
  · exact h2 V W T T' (Nat.lt_of_not_ge h)

end OMA.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1_H1_R1_H2_R1
