import OMAReductions.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1_H2_R1

/-!
Split H2 by Fintype.card V ≤ 10 vs 10 < Fintype.card V.
-/

namespace OMA.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1_H2_R1_H2_R1

open OMA.S_opg_does_the_symmetric_chromatic_function_distinguish_trees

def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (T : SimpleGraph V) (T' : SimpleGraph W), Fintype.card V ≤ 10 → Fintype.card V = Fintype.card W → 30 ≤ Fintype.card V →
    T.IsTree → T'.IsTree → (∀ d : ℕ →₀ ℕ, chromSymCoeff T d = chromSymCoeff T' d) →
    (∃ (a : ℕ) (c : V → Bool) (c' : W → Bool),
      2 ≤ a ∧ 2 * a < Fintype.card V ∧
      (∀ u v, T.Adj u v → c u ≠ c v) ∧ (Finset.univ.filter fun v => c v = false).card = a ∧
      (∀ u v, T'.Adj u v → c' u ≠ c' v) ∧ (Finset.univ.filter fun w => c' w = false).card = a) →
    Nonempty (T ≃g T')

def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (T : SimpleGraph V) (T' : SimpleGraph W), 10 < Fintype.card V → Fintype.card V = Fintype.card W → 30 ≤ Fintype.card V →
    T.IsTree → T'.IsTree → (∀ d : ℕ →₀ ℕ, chromSymCoeff T d = chromSymCoeff T' d) →
    (∃ (a : ℕ) (c : V → Bool) (c' : W → Bool),
      2 ≤ a ∧ 2 * a < Fintype.card V ∧
      (∀ u v, T.Adj u v → c u ≠ c v) ∧ (Finset.univ.filter fun v => c v = false).card = a ∧
      (∀ u v, T'.Adj u v → c' u ≠ c' v) ∧ (Finset.univ.filter fun w => c' w = false).card = a) →
    Nonempty (T ≃g T')

theorem main : H1 → H2 → OMA.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1_H2_R1.H2 := by
  intro h1 h2 V W _ _ T T'
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V W T T' h
  · exact h2 V W T T' (Nat.lt_of_not_ge h)

end OMA.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1_H2_R1_H2_R1
