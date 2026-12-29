import OMAReductions.R_TuzaConjecture_tuza_conjecture_R1_H2_R2

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R2_H2_R1

open TuzaConjecture

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 10 → 2 ≤ trianglePackingNumber G →
    3 * trianglePackingNumber G < {T : Finset V | G.IsNClique 3 T}.ncard →
    (¬ ∃ color : Finset V → Fin 4,
      ∀ T U : Finset V, G.IsNClique 3 T → G.IsNClique 3 U → T ≠ U →
        color T = color U → ∀ e ∈ G.edgeSet, (∀ x ∈ e, x ∈ T) → ¬ (∀ x ∈ e, x ∈ U)) →
    (∃ e ∈ G.edgeSet, 5 ≤ {T : Finset V | G.IsNClique 3 T ∧ (∀ x ∈ e, x ∈ T)}.ncard) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 10 < Fintype.card V → 2 ≤ trianglePackingNumber G →
    3 * trianglePackingNumber G < {T : Finset V | G.IsNClique 3 T}.ncard →
    (¬ ∃ color : Finset V → Fin 4,
      ∀ T U : Finset V, G.IsNClique 3 T → G.IsNClique 3 U → T ≠ U →
        color T = color U → ∀ e ∈ G.edgeSet, (∀ x ∈ e, x ∈ T) → ¬ (∀ x ∈ e, x ∈ U)) →
    (∃ e ∈ G.edgeSet, 5 ≤ {T : Finset V | G.IsNClique 3 T ∧ (∀ x ∈ e, x ∈ T)}.ncard) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

theorem main : H1 → H2 → OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R2_H2_R1
