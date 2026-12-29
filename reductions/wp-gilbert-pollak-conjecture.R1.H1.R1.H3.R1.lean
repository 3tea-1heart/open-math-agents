import OMAReductions.R_wp_gilbert_pollak_conjecture_R1_H1_R1

/-!
Split H3 by P.card ≤ 10 vs 10 < P.card.
-/

namespace OMA.R_wp_gilbert_pollak_conjecture_R1_H1_R1_H3_R1

open OMA.S_wp_gilbert_pollak_conjecture

def H1 : Prop :=
  ∀ (P : Finset (EuclideanSpace ℝ (Fin 2))), P.card ≤ 10 → P.card = 5 →
    ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), P ⊆ Q →
      ∀ T : SimpleGraph Q, T.IsTree →
        ∃ M : SimpleGraph P, M.IsTree ∧
          Real.sqrt 3 / 2 * treeLength P M ≤ treeLength Q T

def H2 : Prop :=
  ∀ (P : Finset (EuclideanSpace ℝ (Fin 2))), 10 < P.card → P.card = 5 →
    ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), P ⊆ Q →
      ∀ T : SimpleGraph Q, T.IsTree →
        ∃ M : SimpleGraph P, M.IsTree ∧
          Real.sqrt 3 / 2 * treeLength P M ≤ treeLength Q T

theorem main : H1 → H2 → OMA.R_wp_gilbert_pollak_conjecture_R1_H1_R1.H3 := by
  intro h1 h2 P
  by_cases h : P.card ≤ 10
  · exact h1 P h
  · exact h2 P (Nat.lt_of_not_ge h)

end OMA.R_wp_gilbert_pollak_conjecture_R1_H1_R1_H3_R1
