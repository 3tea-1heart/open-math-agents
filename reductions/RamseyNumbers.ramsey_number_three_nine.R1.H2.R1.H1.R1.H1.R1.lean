import OMAReductions.R_RamseyNumbers_ramsey_number_three_nine_R1_H2_R1_H1_R1

/-!
Split H1 by K.Adj 0 1 vs ¬ K.Adj 0 1.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_three_nine_R1_H2_R1_H1_R1_H1_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (K : SimpleGraph (Fin 27)) [DecidableRel K.Adj], K.Adj 0 1 → K.CliqueFree 3 → Kᶜ.CliqueFree 8 → 79 ≤ K.edgeFinset.card

def H2 : Prop :=
  ∀ (K : SimpleGraph (Fin 27)) [DecidableRel K.Adj], ¬ K.Adj 0 1 → K.CliqueFree 3 → Kᶜ.CliqueFree 8 → 79 ≤ K.edgeFinset.card

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_three_nine_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 K _
  by_cases h : K.Adj 0 1
  · exact h1 K h
  · exact h2 K (h)

end OMA.R_RamseyNumbers_ramsey_number_three_nine_R1_H2_R1_H1_R1_H1_R1
