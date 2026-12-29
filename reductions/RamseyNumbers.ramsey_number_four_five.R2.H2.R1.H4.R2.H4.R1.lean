import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R2

/-!
Split H4 by G.Adj 0 1 vs ¬ G.Adj 0 1.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R2_H4_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.Adj 0 1 → G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    ∀ a b, G.Adj a b → 4 ≤ (G.neighborFinset a ∩ G.neighborFinset b).card →
    (∀ c d, G.Adj c d → 4 ≤ (G.neighborFinset c ∩ G.neighborFinset d).card →
      12 ≤ G.degree c ∧ 12 ≤ G.degree d ∧
      (min (G.degree a) (G.degree b) < min (G.degree c) (G.degree d) ∨
        (min (G.degree a) (G.degree b) = min (G.degree c) (G.degree d) ∧
          max (G.degree c) (G.degree d) ≤ max (G.degree a) (G.degree b)))) →
    False

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], ¬ G.Adj 0 1 → G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    ∀ a b, G.Adj a b → 4 ≤ (G.neighborFinset a ∩ G.neighborFinset b).card →
    (∀ c d, G.Adj c d → 4 ≤ (G.neighborFinset c ∩ G.neighborFinset d).card →
      12 ≤ G.degree c ∧ 12 ≤ G.degree d ∧
      (min (G.degree a) (G.degree b) < min (G.degree c) (G.degree d) ∨
        (min (G.degree a) (G.degree b) = min (G.degree c) (G.degree d) ∧
          max (G.degree c) (G.degree d) ≤ max (G.degree a) (G.degree b)))) →
    False

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R2.H4 := by
  intro h1 h2 G _
  by_cases h : G.Adj 0 1
  · exact h1 G h
  · exact h2 G (h)

end OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R2_H4_R1
