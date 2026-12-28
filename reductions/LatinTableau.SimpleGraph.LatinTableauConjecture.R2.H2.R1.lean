import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R2

/-!
Split H2 by μ.card ≤ 20 vs 20 < μ.card.
-/

namespace OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R2_H2_R1

def H1 : Prop :=
  ∀ (μ : YoungDiagram), μ.card ≤ 20 → 4 ≤ (((Finset.range (μ.colLen 0)).image μ.rowLen).filter (0 < ·)).card →
    (((Finset.range (μ.colLen 0)).image μ.rowLen).filter (0 < ·)).card ≤ 5 →
      μ.toSimpleGraph.CDSColorable

def H2 : Prop :=
  ∀ (μ : YoungDiagram), 20 < μ.card → 4 ≤ (((Finset.range (μ.colLen 0)).image μ.rowLen).filter (0 < ·)).card →
    (((Finset.range (μ.colLen 0)).image μ.rowLen).filter (0 < ·)).card ≤ 5 →
      μ.toSimpleGraph.CDSColorable

theorem main : H1 → H2 → OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R2.H2 := by
  intro h1 h2 μ
  by_cases h : μ.card ≤ 20
  · exact h1 μ h
  · exact h2 μ (Nat.lt_of_not_ge h)

end OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R2_H2_R1
