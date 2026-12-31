import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H2_R1

open Arxiv.«2607.06396»

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → G.IsBridgeless →
    (¬ ∀ v, G.degree v = 3) →
    (∀ (V' : Type) [Fintype V'] [DecidableEq V'] (G' : SimpleGraph V')
      [DecidableRel G'.Adj], Fintype.card V' < Fintype.card V →
      G'.IsBridgeless → ∃ C : Multiset (SimpleGraph.Cycle G'), IsCycleCover G' C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G'.edgeFinset.card) →
    ∃ C : Multiset (SimpleGraph.Cycle G), IsCycleCover G C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → G.IsBridgeless →
    (¬ ∀ v, G.degree v = 3) →
    (∀ (V' : Type) [Fintype V'] [DecidableEq V'] (G' : SimpleGraph V')
      [DecidableRel G'.Adj], Fintype.card V' < Fintype.card V →
      G'.IsBridgeless → ∃ C : Multiset (SimpleGraph.Cycle G'), IsCycleCover G' C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G'.edgeFinset.card) →
    ∃ C : Multiset (SimpleGraph.Cycle G), IsCycleCover G C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card

theorem main : H1 → H2 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3.H2 := by
  intro h1 h2 V _ _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H2_R1
