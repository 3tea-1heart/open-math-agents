import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R1_H2_R1

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R1_H2_R1_H1_R1

open SimpleGraph BergeFulkersonConjecture

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V ≤ 3 → IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
    ∃ (M : Fin 4 → G.Subgraph) (F : G.Subgraph),
      (∀ i, (M i).IsPerfectMatching) ∧ F.IsMatching ∧
      (∀ e, e ∈ F.edgeSet ↔ e ∈ G.edgeSet ∧ ∀ i, e ∉ (M i).edgeSet) ∧
      ∀ u, ¬ (G.induce F.vertsᶜ).IsTutteViolator u

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    4 ≤ Fintype.card V → IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
    ∃ (M : Fin 4 → G.Subgraph) (F : G.Subgraph),
      (∀ i, (M i).IsPerfectMatching) ∧ F.IsMatching ∧
      (∀ e, e ∈ F.edgeSet ↔ e ∈ G.edgeSet ∧ ∀ i, e ∉ (M i).edgeSet) ∧
      ∀ u, ¬ (G.induce F.vertsᶜ).IsTutteViolator u

theorem main :
    H1 → H2 →
      OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R1_H2_R1.H1 := by
  intro h1 h2 V _ _ G _ hcub hbr hncol
  by_cases hcard : Fintype.card V ≤ 3
  · exact h1 G hcard hcub hbr hncol
  · exact h2 G (by omega) hcub hbr hncol

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R1_H2_R1_H1_R1
