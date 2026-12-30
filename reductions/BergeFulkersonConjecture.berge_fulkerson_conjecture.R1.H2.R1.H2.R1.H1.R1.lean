import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1
open SimpleGraph BergeFulkersonConjecture

/-- Grow a triangle across repeated boundary vertices until the three outside
ends are distinct, or obtain a global cover. Each local matching uses one exit. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → IsCubic G → G.IsBridgeless → (∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x) →
    (∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet) ∨
    ∃ (S : Set V) (p q : Fin 3 → V) (R : Fin 3 → V → V → Prop),
      (∃ x ∈ S, ∃ y ∈ S, x ≠ y) ∧ Function.Injective q ∧
      (∀ i, p i ∈ S) ∧ (∀ i, q i ∉ S) ∧
      (∀ i x y, R i x y → G.Adj x y) ∧ (∀ i x y, R i x y → R i y x) ∧
      (∀ i x, x ∈ S → ∃! y, R i x y) ∧
      (∀ i x y, x ∉ S → (R i x y ↔ x = q i ∧ y = p i)) ∧
      (∀ x y, x ∈ S → G.Adj x y → ∃ i, R i x y)

/-- Contract the region, then use the exit chosen by each matching at the new vertex
to select the local matching on the region. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → IsCubic G → G.IsBridgeless →
    (∃ (S : Set V) (p q : Fin 3 → V) (R : Fin 3 → V → V → Prop),
      (∃ x ∈ S, ∃ y ∈ S, x ≠ y) ∧ Function.Injective q ∧
      (∀ i, p i ∈ S) ∧ (∀ i, q i ∉ S) ∧
      (∀ i x y, R i x y → G.Adj x y) ∧ (∀ i x y, R i x y → R i y x) ∧
      (∀ i x, x ∈ S → ∃! y, R i x y) ∧
      (∀ i x y, x ∉ S → (R i x y ↔ x = q i ∧ y = p i)) ∧
      (∀ x y, x ∈ S → G.Adj x y → ∃ i, R i x y)) →
    (∀ {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → K.Connected → IsCubic K → K.IsBridgeless →
      ∃ M : Fin 5 → K.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ K.edgeSet, ∃ i, e ∈ (M i).edgeSet) →
    ∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet

/-- A contraction may yield an edge-colourable graph. -/
def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsCubic G → G.lineGraph.Colorable 3 →
    ∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet

/-- The remaining case has independent neighbourhoods. It excludes every triangle
expansion, including those in which two vertices have the same outside neighbour.
It also excludes any larger region with three distinct outside endpoints that
has a local three-colouring with one exit per colour. -/
def H4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
    ¬ (∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x) →
    ¬ (∃ (S : Set V) (p q : Fin 3 → V) (R : Fin 3 → V → V → Prop),
      (∃ x ∈ S, ∃ y ∈ S, x ≠ y) ∧ Function.Injective q ∧
      (∀ i, p i ∈ S) ∧ (∀ i, q i ∉ S) ∧
      (∀ i x y, R i x y → G.Adj x y) ∧ (∀ i x y, R i x y → R i y x) ∧
      (∀ i x, x ∈ S → ∃! y, R i x y) ∧
      (∀ i x y, x ∉ S → (R i x y ↔ x = q i ∧ y = p i)) ∧
      (∀ x y, x ∈ S → G.Adj x y → ∃ i, R i x y)) →
    ∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet

theorem main : H1 → H2 → H3 → H4 → OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro grow contract colored core m G _ _ conn cub br _
  suffices aux : ∀ n : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.Connected → IsCubic G → G.IsBridgeless →
      ∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet from aux _ G rfl conn cub br
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hn hc hd hb
    by_cases col : G.lineGraph.Colorable 3
    · exact colored G hd col
    by_cases region : (∃ (S : Set V) (p q : Fin 3 → V) (R : Fin 3 → V → V → Prop),
      (∃ x ∈ S, ∃ y ∈ S, x ≠ y) ∧ Function.Injective q ∧
      (∀ i, p i ∈ S) ∧ (∀ i, q i ∉ S) ∧
      (∀ i x y, R i x y → G.Adj x y) ∧ (∀ i x y, R i x y → R i y x) ∧
      (∀ i x, x ∈ S → ∃! y, R i x y) ∧
      (∀ i x y, x ∉ S → (R i x y ↔ x = q i ∧ y = p i)) ∧
      (∀ x y, x ∈ S → G.Adj x y → ∃ i, R i x y))
    · apply contract G hc hd hb region
      intro W _ _ K _ lt
      exact ih _ (lt.trans_eq hn) K rfl
    by_cases tri : ∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x
    · exact (grow G hc hd hb tri).resolve_right region
    · exact core G hc hd hb col tri region

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1
