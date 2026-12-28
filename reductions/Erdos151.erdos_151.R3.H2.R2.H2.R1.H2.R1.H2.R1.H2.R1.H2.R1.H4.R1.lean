import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos151.erdos_151.R3.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1 of step Erdos151.erdos_151.R3.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4
-- Credit: @ThatServerGuy

/-!
# Local extension in a rich eight-vertex link

The first part rules out equality in the global count. In the remaining
case there is a vertex of degree eight with more than twelve link edges
and a triangle in its link. A common neighbourhood cannot be complete.
Some exterior signing at each vertex must block every extension at up
to five centres, even though all demands away from that vertex are met.

The second part is a local extension problem. It uses only the graph
of the obstruction and a family of its maximal cliques. The ambient
graph, global rank inequality and edge minimality are absent.
-/

namespace OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

open Finset SimpleGraph
open scoped Classical

def H1 : Prop := ∀ (n : ℕ) (G J : SimpleGraph (Fin n)),
  let V := Fin n
  let good := fun L : SimpleGraph V =>
    ∃ F : SimpleGraph V, F ≤ L ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set V) →
        ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
  let P := fun v => univ.filter (J.Adj v)
  let q := fun v => (P v).card
  let M := fun v => ∑ x ∈ P v, ((P v).filter (J.Adj x)).card
  let high := fun v => ((P v).filter fun x => 9 ≤ q x).card
  J ≤ G ∧ ¬ good J ∧ (∀ L, L < J → good L) ∧
  J.edgeFinset.card ≤ (J.cliqueFinset 3).card ∧
  (∀ v u, J.Adj v u → 2 ≤ ((P v).filter (J.Adj u)).card) ∧
  (∀ v, (P v).Nonempty → 8 ≤ q v ∧ 2*q v + 2 ≤ M v) →
  (∀ v, q v ≤ 8 ∨ (q v = 9 ∧ M v + high v ≤ 27)) →
  (∀ x y, J.Adj x y → ∃ a b, J.Adj x a ∧ J.Adj y a ∧ J.Adj x b ∧ J.Adj y b ∧
      a ≠ b ∧ ¬ J.Adj a b) ∧
  (∀ x y, J.Adj x y → ((P x).filter (J.Adj y)).card + 3 ≤ q x) ∧
  (∃ v, q v = 8 ∧ 24 < M v ∧ ∃ a b c, J.Adj v a ∧ J.Adj v b ∧ J.Adj v c ∧
     J.Adj a b ∧ J.Adj a c ∧ J.Adj b c) ∧
  (∃ D : Finset (Finset V), (∀ t ∈ D, J.IsBigMaximalClique t) ∧
    ∀ x y, J.Adj x y → ∃ R : SimpleGraph V, R ≤ J ∧ R.CliqueFree 3 ∧
      (∀ t ∈ D, x ∉ t → ∃ a ∈ t, ∃ b ∈ t, R.Adj a b) ∧
      ∀ C : Finset V, x ∈ C → C.card ≤ 5 →
        ∀ F : SimpleGraph V, F ≤ J → F.CliqueFree 3 →
          (∀ a ∉ C, ∀ b ∉ C, R.Adj a b → F.Adj a b) →
          ∃ t ∈ D, (t ∩ C).Nonempty ∧ ∀ a ∈ t, ∀ b ∈ t, ¬ F.Adj a b)

def H2 : Prop := ∀ (n : ℕ) (J : SimpleGraph (Fin n)),
  let V := Fin n
  let P := fun v => univ.filter (J.Adj v)
  let q := fun v => (P v).card
  let M := fun v => ∑ x ∈ P v, ((P v).filter (J.Adj x)).card
  let high := fun v => ((P v).filter fun x => 9 ≤ q x).card
  (∀ v u, J.Adj v u → 2 ≤ ((P v).filter (J.Adj u)).card) ∧
  (∀ v, (P v).Nonempty → 8 ≤ q v ∧ 2*q v + 2 ≤ M v) →
  (∀ v, q v ≤ 8 ∨ (q v = 9 ∧ M v + high v ≤ 27)) →
  (∀ x y, J.Adj x y → ∃ a b, J.Adj x a ∧ J.Adj y a ∧ J.Adj x b ∧ J.Adj y b ∧
      a ≠ b ∧ ¬ J.Adj a b) ∧
  (∀ x y, J.Adj x y → ((P x).filter (J.Adj y)).card + 3 ≤ q x) ∧
  (∃ v, q v = 8 ∧ 24 < M v ∧ ∃ a b c, J.Adj v a ∧ J.Adj v b ∧ J.Adj v c ∧
     J.Adj a b ∧ J.Adj a c ∧ J.Adj b c) ∧
  (∃ D : Finset (Finset V), (∀ t ∈ D, J.IsBigMaximalClique t) ∧
    ∀ x y, J.Adj x y → ∃ R : SimpleGraph V, R ≤ J ∧ R.CliqueFree 3 ∧
      (∀ t ∈ D, x ∉ t → ∃ a ∈ t, ∃ b ∈ t, R.Adj a b) ∧
      ∀ C : Finset V, x ∈ C → C.card ≤ 5 →
        ∀ F : SimpleGraph V, F ≤ J → F.CliqueFree 3 →
          (∀ a ∉ C, ∀ b ∉ C, R.Adj a b → F.Adj a b) →
          ∃ t ∈ D, (t ∩ C).Nonempty ∧ ∀ a ∈ t, ∀ b ∈ t, ¬ F.Adj a b) →
  False

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro force extend n G J _V _good _P _q _M _high data
  by_contra! no
  have low (x) : _q x ≤ 8 ∨ (_q x = 9 ∧ _M x + _high x ≤ 27) := by
    have := no x
    omega
  exact extend n J ⟨data.2.2.2.2.1,data.2.2.2.2.2⟩ low (force n G J data low)

end OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
