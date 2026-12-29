import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R2_H2_R1

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs
open Finset
open scoped Classical

/-
A cut need not discard every arc in one direction. Keep any subset,
and allow new arcs anywhere provided the result is still oriented
and triangle free. Charge only the lost arcs. Saturation of the new
graph cannot increase the number of gaps. Transfer works for every
feedback set of that saturation, with an additive bound.
-/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (A : Finset V) (H : Digraph V) [DecidableRel H.Adj],
    (∀ x y, H.Adj x y → ¬ H.Adj y x) →
    (∀ x y z, H.Adj x y → H.Adj y z → ¬ H.Adj z x) →
    (∀ x y, G.Adj x y → ¬ H.Adj x y → x ∈ A ∧ y ∉ A) →
    let loss := ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2 ∧ ¬ H.Adj p.1 p.2)).card
    ∃ K : Digraph V, ∃ _ : DecidableRel K.Adj,
      (∀ x y, H.Adj x y → K.Adj x y) ∧
      (∀ x y, K.Adj x y → ¬ K.Adj y x) ∧
      (∀ x y z, K.Adj x y → K.Adj y z → ¬ K.Adj z x) ∧
      (∀ x y, x ≠ y → ¬ K.Adj x y → ¬ K.Adj y x → ∃ z, K.Adj y z ∧ K.Adj z x) ∧
      orderedNonEdges K ≤ orderedNonEdges H ∧
      ∀ F : Finset (V × V), (∀ m (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs K F) c) →
        ∃ J : Finset (V × V), (∀ p ∈ J, G.Adj p.1 p.2) ∧
          (∀ m (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G J) c) ∧
          J.card ≤ F.card + loss

/-
The residual graphs must pass every such comparison, even if the
new digraph is cyclic. This removes, for example, ordered blocks
whose backward arcs go from one side of a cut to the other and
cost at most the drop in budget on filling all block interfaces
forward. The blocks themselves may have arbitrary internal cycles.
No internal feedback sets are needed to test the new condition.
For example, take the seven classes in the order of Peng and Wu,
section 2 of Zenodo 25075094, with parameters 3, 5, 2. Replace
each vertex by a directed four-cycle. Fill forward between these
24 cycles, preserving the order inside each transitive class.
The two backward interfaces cost 480 arcs, with tails in the last
two classes and heads in the first two. The budget falls from
672 to 24. The cyclic blocks need no changes.
-/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ x y, G.Adj x y → ¬ G.Adj y x) →
    (∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ¬ G.Adj y x → ∃ z, G.Adj y z ∧ G.Adj z x) →
    (∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c) →
    (∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      let cost := fun S : Finset V =>
        if ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c ∧ ∀ i, c i ∈ S then
          ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card / 4
        else 0
      orderedNonEdges G / 4 < cost A + cost Aᶜ +
        ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card) →
    (∀ (A : Finset V) (H : Digraph V) [DecidableRel H.Adj],
      (∀ x y, H.Adj x y → ¬ H.Adj y x) →
      (∀ x y z, H.Adj x y → H.Adj y z → ¬ H.Adj z x) →
      (∀ x y, G.Adj x y → ¬ H.Adj x y → x ∈ A ∧ y ∉ A) →
      orderedNonEdges H / 4 < orderedNonEdges G / 4 →
      orderedNonEdges G / 4 < orderedNonEdges H / 4 +
        ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2 ∧ ¬ H.Adj p.1 p.2)).card) →
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G

lemma descend (transfer : H1) (core : H2) (n : ℕ) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    Fintype.card V = n →
    (∀ x y, G.Adj x y → ¬ G.Adj y x) →
    (∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x) →
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G := by
  induction n using Nat.strong_induction_on with
  | h n smaller =>
    intro V ft de G dg hn ga gt
    have satCase (b : ℕ) : ∀ (G : Digraph V) [DecidableRel G.Adj],
        orderedNonEdges G / 4 = b →
        (∀ x y, G.Adj x y → ¬ G.Adj y x) →
        (∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x) →
        (∀ x y, x ≠ y → ¬ G.Adj x y → ¬ G.Adj y x → ∃ z, G.Adj y z ∧ G.Adj z x) →
        ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
          (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
          4 * F.card ≤ orderedNonEdges G := by
      induction b using Nat.strong_induction_on with
      | h b less =>
        intro X dx hb xa xt full
        by_cases cyc : ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle X c
        · by_contra fail
          apply fail
          apply core V X xa xt full cyc
          · intro A hA hB
            apply lt_of_not_ge
            intro cheap
            apply fail
            apply OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R2.glue X xa xt _ A hA hB cheap
            intro W fw dw Y dy hw
            exact smaller (Fintype.card W) (hw.trans_eq hn) W Y rfl
          · intro A Y dy ya yt side drop
            apply lt_of_not_ge
            intro cheap
            obtain ⟨K,dk,_,ka,kt,kfull,mono,lift⟩ := transfer V X A Y ya yt side
            have dec : orderedNonEdges K / 4 < b := by omega
            obtain ⟨F,_,hf,bf⟩ := less _ dec K rfl ka kt kfull
            obtain ⟨J,hj,cj,bj⟩ := lift F hf
            exact fail ⟨J,hj,cj,by omega⟩
        · refine ⟨∅,by simp,?_,by simp⟩
          intro m c cy
          exact cyc ⟨m,c,cy.1,cy.2.1,fun i => (cy.2.2 i).1⟩
    obtain ⟨X,ext,xa,xt,full⟩ := OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R2.saturate V G ga gt
    let : DecidableRel X.Adj := fun _ _ => Classical.propDecidable _
    exact OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R2.restrict_solution
      G X ext (satCase _ X rfl xa xt full)

theorem main : H1 → H2 → OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R2.H2 := by
  intro transfer core V ft de G dg ga gt _ _ _
  exact descend transfer core _ V G rfl ga gt

end OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R2_H2_R1
