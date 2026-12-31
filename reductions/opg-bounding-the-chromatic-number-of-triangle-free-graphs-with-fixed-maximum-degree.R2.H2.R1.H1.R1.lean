import OMAReductions.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2_H2_R1

/-!
Split H1 at Fintype.card W = 10.
-/

namespace OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2_H2_R1_H1_R1

open Finset Function SimpleGraph
open OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2

def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj], Fintype.card W ≤ 10 → H.CliqueFree 3 → H.IsRegularOfDegree 8 → H.Colorable 6

def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj], 10 < Fintype.card W → H.CliqueFree 3 → H.IsRegularOfDegree 8 → H.Colorable 6

theorem main : H1 → H2 → OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2_H2_R1.H1 := by
  intro h1 h2 W _ H _
  by_cases h : Fintype.card W ≤ 10
  · exact h1 W H h
  · exact h2 W H (Nat.lt_of_not_ge h)

end OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2_H2_R1_H1_R1
