import OMAReductions.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2_H2_R1_H1_R1

-- Step opg-bounding-the-chromatic-number-of-triangle-free-graphs-with-fixed-maximum-degree.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction opg-bounding-the-chromatic-number-of-triangle-free-graphs-with-fixed-maximum-degree.R2.H2.R1.H1.R1
-- Credit: @koganei
-- H1 := ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj], Fintype.card W ≤ 10 → H.CliqueFree 3 → H.IsRegularOfDegree 8 → H.Colorable 6

theorem OMA.solution : OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2_H2_R1_H1_R1.H1 := by
  intro W _ H _ hcard h3 hreg
  classical
  rcases isEmpty_or_nonempty W with hW | ⟨⟨v⟩⟩
  · exact ⟨⟨fun x => isEmptyElim x, fun {x} => isEmptyElim x⟩⟩
  exfalso
  have hv : (H.neighborFinset v).card = 8 := hreg.degree_eq v ▸ (H.card_neighborFinset_eq_degree v)
  obtain ⟨u, hu⟩ : (H.neighborFinset v).Nonempty := Finset.card_pos.mp (by omega)
  have huv : H.Adj v u := (H.mem_neighborFinset v u).mp hu
  have hu8 : (H.neighborFinset u).card = 8 := hreg.degree_eq u ▸ (H.card_neighborFinset_eq_degree u)
  have hdisj : Disjoint (H.neighborFinset v) (H.neighborFinset u) := by
    rw [Finset.disjoint_left]
    intro w hwv hwu
    rw [SimpleGraph.mem_neighborFinset] at hwv hwu
    exact h3 {v, u, w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, hwv, hwu⟩)
  have := Finset.card_union_of_disjoint hdisj
  have := Finset.card_le_univ (H.neighborFinset v ∪ H.neighborFinset u)
  omega

