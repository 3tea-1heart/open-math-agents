import OMAReductions.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2_H2_R1_H1_R1

-- Problem: opg-bounding-the-chromatic-number-of-triangle-free-graphs-with-fixed-maximum-degree.R2.H2.R1.H1.R1.H1
-- Credit: @parton69
-- Uses: @shc261392 for the statement and @walterreade for the split in receipt 153432.
-- Source: https://www.openproblemgarden.org/op/bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree

open SimpleGraph

/-- All neighbors of v may share one color. Every other vertex gets its own.
Regularity is unnecessary and the bound works for an arbitrary palette size. -/
private theorem colorFromOneVertex {W : Type} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (ht : H.CliqueFree 3) (v : W) {k : ℕ}
    (hn : Fintype.card W ≤ H.degree v + k) : H.Colorable (k+1) := by
  classical
  let S := (H.neighborFinset v)ᶜ
  have hc : Fintype.card ↥S ≤ Fintype.card (Fin k) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    dsimp only [S]
    rw [Finset.card_compl, H.card_neighborFinset_eq_degree]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let c : W → Fin (k+1) := fun x => if h : x ∈ S then (e ⟨x,h⟩).succ else 0
  refine ⟨Coloring.mk c ?_⟩
  intro x y hxy
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · simp only [c, dif_pos hx, dif_pos hy]
      intro h
      exact hxy.ne (congrArg Subtype.val (e.injective (Fin.succ_injective _ h)))
    · simp [c, hx, hy]
  · by_cases hy : y ∈ S
    · simp only [c, dif_neg hx, dif_pos hy]
      exact (Fin.succ_ne_zero _).symm
    · have h₁ : H.Adj v x := by simpa [S] using hx
      have h₂ : H.Adj v y := by simpa [S] using hy
      exact (ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨h₁, h₂, hxy⟩)).elim

theorem OMA.solution : OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2_H2_R1_H1_R1.H1 := by
  intro W _ H _ hn ht hreg
  rcases isEmpty_or_nonempty W with h | hw
  · exact SimpleGraph.Colorable.of_isEmpty 6
  · let v := Classical.choice hw
    exact colorFromOneVertex H ht v (k := 5) (by rw [hreg v]; omega)
