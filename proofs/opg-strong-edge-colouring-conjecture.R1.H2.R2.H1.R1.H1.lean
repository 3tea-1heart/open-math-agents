import OMAReductions.R_opg_strong_edge_colouring_conjecture_R1_H2_R2_H1_R1

-- Step opg-strong-edge-colouring-conjecture.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction opg-strong-edge-colouring-conjecture.R1.H2.R2.H1.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/153453
-- We can discard both structural assumptions on the graph.

theorem OMA.solution : OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro V _ _ G _ hn hd _ _
  have hsum : 2 * G.edgeFinset.card ≤ Fintype.card V * 4 := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc
      _ ≤ ∑ _v : V, (4 : ℕ) :=
        Finset.sum_le_sum fun v _ => (G.degree_le_maxDegree v).trans hd.le
      _ = _ := by simp
  have hcard : Fintype.card G.edgeSet ≤ Fintype.card (Fin 20) := by
    rw [G.card_edgeSet, Fintype.card_fin]
    omega
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨c, fun _ _ hne heq => (hne (c.injective heq)).elim⟩
