import OMAReductions.R_arxiv_2310_05248_R3

/-!
# Empty right-side case for bipartite path covers

With no right-side vertices the deficiency is at least `m`, so the `m` trivial
one-vertex paths cover the left side.
-/

open OMA.S_arxiv_2310_05248

theorem OMA.solution : OMA.R_arxiv_2310_05248_R3.H1 := by
  intro m G _ _
  refine ⟨m, Sum.inl, Sum.inl, fun i => ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil⟩,
    ?_, ?_, ?_⟩
  · have h := Finset.le_sup (f := fun S : Finset (Fin m) =>
      S.card - Nat.card {y : Fin 0 // ∃ a ∈ S, ∃ b ∈ S,
        a ≠ b ∧ G.Adj (Sum.inl a) (Sum.inr y) ∧ G.Adj (Sum.inl b) (Sum.inr y)})
      (Finset.mem_univ (Finset.univ : Finset (Fin m)))
    simpa [deficiency] using h
  · intro i j hij
    simp [List.Disjoint, hij]
  · intro x
    exact ⟨x, by simp⟩
