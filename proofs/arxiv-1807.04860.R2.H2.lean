import OMAReductions.R_arxiv_1807_04860_R2

theorem OMA.solution : OMA.R_arxiv_1807_04860_R2.H2 := by
  intro Ω _ _ _ hc
  haveI : IsEmpty Ω := not_nonempty_iff.mp hc
  have h1 : (MeasureTheory.volume : MeasureTheory.Measure Ω) Set.univ = 1 :=
    MeasureTheory.measure_univ
  have h0 : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_isEmpty _
  rw [h0, MeasureTheory.measure_empty] at h1
  exact absurd h1 zero_ne_one
