import OMAReductions.R_TuzaConjecture_tuza_conjecture_R4

-- Credit: @yi908478-oss
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/395023
/- There cannot be three vertices in a clique because the ambient cardinality is zero. I use the existing `tuza_conjecture.variants.triangle_free` from Formal Conjectures. -/

theorem OMA.solution : OMA.R_TuzaConjecture_tuza_conjecture_R4.H2 := by
  intro V _ G h
  apply TuzaConjecture.tuza_conjecture.variants.triangle_free
  intro t ht
  have hv : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun v => h ⟨v⟩⟩
  have hc := Finset.card_le_univ t
  rw [(G.isNClique_iff.mp ht).2, hv] at hc
  omega
