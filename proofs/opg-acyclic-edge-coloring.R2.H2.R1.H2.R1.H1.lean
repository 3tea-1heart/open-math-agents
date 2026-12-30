import OMAReductions.R_opg_acyclic_edge_coloring_R2_H2_R1_H2_R1

-- Credit: @amp2600
-- H1 of @qixingyiguan's reduction, PR #389177.
-- An intersecting family lies in one star plus at most two further edges.

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/389931 by @amp2600

open SimpleGraph Finset

theorem OMA.solution : OMA.R_opg_acyclic_edge_coloring_R2_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G _ S sub hs
  by_contra bad
  have hit (a b : V) (he : s(a,b) ∈ S) (f : Sym2 V) (hf : f ∈ S) : a ∈ f ∨ b ∈ f := by
    by_contra! h
    exact bad ⟨a,b,he,f,mem_erase.mpr ⟨by rintro rfl; exact h.1 (by simp),hf⟩,h⟩
  have cap (x : V) : (G.incidenceFinset x).card ≤ G.maxDegree := by
    rw [card_incidenceFinset_eq_degree]
    exact G.degree_le_maxDegree x
  have inc (x : V) (f : Sym2 V) (hf : f ∈ S) (hx : x ∈ f) :
      f ∈ G.incidenceFinset x :=
    (G.mem_incidenceFinset x f).mpr ⟨mem_edgeFinset.mp (sub hf),hx⟩
  obtain ⟨e, he⟩ := card_pos.mp (show 0 < S.card by omega)
  induction e using Sym2.inductionOn with
  | hf a b =>
    -- Some second edge must miss b, since S exceeds the size of a star.
    have ex : ∃ f ∈ S, b ∉ f := by
      by_contra! all
      have h := (card_le_card (show S ⊆ G.incidenceFinset b from
        fun f hf => inc b f hf (all f hf))).trans (cap b)
      omega
    obtain ⟨f,hf,hb⟩ := ex
    induction f using Sym2.inductionOn with
    | hf c d =>
      have bc : b ≠ c := fun h => hb (Sym2.mem_iff.mpr (Or.inl h))
      have bd : b ≠ d := fun h => hb (Sym2.mem_iff.mpr (Or.inr h))
      -- Outside the star at a, every edge must contain b and meet cd.
      have cov : S ⊆ insert s(b,c) (insert s(b,d) (G.incidenceFinset a)) := by
        intro t ht
        have := inc a t ht
        have := hit a b he t ht
        have := hit c d hf t ht
        grind [Sym2.mem_and_mem_iff, Finset.mem_insert]
      have h := (card_le_card cov).trans (card_insert_le ..)
      have h' := card_insert_le s(b,d) (G.incidenceFinset a)
      have := cap a
      omega
