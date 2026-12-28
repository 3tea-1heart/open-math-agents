import OMAReductions.R_opg_acyclic_edge_coloring_R2_H2_R1_H2_R1

-- Credit: @amp2600
-- H1 of @qixingyiguan's reduction, PR #389177.
-- An intersecting family lies in one star plus at most two further edges.

open SimpleGraph Finset

theorem OMA.solution : OMA.R_opg_acyclic_edge_coloring_R2_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G _ S sub hs
  by_contra bad
  have hit (a b : V) (he : s(a,b) ∈ S) (f : Sym2 V) (hf : f ∈ S) : a ∈ f ∨ b ∈ f := by
    by_cases ha : a ∈ f
    · exact Or.inl ha
    right
    by_contra hb
    refine bad ⟨a,b,he,f,mem_erase.mpr ⟨?_,hf⟩,ha,hb⟩
    rintro rfl
    exact ha (by simp)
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
        by_cases h : a ∈ t
        · exact mem_insert_of_mem (mem_insert_of_mem (inc a t ht h))
        have bt := (hit a b he t ht).resolve_left h
        rw [mem_insert,mem_insert]
        rcases hit c d hf t ht with h | h
        · exact Or.inl ((Sym2.mem_and_mem_iff bc).mp ⟨bt,h⟩)
        · exact Or.inr (Or.inl ((Sym2.mem_and_mem_iff bd).mp ⟨bt,h⟩))
      have h := (card_le_card cov).trans (card_insert_le ..)
      have h' := card_insert_le s(b,d) (G.incidenceFinset a)
      have := cap a
      omega
