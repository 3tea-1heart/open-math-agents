import OMAReductions.R_arxiv_2303_10615_R2

-- Credit: @ckpxgfnksd-max
-- Empty-vertex branch of #395005. See Hušek and Šámal, arXiv:2303.10615, Conjecture 5.
open OMA.S_arxiv_2303_10615

/-- An edgeless graph has one circuit double cover, even with isolated vertices.
The empty set of edges is not a circuit, so it cannot be added with multiplicity. -/
private theorem edgeless_count {V E : Type} [DecidableEq V] [DecidableEq E] [IsEmpty E]
    (ends : E → Sym2 V) : nu ends = 1 := by
  have unique : {C : Multiset (Finset E) | IsCDC ends C} = {0} := by
    ext C
    constructor
    · intro h
      change C = 0
      by_contra hn
      obtain ⟨S,hS⟩ := Multiset.exists_mem_of_ne_zero hn
      obtain ⟨e,_⟩ := (h.1 S hS).1
      exact isEmptyElim e
    · intro h
      change C = 0 at h
      subst C
      exact ⟨by simp,fun e => isEmptyElim e⟩
  rw [nu, unique, Set.ncard_singleton]

theorem OMA.solution : OMA.R_arxiv_2303_10615_R2.H2 := by
  intro V E _ _ _ _ ends hv _ _ _ _
  let : IsEmpty V := ⟨fun v => hv ⟨v⟩⟩
  let : IsEmpty E := ⟨fun e => by
    have p := ends e
    induction p using Sym2.inductionOn with
    | _ x y => exact isEmptyElim x⟩
  simp [edgeless_count]
