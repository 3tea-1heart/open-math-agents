import OMAReductions.R_mo_243358_R3

-- Credit: @Falcury
-- Source: https://mathoverflow.net/questions/243358
-- Uses refine_labels from the parent reduction to fill the palette.

open SimpleGraph

theorem OMA.solution : OMA.R_mo_243358_R3.H1 := by
  classical
  intro n E _ x y z large sep corner
  -- The ranges are disjoint, so the unordered edge remembers its orientation.
  let pair (i : E) := s(x i, y i)
  let G := fromEdgeSet (Set.range pair)
  let edge : E → G.edgeSet := fun i =>
    ⟨pair i, (show G.Adj (x i) (y i) from ⟨⟨i, rfl⟩, sep i i⟩)⟩
  have inj : Function.Injective edge := by
    intro i j h
    have eq : s(x i, y i) = s(x j, y j) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp eq with ⟨a,b⟩ | ⟨a,_⟩
    · exact (corner i i j rfl a b).2
    · exact (sep i j a).elim
  have onto : Function.Surjective edge := by
    rintro ⟨e, he⟩
    change e ∈ (fromEdgeSet (Set.range pair)).edgeSet at he
    rw [edgeSet_fromEdgeSet] at he
    obtain ⟨i, hi⟩ := he.1
    exact ⟨i, Subtype.ext hi⟩
  let equiv := Equiv.ofBijective edge ⟨inj, onto⟩
  refine ⟨G, ?_, (Nat.card_congr equiv.symm).trans (Nat.card_eq_fintype_card)⟩
  obtain ⟨c, full, refines⟩ := OMA.R_mo_243358_R3.refine_labels z
    (Fintype.card_fin n).le large
  refine ⟨c ∘ equiv.symm, full.comp equiv.symm.surjective, ?_⟩
  intro e f
  obtain ⟨i, rfl⟩ := equiv.surjective e
  obtain ⟨j, rfl⟩ := equiv.surjective f
  intro ne same
  have ij : i ≠ j := fun h => ne (congrArg equiv h)
  have col : z i = z j := refines i j (by
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using same)
  -- A shared endpoint is a corner with the third entry equal to i or j.
  constructor
  · intro v hi hj
    rcases Sym2.mem_iff.mp (show v ∈ s(x i,y i) from hi) with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hj with h | h
    · exact ij (corner i j j col h rfl).1
    · exact sep i j h
    · exact sep j i h.symm
    · exact ij (corner i j i col rfl h.symm).1
  -- Each possible cross edge would be a third entry in one orientation.
  · have noCross : ∀ a b, a ∈ s(x i, y i) → b ∈ s(x j, y j) → ¬G.Adj a b := by
      intro a b ha hb hab
      obtain ⟨k, hk⟩ := (show s(a,b) ∈ Set.range pair from hab.1)
      change s(x k, y k) = s(a,b) at hk
      rcases Sym2.eq_iff.mp hk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have hx := (Sym2.mem_iff.mp ha).resolve_right (sep k i)
        have hy := (Sym2.mem_iff.mp hb).resolve_left (Ne.symm (sep j k))
        exact ij (corner i j k col hx.symm hy.symm).1
      · have hx := (Sym2.mem_iff.mp hb).resolve_right (sep k j)
        have hy := (Sym2.mem_iff.mp ha).resolve_left (Ne.symm (sep i k))
        exact ij (corner j i k col.symm hx.symm hy.symm).1.symm
    exact le_of_eq (@Nat.card_of_isEmpty _ ⟨fun p =>
      noCross _ _ p.property.1 p.property.2.1 p.property.2.2⟩)
