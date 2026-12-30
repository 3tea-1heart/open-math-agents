import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R3_H1_R1

-- Step opg-arc-disjoint-directed-cycles-in-regular-directed-graphs.R3.H1.R1.H1
-- Credit: @HenryHe520
-- The R3.H1 notes by @para1lel and @tygyh suggested counting saturated neighborhoods.
-- We use only domination of the other neighbors, in both orientations.

open Finset

namespace SmallOriented

variable {V : Type} {R : V → V → Prop}

/-- The arc from x to v puts v before every other out-neighbor of x. -/
private def First (R : V → V → Prop) (x v : V) : Prop :=
  R x v ∧ ∀ y, R x y → y = v ∨ R v y

private def PairAt (R : V → V → Prop) (v : V) : Prop :=
  ∃ a b, a ≠ b ∧ First R a v ∧ First R b v

private lemma first_unique (asym : ∀ x y, R x y → ¬ R y x) {x v w : V}
    (hv : First R x v) (hw : First R x w) : v = w := by
  by_contra h
  exact asym v w ((hv.2 w hw.1).resolve_left (Ne.symm h))
    ((hw.2 v hv.1).resolve_left h)

-- If x selects v, then v is the only possible reverse witness at x.
private lemma excludes_reverse (asym : ∀ x y, R x y → ¬ R y x) {x v : V}
    (h : First R x v) : ¬ PairAt (flip R) x := by
  have only : ∀ y, First (flip R) y x → y = v := by
    intro y hy
    rcases h.2 y hy.1 with e | hvy
    · exact e
    rcases hy.2 v hvy with e | hvx
    · subst v
      exact (asym x x h.1 h.1).elim
    · exact (asym x v h.1 hvx).elim
  rintro ⟨a, b, hab, ha, hb⟩
  exact hab ((only a ha).trans (only b hb).symm)

-- Every center would have two witnesses, but each witness has only one center.
private lemma no_cover [Finite V] [Nonempty V]
    (asym : ∀ x y, R x y → ¬ R y x)
    (cover : ∀ v, PairAt R v ∨ PairAt (flip R) v) : False := by
  have rev : ∀ x y, flip R x y → ¬ flip R y x := fun x y => asym y x
  let W (x v : V) := First R x v ∨ First (flip R) x v
  have mixed {x v w : V} (h : First R x v) (h' : First (flip R) x w) : False :=
    (cover x).elim (excludes_reverse rev h') (excludes_reverse asym h)
  have unique : ∀ {x v w}, W x v → W x w → v = w := by
    rintro x v w (hv | hv) (hw | hw)
    · exact first_unique asym hv hw
    · exact (mixed hv hw).elim
    · exact (mixed hw hv).elim
    · exact first_unique rev hv hw
  have two : ∀ v, ∃ a b, a ≠ b ∧ W a v ∧ W b v := by
    intro v
    rcases cover v with ⟨a, b, h, ha, hb⟩ | ⟨a, b, h, ha, hb⟩
    · exact ⟨a, b, h, .inl ha, .inl hb⟩
    · exact ⟨a, b, h, .inr ha, .inr hb⟩
  choose f g hne hf hg using two
  have inj : Function.Injective f := by
    intro i j e
    have hi := hf i
    rw [e] at hi
    exact unique hi (hf j)
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w, hw⟩ := Finite.surjective_of_injective inj (g v)
  have h := hf w
  rw [hw] at h
  have e : w = v := unique h (hg v)
  subst w
  exact hne v hw

-- Each row contains the center and all of B. At equality this exhausts the row.
private lemma side [Fintype V] [DecidableEq V] [DecidableRel R]
    {k : ℕ} {v : V} {A B : Finset V}
    (deg : ∀ x, (univ.filter (fun y => R x y)).card = k) (loop : ¬ R v v)
    (ha : ∀ a ∈ A, R a v) (hb : ∀ b ∈ B, R v b)
    (big : k < A.card + B.card) (full : ∀ a ∈ A, ∀ b ∈ B, R a b) :
    B.card + 1 ≤ k ∧ (k = B.card + 1 → PairAt R v) := by
  have sub : B ⊆ univ.filter (fun y => R v y) :=
    fun b h => mem_filter.mpr ⟨mem_univ b, hb b h⟩
  have bound : B.card ≤ k := (card_le_card sub).trans_eq (deg v)
  have nv : v ∉ B := fun h => loop (hb v h)
  have rows : ∀ a ∈ A, insert v B ⊆ univ.filter (fun y => R a y) := by
    intro a h y hy
    refine mem_filter.mpr ⟨mem_univ y, ?_⟩
    rcases mem_insert.mp hy with rfl | hy
    · exact ha a h
    · exact full a h y hy
  constructor
  · obtain ⟨a, h⟩ := card_pos.mp (show 0 < A.card by omega)
    have hle := card_le_card (rows a h)
    rwa [card_insert_of_notMem nv, deg a] at hle
  · intro eq
    have first : ∀ a ∈ A, First R a v := by
      intro a h
      have e := eq_of_subset_of_card_le (rows a h) (by
        rw [card_insert_of_notMem nv, deg a, eq])
      refine ⟨ha a h, ?_⟩
      intro y hy
      have hy' : y ∈ insert v B := e.symm ▸ mem_filter.mpr ⟨mem_univ y, hy⟩
      exact (mem_insert.mp hy').imp_right (hb y)
    obtain ⟨a, ha', b, hb', hne⟩ := one_lt_card.mp (show 1 < A.card by omega)
    exact ⟨a, b, hne, first a ha', first b hb'⟩

end SmallOriented

open SmallOriented

theorem OMA.solution : OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R3_H1_R1.H1 := by
  intro V _ _ _ G _ k hn loop outDeg inDeg _ rect asym
  exfalso
  have small : k ≤ 4 := by
    obtain ⟨v⟩ := ‹Nonempty V›
    let O := univ.filter (fun w => G.Adj v w)
    let I := univ.filter (fun w => G.Adj w v)
    have dis : Disjoint O I := disjoint_left.mpr fun x hx hy =>
      asym v x (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have nv : v ∉ O ∪ I := by
      intro h
      rcases mem_union.mp h with h | h <;> exact loop v (mem_filter.mp h).2
    have cap := card_le_univ (insert v (O ∪ I))
    have hO : O.card = k := outDeg v
    have hI : I.card = k := inDeg v
    rw [card_insert_of_notMem nv, card_union_of_disjoint dis, hO, hI] at cap
    omega
  apply no_cover asym
  intro v
  obtain ⟨A, B, ha, hb, big, cross⟩ := rect v
  have full : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
    intro a h b h'
    apply (cross a h b h').resolve_left
    rintro rfl
    exact asym a v (ha a h) (hb a h')
  obtain ⟨lb, left⟩ := side (R := G.Adj) outDeg (loop v) ha hb big full
  have big' : k < B.card + A.card := by omega
  obtain ⟨la, right⟩ := side (R := fun x y => G.Adj y x) inDeg (loop v) hb ha big'
    (fun b h a h' => full a h' b h)
  have sat : k = B.card + 1 ∨ k = A.card + 1 := by omega
  exact sat.imp left right
