import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H2_R1_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `TotalColoringConjecture.total_coloring_conjecture.R1.H2.R1.H1.R1.H1`

Every finite simple graph `G` with `G.maxDegree ≤ 2` is totally `4`-colourable.
In each connected component a longest chain (a duplicate-free list with consecutive entries
adjacent) contains every vertex, and every edge joins two cyclically consecutive entries.
So each component sits inside a cycle with `n` vertices, and one colouring of its `2n` positions
(vertices at the even positions, edges in between) covers paths, even cycles and odd cycles.
-/

namespace OMA.TotalColoringDegTwoH1

open SimpleGraph

/-- The colour of position `p` on a cycle with `n` vertices, that is with `2 * n` positions. -/
private def col (n p : ℕ) : Fin 4 :=
  if p < 2 * n - 6 * (n % 2) then ⟨p % 4, by omega⟩
  else ⟨(p - (2 * n - 6 * (n % 2))) % 3, by omega⟩

/-- Distinct positions at cyclic distance at most two get distinct colours. -/
private lemma col_ne {n a b : ℕ} (h : a < 2 * n ∧ b < 2 * n ∧ 2 ≤ n ∧ a ≠ b ∧
    (a ≤ b + 2 ∧ b ≤ a + 2 ∨ a + 2 * n ≤ b + 2 ∨ b + 2 * n ≤ a + 2)) : col n a ≠ col n b := by
  unfold col
  split_ifs <;> simp only [ne_eq, Fin.mk.injEq] <;> omega

private lemma exists_list {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ x, G.degree x ≤ 2) (r : V) :
    ∃ l : List V, (∀ x, G.Reachable r x → x ∈ l) ∧ ∀ x ∈ l, ∀ y ∈ l, G.Adj x y →
      l.idxOf x + 1 = l.idxOf y ∨ l.idxOf y + 1 = l.idxOf x ∨
      l.idxOf x = 0 ∧ l.idxOf y + 1 = l.length ∨ l.idxOf y = 0 ∧ l.idxOf x + 1 = l.length := by
  obtain ⟨l, ⟨hn, hc, hr⟩, hmax⟩ := Set.exists_max_image
    {l : List V | l.Nodup ∧ l.IsChain G.Adj ∧ r ∈ l} List.length
    ((List.finite_length_le V (Fintype.card V)).subset fun _ h => h.1.length_le_card)
    ⟨[r], by simp⟩
  have inner : ∀ i (h : i + 2 < l.length) y, G.Adj l[i+1] y → y = l[i] ∨ y = l[i+2] := by
    intro i h y hy
    by_contra hne
    push Not at hne
    have h1 := List.isChain_iff_getElem.1 hc i (by omega)
    have h2 := List.isChain_iff_getElem.1 hc (i+1) h
    exact (hd l[i+1]).not_gt (Finset.two_lt_card.2 ⟨y, by simpa, l[i], by simpa using h1.symm,
      l[i+2], by simpa using h2, hne.1, hne.2, by simp [hn.getElem_inj_iff]⟩)
  have closed : ∀ x y, G.Adj x y → x ∈ l → y ∈ l := by
    intro x y hxy hx
    by_contra hy
    have ext : ∀ m : List V, m.Perm l → m.IsChain G.Adj → (∀ z ∈ m.head?, G.Adj y z) → False := by
      intro m p hm hz
      have := hmax (y :: m) ⟨List.nodup_cons.2 ⟨mt p.mem_iff.1 hy, p.nodup_iff.2 hn⟩, hm.cons hz,
        by simp [p.mem_iff, hr]⟩
      simp [p.length_eq] at this
    obtain ⟨_ | i, hi, rfl⟩ := List.getElem_of_mem hx
    · exact ext l (.refl _) hc (by simp [List.head?_eq_getElem?, hi, hxy.symm])
    by_cases h : i + 2 < l.length
    · rcases inner i h y hxy with rfl | rfl <;> exact hy (List.getElem_mem _)
    · refine ext l.reverse l.reverse_perm (List.isChain_reverse.2 (hc.imp fun _ _ h => h.symm)) ?_
      have : l.length - 1 = i + 1 := by omega
      simp [List.getLast?_eq_getElem?, this, hi, hxy.symm]
  refine ⟨l, fun x h => ?_, fun x hx y hy hxy => ?_⟩
  · rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact hr
    | tail _ h ih => exact closed _ _ h ih
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    simp only [hn.idxOf_getElem]
    have hij : i ≠ j := fun h => hxy.ne (by simp [h])
    have key : ∀ i j (hi : i < l.length) (hj : j < l.length), G.Adj l[i] l[j] → 0 < i →
        i + 1 < l.length → i + 1 = j ∨ j + 1 = i := by
      rintro (_ | k) j hi hj h h0 h1
      · omega
      rcases inner k h1 _ h with e | e <;> rw [hn.getElem_inj_iff] at e <;> omega
    by_cases h : 0 < i ∧ i + 1 < l.length
    · have := key i j hi hj hxy h.1 h.2
      omega
    by_cases h' : 0 < j ∧ j + 1 < l.length
    · have := key j i hj hi hxy.symm h'.1 h'.2
      omega
    omega

end OMA.TotalColoringDegTwoH1

open OMA.TotalColoringDegTwoH1 in
theorem OMA.solution :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro V _ _ G _ hmax
  choose l hr hl using exists_list G fun x => (G.degree_le_maxDegree x).trans hmax
  let L x := l (G.connectedComponentMk x).out
  have mem x : x ∈ L x := hr _ x (SimpleGraph.ConnectedComponent.exact (Quot.out_eq _))
  have same : ∀ x y, G.Adj x y → L y = L x := fun x y h =>
    congrArg (fun C : G.ConnectedComponent => l C.out)
      (SimpleGraph.ConnectedComponent.sound h.reachable).symm
  have mem' x y (h : G.Adj x y) : y ∈ L x := same x y h ▸ mem y
  let n x := (L x).length
  let f x := (L x).idxOf x
  have key : ∀ x y, G.Adj x y → n y = n x ∧ f x < n x ∧ f y < n x ∧ f x ≠ f y ∧
      (f x + 1 = f y ∨ f y + 1 = f x ∨ f x = 0 ∧ f y + 1 = n x ∨ f y = 0 ∧ f x + 1 = n x) := by
    intro x y h
    simp only [n, f, same x y h]
    exact ⟨trivial, List.idxOf_lt_length_iff.2 (mem x), List.idxOf_lt_length_iff.2 (mem' x y h),
      fun e => h.ne ((List.idxOf_inj (mem x)).1 e), hl _ x (mem x) y (mem' x y h) h⟩
  let ec : Sym2 V → Fin 4 := Sym2.lift ⟨fun x y =>
    col (max (n x) (n y)) (if f x + 1 = f y ∨ f y + 1 = f x then f x + f y
      else 2 * max (n x) (n y) - 1), fun x y => by simp only [max_comm, or_comm, add_comm]⟩
  have edge : ∀ v (e : G.edgeSet), v ∈ e.1 → ∃ y, e.1 = s(v, y) ∧ G.Adj v y ∧
      ec e.1 = col (n v) (if f v + 1 = f y ∨ f y + 1 = f v then f v + f y else 2 * n v - 1) := by
    intro v e he
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.1 he
    have h : G.Adj v y := by simpa [hy] using e.2
    exact ⟨y, hy, h, by simp [ec, hy, (key v y h).1]⟩
  refine ⟨Sum.elim (fun v => col (n v) (2 * f v)) (fun e => ec e.1), ?_, ?_, ?_⟩
  · intro u v h
    have := key u v h
    rw [Sum.elim_inl, Sum.elim_inl, this.1]
    exact col_ne (by omega)
  · rintro e e' hee ⟨v, he, he'⟩
    obtain ⟨y, hy, h, hc⟩ := edge v e he
    obtain ⟨z, hz, h', hc'⟩ := edge v e' he'
    have : f y ≠ f z := fun k => hee <| Subtype.ext <| by
      simp only [f, same _ _ h, same _ _ h'] at k
      rw [hy, hz, (List.idxOf_inj (mem' v y h)).1 k]
    have := key v y h
    have := key v z h'
    rw [Sum.elim_inr, Sum.elim_inr, hc, hc']
    split_ifs <;> exact col_ne (by omega)
  · intro v e he
    obtain ⟨y, _, h, hc⟩ := edge v e he
    have := key v y h
    rw [Sum.elim_inl, Sum.elim_inr, hc]
    split_ifs <;> exact col_ne (by omega)
