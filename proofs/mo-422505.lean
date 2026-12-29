import OMAStatements.S_mo_422505

/- The path construction of Hollom and Randall Shaw (arXiv:2511.13709, §§2, 3.2–3.3)
is used with one block for each initial segment of the natural numbers. Block `n` has inner tiles
`inl i` and outer tiles `inr j`. The vertex `side n i p` lies in the inner tile `i` and in the outer
tile `p.succAbove i`; the vertex `base k` lies in the outer tile `k` of every block which has one. -/
abbrev PathTile := Σ n : ℕ, Fin n ⊕ Fin (n + 1)

inductive PathVertex
  | side (n : ℕ) (i : Fin n) (p : Fin (n + 1))
  | base (k : ℕ)

def pathTile (t : PathTile) : Set PathVertex := fun
  | .side n i p => t = ⟨n, .inl i⟩ ∨ t = ⟨n, .inr (p.succAbove i)⟩
  | .base k => ∃ n j, t = ⟨n, .inr j⟩ ∧ j.val = k

def pathGraph422505 : SimpleGraph PathVertex where
  Adj x y := x ≠ y ∧ ∃ t, x ∈ pathTile t ∧ y ∈ pathTile t
  symm := ⟨fun _ _ ⟨h, t, a, b⟩ => ⟨h.symm, t, b, a⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/- Every clique lies in a tile. -/
theorem clique_sub_pathTile {s : Set PathVertex} (hs : pathGraph422505.IsClique s) :
    ∃ t, s ⊆ pathTile t := by
  by_cases h : ∃ n i p, .side n i p ∈ s
  · obtain ⟨n, i, p, h⟩ := h
    have key (q : Fin (n + 1)) (hv : .side n i q ∈ s) w (hw : w ∈ s) :
        w ∈ pathTile ⟨n, .inl i⟩ ∨ w ∈ pathTile ⟨n, .inr (q.succAbove i)⟩ := by
      by_cases e : .side n i q = w
      · exact e ▸ .inl (.inl rfl)
      obtain ⟨t, rfl | rfl, h⟩ := (hs hv hw e).2
      exacts [.inl h, .inr h]
    by_cases h' : s ⊆ pathTile ⟨n, .inr (p.succAbove i)⟩
    · exact ⟨_, h'⟩
    obtain ⟨w, hw, hwp⟩ := Set.not_subset.1 h'
    refine ⟨⟨n, .inl i⟩, fun x hx => (key p h x hx).elim id fun hxp => ?_⟩
    have hwi := (key p h w hw).resolve_right hwp
    obtain ⟨m, l, q⟩ | k := w
    swap
    · obtain ⟨_, _, ⟨⟩, _⟩ := hwi
    obtain hwi | ⟨⟨⟩⟩ := hwi
    cases hwi
    refine (key q hw x hx).elim id fun hxq => (hwp (.inr ?_)).elim
    obtain ⟨m, l, r⟩ | k := x
    · obtain ⟨⟨⟩⟩ | a := hxp
      obtain ⟨⟨⟩⟩ | b := hxq
      exact a.trans b.symm
    obtain ⟨_, _, ⟨⟩, rfl⟩ := hxp
    obtain ⟨_, _, ⟨⟩, e⟩ := hxq
    rw [Fin.ext e]
  · refine ⟨⟨sSup (PathVertex.base ⁻¹' s), .inr (.last _)⟩, fun w hw => ?_⟩
    obtain ⟨n, i, p⟩ | k := w
    · exact (h ⟨_, _, _, hw⟩).elim
    have : PathVertex.base ⁻¹' s = {k} :=
      Set.eq_singleton_iff_unique_mem.2 ⟨hw, fun l hl => by_contra fun e => by
        obtain ⟨t, ⟨_, _, rfl, rfl⟩, _, _, ⟨⟩, rfl⟩ := (hs hl hw (by simpa)).2
        exact e rfl⟩
    exact ⟨_, _, rfl, by simp [this]⟩

/- A block of size `n` has at least `n` used tiles, and one more if it uses the outer tile `e`. -/
theorem pathBlock_card {n : ℕ} {U : Finset (Fin n ⊕ Fin (n + 1))} (e : Fin (n + 1))
    (h : ∀ i, .inl i ∈ U ∨ .inr (e.succAbove i) ∈ U) : n + 1 ≤ (insert (.inr e) U).card := by
  let g (i : Fin n) : Fin n ⊕ Fin (n + 1) := if .inl i ∈ U then .inl i else .inr (e.succAbove i)
  have inj : g.Injective := fun i j h => by
    simp only [g] at h
    split_ifs at h <;> simp_all
  have hg i : g i ∈ U := by
    simp only [g]
    split_ifs with h'
    exacts [h', (h i).resolve_left h']
  have he : .inr e ∉ Finset.univ.image g := by simp [g, ite_eq_iff, Fin.succAbove_ne]
  have := Finset.card_le_card (Finset.insert_subset_insert (.inr e)
    (Finset.image_subset_iff.2 fun i (_ : i ∈ Finset.univ) => hg i))
  simpa [Finset.card_insert_of_notMem he, Finset.card_image_of_injective _ inj] using this

theorem OMA.solution : type_of% @OMA.S_mo_422505.main := by
  classical
  refine ⟨PathVertex, pathGraph422505, fun ⟨C, hc⟩ => ?_⟩
  choose r hr using fun c : C => clique_sub_pathTile (hc.1.1 _ c.2)
  have hv v : ∃ c : C, v ∈ c.1 := by simpa using Set.sUnion_eq_univ_iff.1 hc.1.2 v
  let U n : Finset (Fin n ⊕ Fin (n + 1)) := {x | ⟨n, x⟩ ∈ Set.range r}
  have mem {n x} c (h : r c = ⟨n, x⟩) : x ∈ U n := (Finset.mem_filter_univ _).2 ⟨c, h⟩
  have hU n e : n + 1 ≤ (insert (.inr e) (U n)).card := pathBlock_card e fun i => by
    obtain ⟨c, h⟩ := hv (.side n i e)
    obtain h | h := hr c h
    exacts [.inl (mem _ h), .inr (mem _ h)]
  have act k : ∃ n ≥ k, n < (U n).card := by
    obtain ⟨c, h⟩ := hv (.base k)
    obtain ⟨n, j, e, rfl⟩ := hr c h
    exact ⟨n, by omega, Finset.insert_eq_of_mem (mem _ e) ▸ hU n j⟩
  obtain ⟨a, -, ha⟩ := act 0
  obtain ⟨b, hab, hb⟩ := act (a + 1)
  have hm := (hU (b + 1) 0).trans (Finset.card_insert_le _ _)
  -- replace the used tiles of the blocks a, b, b + 1
  let S : Finset ℕ := {a, b, b + 1}
  obtain ⟨A, -, hA⟩ := Finset.subset_set_image_iff.1 (show ↑(S.sigma U) ⊆ r '' Set.univ from
    fun t ht => by simpa [U] using (Finset.mem_sigma.1 ht).2)
  let B : Finset PathTile := S.sigma fun n =>
    if n = b + 1 then Finset.univ.map .inr else Finset.univ.map .inl
  let X := A.map (.subtype _)
  let Y := B.image pathTile
  have hX x : x ∈ X → x ∈ C := (A.map_subtype_subset ·)
  have h := hc.2 (C \ X ∪ Y) ⟨?_, Set.sUnion_eq_univ_iff.2 fun v => ?_⟩
  · have h' := (Cardinal.mk_le_mk_of_subset (show ↑(X \ Y) ⊆ C \ (C \ X ∪ Y) by
      intro x; have := hX x; simp; tauto)).trans (h.trans (Cardinal.mk_le_mk_of_subset
      (show (C \ X ∪ Y) \ C ⊆ ↑(Y \ X) by intro x; have := hX x; simp; tauto)))
    simp only [Finset.coe_sort_coe, Cardinal.mk_coe_finset, Nat.cast_le,
      Finset.card_sdiff_le_card_sdiff_iff] at h'
    have := Finset.card_image_le (s := A) (f := r)
    rw [hA] at this
    replace := this.trans ((A.card_map _).ge.trans (h'.trans Finset.card_image_le))
    simp [B, S, Finset.card_sigma, Finset.sum_insert, apply_ite, show a ≠ b by omega,
      show a ≠ b + 1 by omega] at this
    omega
  · rintro d (hd | hd)
    · exact hc.1.1 d hd.1
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hd
    exact fun x hx y hy e => ⟨e, t, hx, hy⟩
  · obtain ⟨c, h⟩ := hv v
    by_cases hcX : c.1 ∈ X
    swap
    · exact ⟨c, .inl ⟨c.2, hcX⟩, h⟩
    obtain ⟨d, hd, e⟩ := Finset.mem_map.1 hcX
    obtain rfl := Subtype.ext e
    have hn := (Finset.mem_sigma.1 (hA ▸ Finset.mem_image_of_mem r hd)).1
    suffices ∃ u ∈ B, v ∈ pathTile u from
      let ⟨_, hu, h⟩ := this
      ⟨_, .inr (Finset.mem_image_of_mem _ hu), h⟩
    have h := hr d h
    obtain ⟨n, i, p⟩ | k := v
    · replace hn : n ∈ S := by obtain h | h := h <;> rwa [h] at hn
      by_cases e : n = b + 1
      · exact ⟨⟨n, .inr (p.succAbove i)⟩, Finset.mem_sigma.2 ⟨hn, by simp [e]⟩, .inr rfl⟩
      · exact ⟨⟨n, .inl i⟩, Finset.mem_sigma.2 ⟨hn, by simp [e]⟩, .inl rfl⟩
    · obtain ⟨n, j, e, rfl⟩ := h
      simp [e, S] at hn
      exact ⟨⟨b + 1, .inr ⟨j, by omega⟩⟩, by simp [B, S], _, _, rfl, rfl⟩
