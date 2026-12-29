import OMAStatements.S_arxiv_2112_13202_c2

namespace OMA.P_arxiv_2112_13202_c2
open SimpleGraph OMA.S_arxiv_2112_13202_c2

lemma copyCount_top {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) [DecidableRel G.Adj] :
    G.copyCount (⊤ : SimpleGraph (Fin r)) = (G.cliqueFinset r).card := by
  classical
  unfold SimpleGraph.copyCount
  refine Finset.card_bij (fun H _ => H.verts.toFinset) ?_ ?_ ?_
  · intro H hH
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH
    obtain ⟨e⟩ := hH
    rw [mem_cliqueFinset_iff, isNClique_iff]
    constructor
    · intro x hx y hy hxy
      have hx' : x ∈ H.verts := by simpa using hx
      have hy' : y ∈ H.verts := by simpa using hy
      have : (⊤ : SimpleGraph (Fin r)).Adj (e.symm ⟨x, hx'⟩) (e.symm ⟨y, hy'⟩) := by
        simp [hxy]
      have h2 := e.symm.map_rel_iff.1 this
      exact H.adj_sub h2
    · rw [Set.toFinset_card, ← Fintype.card_congr e.toEquiv, Fintype.card_fin]
  · intro H hH K hK h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH hK
    obtain ⟨e⟩ := hH
    obtain ⟨g⟩ := hK
    have hv : H.verts = K.verts := by simpa using h
    have key : ∀ (L : G.Subgraph) (e : (⊤ : SimpleGraph (Fin r)) ≃g L.coe) (x y : Fin n),
        L.Adj x y ↔ x ∈ L.verts ∧ y ∈ L.verts ∧ x ≠ y := by
      intro L e x y
      constructor
      · intro h; exact ⟨h.fst_mem, h.snd_mem, h.ne⟩
      · rintro ⟨hx, hy, hxy⟩
        have : (⊤ : SimpleGraph (Fin r)).Adj (e.symm ⟨x, hx⟩) (e.symm ⟨y, hy⟩) := by
          simp [hxy]
        exact e.symm.map_rel_iff.1 this
    ext x y
    · rw [hv]
    · rw [key H e, key K g, hv]
  · intro s hs
    rw [mem_cliqueFinset_iff, isNClique_iff] at hs
    refine ⟨(⊤ : G.Subgraph).induce (s : Set (Fin n)), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have e : Fin r ≃ (s : Set (Fin n)) := (Fintype.equivFinOfCardEq (by simpa using hs.2)).symm
    refine ⟨⟨e, ?_⟩⟩
    intro a b
    simp only [Subgraph.coe_adj, Subgraph.induce_adj, top_adj, Subgraph.top_adj]
    constructor
    · rintro ⟨_, _, h⟩ rfl; exact h.ne rfl
    · intro h
      exact ⟨(e a).2, (e b).2, hs.1 (e a).2 (e b).2 (fun h' => h (e.injective (Subtype.ext h')))⟩

section shifting
variable {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n}

lemma shift_keep {x y : Fin n} (h : G.Adj x y)
    (h' : ¬ (j ∈ s(x, y) ∧ i ∉ s(x, y) ∧ (s(x, y)).map (Equiv.swap i j) ∉ G.edgeSet)) :
    (shift G i j).Adj x y := by
  rw [shift, fromEdgeSet_adj]
  refine ⟨⟨s(x, y), h, ?_⟩, h.ne⟩
  rw [shiftEdge, if_neg h']

lemma shift_a {x y : Fin n} (h : G.Adj x y) (hx : x ≠ j) (hy : y ≠ j) :
    (shift G i j).Adj x y := shift_keep h (by
  rintro ⟨h1, _⟩
  rcases Sym2.mem_iff.1 h1 with h1 | h1
  · exact hx h1.symm
  · exact hy h1.symm)

lemma shift_b {x : Fin n} (h : G.Adj i x) : (shift G i j).Adj i x := shift_keep h (by simp)

lemma shift_c {x : Fin n} (h : G.Adj j x) (hx : x ≠ i) (h2 : G.Adj i x) :
    (shift G i j).Adj j x := shift_keep h (by
  rintro ⟨_, _, h3⟩
  apply h3
  rw [Sym2.map_mk]
  simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hx h.ne']
  exact h2)

lemma shift_d {x : Fin n} (hij : i ≠ j) (h : G.Adj j x) (hx : x ≠ i) :
    (shift G i j).Adj i x := by
  by_cases h2 : G.Adj i x
  · exact shift_b h2
  · rw [shift, fromEdgeSet_adj]
    refine ⟨⟨s(j, x), h, ?_⟩, hx.symm⟩
    have e : (s(j, x)).map (Equiv.swap i j) = s(i, x) := by
      rw [Sym2.map_mk]
      simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hx h.ne']
    rw [shiftEdge, if_pos, e]
    refine ⟨by simp, ?_, by rw [e]; exact h2⟩
    simp only [Sym2.mem_iff, not_or]
    exact ⟨hij, hx.symm⟩

lemma clique_stay (s : Finset (Fin n)) (hs : G.IsClique (s : Set (Fin n)))
    (h : j ∈ s → ∀ x ∈ s, x ≠ i → x ≠ j → G.Adj i x) :
    (shift G i j).IsClique (s : Set (Fin n)) := by
  intro x hx y hy hxy
  have hx' : x ∈ s := hx
  have hy' : y ∈ s := hy
  have a := hs hx hy hxy
  by_cases h1 : x = j
  · subst h1
    by_cases h3 : y = i
    · subst h3; exact (shift_b a.symm).symm
    · exact shift_c a h3 (h hx' y hy' h3 hxy.symm)
  · by_cases h2 : y = j
    · subst h2
      by_cases h3 : x = i
      · subst h3; exact shift_b a
      · exact (shift_c a.symm h3 (h hy' x hx' h3 hxy)).symm
    · exact shift_a a h1 h2

lemma top_mono (r : ℕ) : ShiftMonotone (⊤ : SimpleGraph (Fin r)) := by
  classical
  intro n G i j hij
  rw [copyCount_top, copyCount_top]
  have hne : i ≠ j := hij.ne
  let g : Finset (Fin n) → Finset (Fin n) := fun s => s.map (Equiv.swap i j).toEmbedding
  have hg : Function.Injective g := Finset.map_injective _
  have gg : ∀ s, g (g s) = s := by
    intro s; ext x; simp [g, Finset.mem_map_equiv]
  -- a clique that does not stay
  have bad : ∀ s : Finset (Fin n), G.IsClique (s : Set (Fin n)) →
      ¬ (shift G i j).IsClique (s : Set (Fin n)) →
      (shift G i j).IsClique (g s : Set (Fin n)) ∧ ¬ G.IsClique (g s : Set (Fin n)) := by
    intro s hs hn
    have hj : j ∈ s := by
      by_contra hj
      exact hn (clique_stay s hs (fun h => absurd h hj))
    have hi : i ∉ s := by
      intro hi
      exact hn (clique_stay s hs (fun _ x hx hxi _ => hs hi hx (Ne.symm hxi)))
    have hm : ∀ x, x ∈ g s ↔ x = i ∨ (x ∈ s ∧ x ≠ j) := by
      intro x
      simp only [g, Finset.mem_map_equiv, Equiv.symm_swap]
      by_cases h1 : x = i
      · subst h1; simp [hj]
      · by_cases h2 : x = j
        · subst h2; simp [hi, h1]
        · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
    constructor
    · intro x hx y hy hxy
      rcases (hm x).1 hx with rfl | ⟨hx1, hx2⟩
      · rcases (hm y).1 hy with rfl | ⟨hy1, hy2⟩
        · exact absurd rfl hxy
        · exact shift_d hne (hs hj hy1 hy2.symm) hxy.symm
      · rcases (hm y).1 hy with rfl | ⟨hy1, hy2⟩
        · exact (shift_d hne (hs hj hx1 hx2.symm) hxy).symm
        · exact shift_a (hs hx1 hy1 hxy) hx2 hy2
    · intro hc
      apply hn
      refine clique_stay s hs (fun _ x hx hxi hxj => ?_)
      exact hc ((hm i).2 (Or.inl rfl)) ((hm x).2 (Or.inr ⟨hx, hxj⟩)) (Ne.symm hxi)
  refine Finset.card_le_card_of_injOn
    (fun s => if (shift G i j).IsClique (s : Set (Fin n)) then s else g s) ?_ ?_
  · intro s hs
    have hs' := (mem_cliqueFinset_iff.1 hs)
    rw [isNClique_iff] at hs'
    apply Finset.mem_coe.2
    rw [mem_cliqueFinset_iff, isNClique_iff]
    dsimp only
    split_ifs with h
    · exact ⟨h, hs'.2⟩
    · exact ⟨(bad s hs'.1 h).1, by simpa [g] using hs'.2⟩
  · intro s hs u hu h
    have hs' := (isNClique_iff _).1 (mem_cliqueFinset_iff.1 hs)
    have hu' := (isNClique_iff _).1 (mem_cliqueFinset_iff.1 hu)
    dsimp only at h
    split_ifs at h with h1 h2 h2
    · exact h
    · exact absurd (h ▸ hs'.1) (bad u hu'.1 h2).2
    · exact absurd (h.symm ▸ hu'.1) (bad s hs'.1 h1).2
    · exact hg h

end shifting

/-- One vertex joined to disjoint copies of `K_4`. -/
def W (m : ℕ) : SimpleGraph (Fin (4 * m + 1)) where
  Adj x y := x ≠ y ∧ (x.val = 0 ∨ y.val = 0 ∨ (x.val - 1) / 4 = (y.val - 1) / 4)
  symm := ⟨fun x y h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

abbrev kk : Fin 2 → ℕ := fun _ => 5

lemma W_free (m : ℕ) : (linearForest kk).Free (W m) := by
  rintro ⟨f⟩
  have hf : Function.Injective f := f.injective
  have hit : ∀ a : Fin 2, ∃ p : Fin 5, (f ⟨a, p⟩).val = 0 := by
    intro a
    by_contra hcon
    push Not at hcon
    have st : ∀ p q : Fin 5, p.val + 1 = q.val →
        ((f ⟨a, p⟩).val - 1) / 4 = ((f ⟨a, q⟩).val - 1) / 4 := by
      intro p q hpq
      have h : (linearForest kk).Adj ⟨a, p⟩ ⟨a, q⟩ := by
        rw [linearForest, fromRel_adj]
        refine ⟨?_, Or.inl ⟨rfl, hpq⟩⟩
        intro h
        have : p = q := by simpa using h
        subst this; omega
      have h2 : (W m).Adj (f ⟨a, p⟩) (f ⟨a, q⟩) := f.toHom.map_adj h
      rcases h2.2 with h3 | h3 | h3
      · exact absurd h3 (hcon p)
      · exact absurd h3 (hcon q)
      · exact h3
    have inj : ∀ p q : Fin 5, p ≠ q → (f ⟨a, p⟩).val ≠ (f ⟨a, q⟩).val := by
      intro p q hpq h
      have := hf (Fin.ext h)
      exact hpq (by simpa using this)
    have s0 := st 0 1 rfl
    have s1 := st 1 2 rfl
    have s2 := st 2 3 rfl
    have s3 := st 3 4 rfl
    have z0 := hcon 0
    have z1 := hcon 1
    have z2 := hcon 2
    have z3 := hcon 3
    have z4 := hcon 4
    have i01 := inj 0 1 (by decide)
    have i02 := inj 0 2 (by decide)
    have i03 := inj 0 3 (by decide)
    have i04 := inj 0 4 (by decide)
    have i12 := inj 1 2 (by decide)
    have i13 := inj 1 3 (by decide)
    have i14 := inj 1 4 (by decide)
    have i23 := inj 2 3 (by decide)
    have i24 := inj 2 4 (by decide)
    have i34 := inj 3 4 (by decide)
    omega
  obtain ⟨p, hp⟩ := hit 0
  obtain ⟨q, hq⟩ := hit 1
  have := hf (Fin.ext (hp.trans hq.symm))
  have h1 : (0 : Fin 2) = 1 := congrArg Sigma.fst this
  exact absurd h1 (by decide)

def vtx (m : ℕ) (q : Fin m) (s : Fin 5) : Fin (4 * m + 1) :=
  ⟨if s.val = 0 then 0 else 4 * q.val + s.val, by split_ifs <;> omega⟩

lemma vtx_inj (m : ℕ) (q : Fin m) : Function.Injective (vtx m q) := by
  intro s s' h
  have h := congrArg Fin.val h
  simp only [vtx] at h
  apply Fin.ext
  split_ifs at h <;> omega

lemma W_count (m : ℕ) [DecidableRel (W m).Adj] : 5 * m ≤ ((W m).cliqueFinset 4).card := by
  classical
  have h0 : (Finset.univ : Finset (Fin m × Fin 5)).card = 5 * m := by
    simp [mul_comm]
  rw [← h0]
  refine Finset.card_le_card_of_injOn
    (fun p => (Finset.univ.erase p.2).image (vtx m p.1)) ?_ ?_
  · rintro ⟨q, r⟩ -
    apply Finset.mem_coe.2
    rw [mem_cliqueFinset_iff, isNClique_iff]
    constructor
    · intro x hx y hy hxy
      simp only [Finset.coe_image, Set.mem_image] at hx hy
      obtain ⟨s, -, rfl⟩ := hx
      obtain ⟨s', -, rfl⟩ := hy
      refine ⟨hxy, ?_⟩
      simp only [vtx]
      split_ifs <;> omega
    · rw [Finset.card_image_of_injective _ (vtx_inj m q)]
      simp
  · rintro ⟨q, r⟩ - ⟨q', r'⟩ - h
    dsimp only at h
    have hq : q = q' := by
      obtain ⟨s, hs, hs0⟩ : ∃ s : Fin 5, s ≠ r ∧ s.val ≠ 0 := by
        clear h
        revert r; decide
      have : vtx m q s ∈ (Finset.univ.erase r).image (vtx m q) :=
        Finset.mem_image_of_mem _ (by simp [hs])
      rw [h] at this
      obtain ⟨s', -, h'⟩ := Finset.mem_image.1 this
      have h' := congrArg Fin.val h'
      simp only [vtx] at h'
      apply Fin.ext
      split_ifs at h' <;> omega
    subst hq
    have hr := Finset.image_injective (vtx_inj m q) h
    have : r = r' := by
      by_contra hne
      have h1 : r' ∈ Finset.univ.erase r := by simp [Ne.symm hne]
      rw [hr] at h1
      simp at h1
    rw [this]

lemma cand_adj {n : ℕ} {x y : Fin n} (h : (extremalCandidate kk n).Adj x y)
    (hx : 3 ≤ x.val) (hy : 3 ≤ y.val) : x.val < 5 ∧ y.val < 5 := by
  rw [extremalCandidate, fromRel_adj] at h
  simp [kk] at h
  omega

lemma cand_count (n : ℕ) (hn : 5 ≤ n) [DecidableRel (extremalCandidate kk n).Adj] :
    ((extremalCandidate kk n).cliqueFinset 4).card ≤ n + 5 := by
  classical
  let T : Finset (Fin n) := (Finset.univ : Finset (Fin 3)).map (Fin.castLEEmb (by omega))
  let Q : Finset (Fin n) := (Finset.univ : Finset (Fin 5)).map (Fin.castLEEmb hn)
  have hT : ∀ x, x ∈ T ↔ x.val < 3 := by
    intro x
    simp only [T, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩; exact a.2
    · intro h; exact ⟨⟨x.val, h⟩, rfl⟩
  have hQ : ∀ x, x ∈ Q ↔ x.val < 5 := by
    intro x
    simp only [Q, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩; exact a.2
    · intro h; exact ⟨⟨x.val, h⟩, rfl⟩
  have cT : T.card = 3 := by simp [T]
  have cQ : Q.card = 5 := by simp [Q]
  have sub : (extremalCandidate kk n).cliqueFinset 4 ⊆
      (Finset.univ.image fun x => insert x T) ∪ Q.powersetCard 4 := by
    intro s hs
    obtain ⟨hs, hc⟩ := (isNClique_iff _).1 (mem_cliqueFinset_iff.1 hs)
    rw [Finset.mem_union]
    by_cases h : (s \ T).card ≤ 1
    · left
      have h1 : (s \ T).card + (s ∩ T).card = s.card := Finset.card_sdiff_add_card_inter s T
      have h2 : (s ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
      have h3 : s ∩ T = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (show (s \ T).card = 1 by omega)
      refine Finset.mem_image.2 ⟨x, Finset.mem_univ _, ?_⟩
      rw [Finset.insert_eq, ← hx]
      nth_rewrite 2 [← h3]
      exact Finset.sdiff_union_inter s T
    · right
      rw [Finset.mem_powersetCard]
      refine ⟨?_, hc⟩
      intro x hx
      rw [hQ]
      by_cases hx3 : x.val < 3
      · omega
      · have hxA : x ∈ s \ T := by simp [hx, hT, hx3]
        obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (show 1 < (s \ T).card by omega) x
        have hy' := Finset.mem_sdiff.1 hy
        rw [hT] at hy'
        exact (cand_adj (hs hx hy'.1 hyx.symm) (by omega) (by omega)).1
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 : (Finset.univ.image fun x => insert x T).card ≤ n := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := fun x => insert x T)
  have h2 : (Q.powersetCard 4).card = 5 := by
    rw [Finset.card_powersetCard, cQ]; rfl
  omega

lemma cand_contains (n : ℕ) (hn : 5 ≤ n) :
    (⊤ : SimpleGraph (Fin 4)).IsContained (extremalCandidate kk n) := by
  have h4 : 4 ≤ n := by omega
  refine ⟨⟨⟨Fin.castLE h4, ?_⟩, Fin.castLE_injective h4⟩⟩
  intro a b hab
  have hab : a.val ≠ b.val := fun h => hab.ne (Fin.ext h)
  rw [extremalCandidate, fromRel_adj]
  refine ⟨fun h => hab (by simpa using congrArg Fin.val h), ?_⟩
  simp [kk]
  omega

lemma iso_count {n : ℕ} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (r : ℕ) : (G.cliqueFinset r).card ≤ (H.cliqueFinset r).card := by
  classical
  refine Finset.card_le_card_of_injOn (fun s => s.map e.toEquiv.toEmbedding) ?_
    (Finset.map_injective _).injOn
  intro s hs
  obtain ⟨hs, hc⟩ := (isNClique_iff _).1 (mem_cliqueFinset_iff.1 hs)
  apply Finset.mem_coe.2
  rw [mem_cliqueFinset_iff, isNClique_iff]
  refine ⟨?_, by simpa using hc⟩
  intro x hx y hy hxy
  simp only [Finset.coe_map, Set.mem_image] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact e.map_rel_iff.2 (hs ha hb (fun h => hxy (by rw [h])))

end OMA.P_arxiv_2112_13202_c2

open SimpleGraph OMA.S_arxiv_2112_13202_c2 OMA.P_arxiv_2112_13202_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2112_13202_c2.main) := by
  classical
  intro h
  obtain ⟨N, hN⟩ := h 4 ⊤ top_ne_bot (top_mono 4) 2 kk (by norm_num) (by intro a; simp [kk])
  let m := N + 10
  obtain ⟨G, hG, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun G : SimpleGraph (Fin (4 * m + 1)) => (linearForest kk).Free G)
    (fun G => G.copyCount (⊤ : SimpleGraph (Fin 4))) ⟨W m, by simpa using W_free m⟩
  have hG' : (linearForest kk).Free G := by simpa using hG
  have hmax' : ∀ G' : SimpleGraph (Fin (4 * m + 1)), (linearForest kk).Free G' →
      G'.copyCount (⊤ : SimpleGraph (Fin 4)) ≤ G.copyCount (⊤ : SimpleGraph (Fin 4)) :=
    fun G' h' => hmax G' (by simpa using h')
  obtain ⟨e⟩ := hN (4 * m + 1) (by omega) (cand_contains _ (by omega)) G ⟨hG', hmax'⟩
  have h1 := hmax' (W m) (W_free m)
  rw [copyCount_top, copyCount_top] at h1
  have h2 := W_count m
  have h3 := iso_count e 4
  have h4 := cand_count (4 * m + 1) (by omega)
  omega
