import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1

-- Step Erdos151.erdos_151.R3.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1: hypothesis H1 of reduction Erdos151.erdos_151.R3.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1
-- Credit: @meat-daemon-404
-- H1 := ∀ (n : ℕ) (U T : Finset (Finset (Fin n))),   let E := fun t : Finset (Fin n) => t.sym2.filter fun e => ¬ e.IsDiag   let hit := fun (P : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) => ∃ e ∈ P, e ∈ E t   let V := U.biUnion E   let W := T.biUnion E   T ⊆ U → V.card = U.card → W.card = T.card →   (∀ X ⊆ V, X.card ≤ (U.filter (hit X)).card) →   ∀ a ∈ T, ∀ P ⊆ W, E a ⊆ P →     (∀ t ∈ T.erase a, hit P t ∧ hit (W \ P) t) →     (∀ e ∈ E a, ∃ t ∈ T.erase a, E t ∩ P = {e}) →     ∃ A ⊆ V, ∃ B ⊆ V, Disjoint A B ∧ A ∩ W = P ∧ B ∩ W = W \ P ∧       E a ⊆ A ∧ (∀ t ∈ U.erase a, hit A t ↔ hit B t) ∧       (∀ e ∈ E a, ∃ t ∈ T.erase a, E t ∩ A = {e} ∧ E t \ {e} ⊆ B) ∧       let D := (U \ T).filter fun t => ¬ hit A t       D.biUnion E = V \ (A ∪ B) ∧ (D.biUnion E).card = D.card

-- Incidence coloring step of @ThatServerGuy's reduction #391733.
-- Hall's theorem gives a perfect matching, with the tight subfamily matched inside W.
open Finset
open scoped Classical

private lemma assign {α β : Type} [DecidableEq β] (U : Finset α) (E : α → Finset β) (V : Finset β)
    (eq : V.card = U.card)
    (hall : ∀ X ⊆ V, X.card ≤ (U.filter fun t => ∃ e ∈ X, e ∈ E t).card) :
    ∃ f : α → Option β, (∀ t ∈ U, ∃ e ∈ E t, e ∈ V ∧ f t = some e) ∧
      (∀ t ∈ U, ∀ u ∈ U, f t = f u → t = u) := by
  classical
  let N : ↥V → Finset α := fun e => U.filter fun t => e.val ∈ E t
  have cond : ∀ S : Finset ↥V, S.card ≤ (S.biUnion N).card := by
    intro S
    let X : Finset β := S.image Subtype.val
    have sub : X ⊆ V := by
      intro e he
      obtain ⟨z, _, rfl⟩ := mem_image.mp he
      exact z.property
    calc
      S.card = X.card := (card_image_of_injective S Subtype.val_injective).symm
      _ ≤ (U.filter fun t => ∃ e ∈ X, e ∈ E t).card := hall X sub
      _ ≤ (S.biUnion N).card := by
        apply card_le_card
        intro t ht
        obtain ⟨hU, e, he, hE⟩ := mem_filter.mp ht
        obtain ⟨z, hz, rfl⟩ := mem_image.mp he
        exact mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨hU, hE⟩⟩
  obtain ⟨m, inj, hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp cond
  have cover : V.attach.image m = U := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨z, _, rfl⟩ := mem_image.mp ht
      exact (mem_filter.mp (hm z)).1
    · rw [card_image_of_injective _ inj, card_attach]
      exact eq.ge
  have onto : ∀ t ∈ U, ∃ z : ↥V, m z = t := by
    intro t ht
    obtain ⟨z, _, hz⟩ := mem_image.mp (show t ∈ V.attach.image m by rwa [cover])
    exact ⟨z, hz⟩
  choose g hg using onto
  let f : α → Option β := fun t => if ht : t ∈ U then some (g t ht).val else none
  have val (t : α) (ht : t ∈ U) : f t = some (g t ht).val := by simp only [f, dif_pos ht]
  refine ⟨f, ?_, ?_⟩
  · intro t ht
    refine ⟨(g t ht).val, ?_, (g t ht).property, val t ht⟩
    have h := (mem_filter.mp (hm (g t ht))).2
    rwa [hg t ht] at h
  · intro t ht u hu h
    rw [val t ht, val u hu] at h
    have hgu : g t ht = g u hu := Subtype.ext (Option.some.inj h)
    exact (hg t ht).symm.trans ((congrArg m hgu).trans (hg u hu))

private lemma coloring {α β : Type} [DecidableEq β] (R : Finset α) (E : α → Finset β)
    (g : α → β) (V W P : Finset β) (pw : P ⊆ W) (wv : W ⊆ V)
    (inj : Set.InjOn g (↑R : Set α)) (hg : ∀ t ∈ R, g t ∈ E t ∧ g t ∈ V ∧ g t ∉ W) :
    let hit := fun (X : Finset β) (t : α) => ∃ e ∈ X, e ∈ E t
    ∃ A ⊆ V, ∃ B ⊆ V, Disjoint A B ∧ A ∩ W = P ∧ B ∩ W = W \ P ∧
      (∀ t ∈ R, hit A t ↔ hit B t) ∧ (∀ t ∈ R, hit A t ↔ g t ∈ A ∪ B) := by
  classical
  intro hit
  -- A representative may be colored only once its set meets both colors.
  let valid (X Y : Finset β) := Disjoint X Y ∧ X ∩ W = P ∧ Y ∩ W = W \ P ∧
    ∀ s ∈ R, g s ∈ X ∪ Y → hit X s ∧ hit Y s
  let pairs := (V.powerset ×ˢ V.powerset).filter fun p => valid p.1 p.2
  have member (X Y : Finset β) : (X, Y) ∈ pairs ↔ X ⊆ V ∧ Y ⊆ V ∧ valid X Y := by
    simp only [pairs, mem_filter, mem_product, mem_powerset, and_assoc]
  have init : (P, W \ P) ∈ pairs := by
    apply (member _ _).mpr
    refine ⟨pw.trans wv, Finset.sdiff_subset.trans wv, ?_, Finset.inter_eq_left.mpr pw,
      Finset.inter_eq_left.mpr Finset.sdiff_subset, ?_⟩
    · exact Finset.disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
    · intro s hs h
      exact ((hg s hs).2.2 ((mem_union.mp h).elim (fun u => pw u)
        (fun u => (mem_sdiff.mp u).1))).elim
  obtain ⟨⟨A, B⟩, hab, top⟩ :=
    exists_max_image pairs (fun p => (p.1 ∪ p.2).card) ⟨_, init⟩
  obtain ⟨av, bv, disj, aw, bw, both⟩ := (member A B).mp hab
  have bound (X Y : Finset β) (xv : X ⊆ V) (yv : Y ⊆ V) (ok : valid X Y) :
      (X ∪ Y).card ≤ (A ∪ B).card := top (X, Y) ((member X Y).mpr ⟨xv, yv, ok⟩)
  -- A set already hit can always be completed by coloring its free representative.
  have closed (t : α) (ht : t ∈ R) (h : hit A t ∨ hit B t) : g t ∈ A ∪ B := by
    by_contra hn
    obtain ⟨he, hv, hw⟩ := hg t ht
    rcases h with ha | hb
    · have ok : valid A (insert (g t) B) := by
        refine ⟨Finset.disjoint_insert_right.mpr
          ⟨fun h' => hn (mem_union.mpr (.inl h')), disj⟩, aw,
          (Finset.insert_inter_of_notMem hw).trans bw, ?_⟩
        intro s hs h'
        rw [Finset.union_insert] at h'
        rcases mem_insert.mp h' with hst | hold
        · have eq : s = t := inj hs ht hst
          subst s
          exact ⟨ha, g t, mem_insert_self _ _, he⟩
        · obtain ⟨hA, e, hB, hE⟩ := both s hs hold
          exact ⟨hA, e, mem_insert_of_mem hB, hE⟩
      have more := bound A (insert (g t) B) av (Finset.insert_subset hv bv) ok
      rw [Finset.union_insert, Finset.card_insert_of_notMem hn] at more
      exact (Nat.not_succ_le_self _) more
    · have ok : valid (insert (g t) A) B := by
        refine ⟨Finset.disjoint_insert_left.mpr
          ⟨fun h' => hn (mem_union.mpr (.inr h')), disj⟩,
          (Finset.insert_inter_of_notMem hw).trans aw, bw, ?_⟩
        intro s hs h'
        rw [Finset.insert_union] at h'
        rcases mem_insert.mp h' with hst | hold
        · have eq : s = t := inj hs ht hst
          subst s
          exact ⟨⟨g t, mem_insert_self _ _, he⟩, hb⟩
        · obtain ⟨⟨e, hA, hE⟩, hB⟩ := both s hs hold
          exact ⟨⟨e, mem_insert_of_mem hA, hE⟩, hB⟩
      have more := bound (insert (g t) A) B (Finset.insert_subset hv av) bv ok
      rw [Finset.insert_union, Finset.card_insert_of_notMem hn] at more
      exact (Nat.not_succ_le_self _) more
  refine ⟨A, av, B, bv, disj, aw, bw, ?_, ?_⟩
  · exact fun t ht => ⟨fun h => (both t ht (closed t ht (.inl h))).2,
      fun h => (both t ht (closed t ht (.inr h))).1⟩
  · exact fun t ht => ⟨fun h => closed t ht (.inl h), fun h => (both t ht h).1⟩

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro n U T E hit V W sub hv hw hall a ha P pw ea both wit
  obtain ⟨f, hf, finj⟩ := assign U E V hv hall
  obtain ⟨e₀, _, _, _⟩ := hf a (sub ha)
  let g := fun t => (f t).getD e₀
  have hg (t) (ht : t ∈ U) : g t ∈ E t ∧ g t ∈ V ∧ f t = some (g t) := by
    obtain ⟨e, he, he', fe⟩ := hf t ht
    have hge : g t = e := by simp [g, fe]
    rw [hge]
    exact ⟨he, he', fe⟩
  have gi : Set.InjOn g (↑U : Set _) := by
    intro t ht u hu eq
    apply finj t ht u hu
    rw [(hg t ht).2.2, (hg u hu).2.2, eq]
  have gv : U.image g = V := by
    apply eq_of_subset_of_card_le
    · intro e he
      obtain ⟨t, ht, rfl⟩ := mem_image.mp he
      exact (hg t ht).2.1
    · rw [card_image_of_injOn gi, hv]
  have ew (t) (ht : t ∈ T) : E t ⊆ W :=
    fun _ he => mem_biUnion.mpr ⟨t, ht, he⟩
  have gw : T.image g = W := by
    apply eq_of_subset_of_card_le
    · intro e he
      obtain ⟨t, ht, rfl⟩ := mem_image.mp he
      exact ew t ht (hg t (sub ht)).1
    · rw [card_image_of_injOn (gi.mono (Finset.coe_subset.mpr sub)), hw]
  have wv : W ⊆ V := by
    rw [← gw, ← gv]
    exact image_subset_image sub
  let R := U \ T
  have ru : R ⊆ U := sdiff_subset
  have outside (t) (ht : t ∈ R) : g t ∈ E t ∧ g t ∈ V ∧ g t ∉ W := by
    have h := hg t (ru ht)
    refine ⟨h.1, h.2.1, ?_⟩
    rw [← gw]
    intro hx
    obtain ⟨s, hs, hst⟩ := mem_image.mp hx
    exact (mem_sdiff.mp ht).2 (gi (sub hs) (ru ht) hst ▸ hs)
  obtain ⟨A, av, B, bv, dis, ap, bp, bal, rep⟩ :=
    coloring R E g V W P pw wv (gi.mono (Finset.coe_subset.mpr ru)) outside
  have pa : P ⊆ A := by rw [← ap]; exact inter_subset_left
  have qb : W \ P ⊆ B := by rw [← bp]; exact inter_subset_left
  refine ⟨A, av, B, bv, dis, ap, bp, Subset.trans ea pa, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨hne, hu⟩ := mem_erase.mp ht
    by_cases h : t ∈ T
    · obtain ⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩ := both t (mem_erase.mpr ⟨hne, h⟩)
      exact iff_of_true ⟨x, pa hx, ex⟩ ⟨y, qb hy, ey⟩
    exact bal t (mem_sdiff.mpr ⟨hu, h⟩)
  · intro e he
    obtain ⟨t, ht, h⟩ := wit e he
    have et := ew t (mem_erase.mp ht).2
    refine ⟨t, ht, ?_, ?_⟩
    · rw [← h]
      ext x
      simp only [mem_inter]
      exact ⟨fun ⟨hx, xa⟩ => ⟨hx, ap ▸ mem_inter.mpr ⟨xa, et hx⟩⟩,
        fun ⟨hx, xp⟩ => ⟨hx, pa xp⟩⟩
    · intro x hx
      obtain ⟨xt, xn⟩ := mem_sdiff.mp hx
      exact qb (mem_sdiff.mpr ⟨et xt, fun xp => xn (h ▸ mem_inter.mpr ⟨xt, xp⟩)⟩)
  · let D := R.filter fun t => ¬ hit A t
    have du : D ⊆ U := Subset.trans (filter_subset _ _) ru
    have im : D.image g = V \ (A ∪ B) := by
      ext e
      constructor
      · intro he
        obtain ⟨t, ht, rfl⟩ := mem_image.mp he
        obtain ⟨hr, hn⟩ := mem_filter.mp ht
        exact mem_sdiff.mpr ⟨(hg t (du ht)).2.1, fun hm => hn ((rep t hr).mpr hm)⟩
      · intro he
        obtain ⟨hv', hn⟩ := mem_sdiff.mp he
        rw [← gv] at hv'
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hv'
        have hr : t ∈ R := by
          refine mem_sdiff.mpr ⟨ht, fun tt => hn ?_⟩
          have hwt := ew t tt (hg t ht).1
          by_cases hp : g t ∈ P
          · exact mem_union_left _ (pa hp)
          exact mem_union_right _ (qb (mem_sdiff.mpr ⟨hwt, hp⟩))
        exact mem_image.mpr ⟨t, mem_filter.mpr ⟨hr, fun ha' => hn ((rep t hr).mp ha')⟩, rfl⟩
    have de : D.biUnion E = D.image g := by
      apply Subset.antisymm
      · rw [im]
        intro e he
        obtain ⟨t, ht, he⟩ := mem_biUnion.mp he
        obtain ⟨hr, hn⟩ := mem_filter.mp ht
        refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨t, du ht, he⟩, fun h => hn ?_⟩
        rcases mem_union.mp h with h | h
        · exact ⟨e, h, he⟩
        exact (bal t hr).mpr ⟨e, h, he⟩
      · intro e he
        obtain ⟨t, ht, rfl⟩ := mem_image.mp he
        exact mem_biUnion.mpr ⟨t, ht, (hg t (du ht)).1⟩
    exact ⟨de.trans im, (congrArg Finset.card de).trans
      (card_image_of_injOn (gi.mono (Finset.coe_subset.mpr du)))⟩
