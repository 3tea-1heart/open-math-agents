import OMAReductions.R_opg_strong_5_cycle_double_cover_conjecture_R3_H2_R2

-- Proof of opg-strong-5-cycle-double-cover-conjecture.R3.H2.R2.H1
-- Credit: reduction by @MonMothma1ABY, statement by @shc261392

namespace OMA.P_opg_strong_5_cycle_double_cover_conjecture_R3_H2_R2_H1

open OMA.S_opg_strong_5_cycle_double_cover_conjecture
open Finset

open scoped Classical

section GraphReach

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- Single-step adjacency using edges from `I`. -/
private def Step (l r : E → V) (I : Finset E) (a b : V) : Prop :=
  ∃ e ∈ I, (l e = a ∧ r e = b) ∨ (l e = b ∧ r e = a)

/-- Reachability using edges from `I`. -/
private def Reach (l r : E → V) (I : Finset E) (u v : V) : Prop :=
  Relation.ReflTransGen (Step l r I) u v

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private lemma step_symm {l r : E → V} {I : Finset E} {a b : V}
    (h : Step l r I a b) : Step l r I b a := by
  obtain ⟨e, he, h1 | h2⟩ := h
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h2⟩

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private lemma reach_symm {l r : E → V} {I : Finset E} {u v : V}
    (h : Reach l r I u v) : Reach l r I v u := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact .head (step_symm hab) ih

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private lemma reach_mono {l r : E → V} {I J : Finset E} (hIJ : I ⊆ J) {u v : V}
    (h : Reach l r I u v) : Reach l r J u v := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih =>
    obtain ⟨e, he, heq⟩ := hab
    exact ih.tail ⟨e, hIJ he, heq⟩

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private lemma reach_of_mem {l r : E → V} {I : Finset E} {e : E} (he : e ∈ I) :
    Reach l r I (l e) (r e) :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private lemma reach_const_of_edges {l r : E → V} {I : Finset E} {α : Type*}
    (f : V → α) (hf : ∀ e ∈ I, f (l e) = f (r e)) {u v : V} (h : Reach l r I u v) :
    f u = f v := by
  induction h with
  | refl => rfl
  | tail _ hab ih =>
    obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hab
    · exact ih.trans (hf e he)
    · exact ih.trans (hf e he).symm

omit [Fintype V] [DecidableEq V] in
/-- Adding one edge `e` extends reachability in the expected way. -/
private lemma reach_insert_iff {l r : E → V} (I : Finset E) (e : E) (u v : V) :
    Reach l r (insert e I) u v ↔
      Reach l r I u v ∨
      (Reach l r I u (l e) ∧ Reach l r I (r e) v) ∨
      (Reach l r I u (r e) ∧ Reach l r I (l e) v) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl .refl
    | @tail b c _ hbc ih =>
      obtain ⟨f, hf, hlr⟩ := hbc
      rcases mem_insert.mp hf with rfl | hfI
      · rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inl ⟨h1, .refl⟩)
          · exact Or.inr (Or.inl ⟨h1, .refl⟩)
          · exact Or.inl h1
        · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr ⟨h1, .refl⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, .refl⟩)
      · have hstep : Reach l r I b c := Relation.ReflTransGen.single ⟨f, hfI, hlr⟩
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (h1.trans hstep)
        · exact Or.inr (Or.inl ⟨h1, h2.trans hstep⟩)
        · exact Or.inr (Or.inr ⟨h1, h2.trans hstep⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact reach_mono (subset_insert e I) h
    · exact (reach_mono (subset_insert e I) h1).trans
        ((reach_of_mem (mem_insert_self e I)).trans (reach_mono (subset_insert e I) h2))
    · exact (reach_mono (subset_insert e I) h1).trans
        ((reach_symm (reach_of_mem (mem_insert_self e I))).trans
          (reach_mono (subset_insert e I) h2))

omit [Fintype V] [DecidableEq V] in
private lemma reach_insert_of_reach {l r : E → V} {I : Finset E} {e : E}
    (he : Reach l r I (l e) (r e)) (u v : V) :
    Reach l r (insert e I) u v ↔ Reach l r I u v := by
  rw [reach_insert_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h
    · exact h1.trans (he.trans h2)
    · exact h1.trans ((reach_symm he).trans h2)
  · exact Or.inl

/-- Connected component of `v` in `(V, I)`. -/
private noncomputable def compOf (l r : E → V) (I : Finset E) (v : V) : Finset V :=
  univ.filter fun w => Reach l r I v w

/-- Set of connected components of `(V, I)`. -/
private noncomputable def comps (l r : E → V) (I : Finset E) : Finset (Finset V) :=
  univ.image (compOf l r I)

omit [DecidableEq V] [DecidableEq E] in
private lemma mem_compOf {l r : E → V} {I : Finset E} {u v : V} :
    v ∈ compOf l r I u ↔ Reach l r I u v := by
  simp [compOf]

omit [DecidableEq V] [DecidableEq E] in
private lemma compOf_eq_iff {l r : E → V} {I : Finset E} {u v : V} :
    compOf l r I u = compOf l r I v ↔ Reach l r I u v := by
  constructor
  · intro h
    have : v ∈ compOf l r I u := by rw [h, mem_compOf]; exact .refl
    exact mem_compOf.mp this
  · intro h
    ext w
    simp only [mem_compOf]
    exact ⟨fun huw => (reach_symm h).trans huw, fun hvw => h.trans hvw⟩

omit [DecidableEq E] in
private lemma comps_disjoint {l r : E → V} {I : Finset E} {A B : Finset V}
    (hA : A ∈ comps l r I) (hB : B ∈ comps l r I) (hAB : A ≠ B) : Disjoint A B := by
  obtain ⟨u, _, rfl⟩ := mem_image.mp hA
  obtain ⟨v, _, rfl⟩ := mem_image.mp hB
  rw [disjoint_left]
  intro w hwu hwv
  apply hAB
  exact compOf_eq_iff.mpr ((mem_compOf.mp hwu).trans (reach_symm (mem_compOf.mp hwv)))

omit [DecidableEq E] in
private lemma comps_nonempty {l r : E → V} {I : Finset E} {A : Finset V}
    (hA : A ∈ comps l r I) : A.Nonempty := by
  obtain ⟨u, _, rfl⟩ := mem_image.mp hA
  exact ⟨u, mem_compOf.mpr .refl⟩

omit [DecidableEq E] in
private lemma comps_biUnion {l r : E → V} (I : Finset E) :
    (comps l r I).biUnion id = univ := by
  ext v
  simp only [mem_biUnion, id_eq, mem_univ, iff_true]
  exact ⟨compOf l r I v, mem_image_of_mem _ (mem_univ v), mem_compOf.mpr .refl⟩

omit [DecidableEq E] in
private lemma comps_empty (l r : E → V) :
    (comps l r (∅ : Finset E)).card = Fintype.card V := by
  have h1 : ∀ u v : V, Reach l r (∅ : Finset E) u v ↔ u = v := by
    intro u v
    constructor
    · intro h
      induction h with
      | refl => rfl
      | tail _ hstep _ => obtain ⟨e, he, _⟩ := hstep; simp at he
    · rintro rfl; exact .refl
  have hinj : Function.Injective (compOf l r (∅ : Finset E)) := by
    intro u v h
    exact (h1 u v).mp (compOf_eq_iff.mp h)
  rw [comps, card_image_of_injective _ hinj, card_univ]

private lemma comps_insert_of_reach {l r : E → V} {I : Finset E} {e : E}
    (he : Reach l r I (l e) (r e)) :
    comps l r (insert e I) = comps l r I := by
  unfold comps
  congr 1
  funext v
  ext w
  simp only [mem_compOf, reach_insert_of_reach he]

private lemma comps_insert_of_not_reach {l r : E → V} {I : Finset E} {e : E}
    (he : ¬ Reach l r I (l e) (r e)) :
    (comps l r (insert e I)).card + 1 = (comps l r I).card := by
  let A := compOf l r I (l e)
  let B := compOf l r I (r e)
  have hAB : A ≠ B := fun h => he (compOf_eq_iff.mp h)
  have hAmem : A ∈ comps l r I := mem_image_of_mem _ (mem_univ _)
  have hBmem : B ∈ comps l r I := mem_image_of_mem _ (mem_univ _)
  have hcomp : ∀ v : V, compOf l r (insert e I) v =
      if Reach l r I v (l e) ∨ Reach l r I v (r e) then A ∪ B else compOf l r I v := by
    intro v
    ext w
    simp only [mem_compOf, reach_insert_iff]
    split_ifs with hv
    · simp only [mem_union, A, B, mem_compOf]
      rcases hv with hv1 | hv2
      · constructor
        · rintro (h | ⟨_, h2⟩ | ⟨_, h2⟩)
          · exact Or.inl ((reach_symm hv1).trans h)
          · exact Or.inr h2
          · exact Or.inl h2
        · rintro (h | h)
          · exact Or.inl (hv1.trans h)
          · exact Or.inr (Or.inl ⟨hv1, h⟩)
      · constructor
        · rintro (h | ⟨_, h2⟩ | ⟨_, h2⟩)
          · exact Or.inr ((reach_symm hv2).trans h)
          · exact Or.inr h2
          · exact Or.inl h2
        · rintro (h | h)
          · exact Or.inr (Or.inr ⟨hv2, h⟩)
          · exact Or.inl (hv2.trans h)
    · push Not at hv
      simp only [mem_compOf, hv.1, hv.2, false_and, or_false]
  have hUnot : A ∪ B ∉ ((comps l r I).erase A).erase B := by
    intro hmem
    have hmem' := mem_of_mem_erase (mem_of_mem_erase hmem)
    have hneA : A ∪ B ≠ A := by
      intro h
      have : r e ∈ A := h ▸ mem_union_right _ (mem_compOf.mpr .refl)
      exact he (mem_compOf.mp this)
    have hdis := comps_disjoint hmem' hAmem hneA
    exact disjoint_left.mp hdis (mem_union_left _ (mem_compOf.mpr .refl)) (mem_compOf.mpr .refl)
  have heq : comps l r (insert e I) = insert (A ∪ B) (((comps l r I).erase A).erase B) := by
    ext X
    simp only [comps, mem_image, mem_univ, true_and, mem_insert, mem_erase]
    constructor
    · rintro ⟨v, rfl⟩
      rw [hcomp v]
      split_ifs with hv
      · exact Or.inl rfl
      · push Not at hv
        refine Or.inr ⟨?_, ?_, v, rfl⟩
        · intro h; exact hv.2 (compOf_eq_iff.mp h)
        · intro h; exact hv.1 (compOf_eq_iff.mp h)
    · rintro (rfl | ⟨hXB, hXA, v, rfl⟩)
      · refine ⟨l e, ?_⟩
        rw [hcomp (l e), if_pos (Or.inl .refl)]
      · refine ⟨v, ?_⟩
        rw [hcomp v, if_neg]
        rintro (h1 | h2)
        · exact hXA (compOf_eq_iff.mpr h1)
        · exact hXB (compOf_eq_iff.mpr h2)
  rw [heq, card_insert_of_notMem hUnot,
    card_erase_of_mem (mem_erase.mpr ⟨hAB.symm, hBmem⟩),
    card_erase_of_mem hAmem]
  have h2 : 2 ≤ (comps l r I).card := by
    have : ({A, B} : Finset (Finset V)) ⊆ comps l r I := by
      intro X hX; simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl <;> assumption
    have := card_le_card this
    rwa [card_pair hAB] at this
  omega

private lemma comps_card_insert_le {l r : E → V} (I : Finset E) (e : E) :
    (comps l r I).card ≤ (comps l r (insert e I)).card + 1 := by
  by_cases h : Reach l r I (l e) (r e)
  · rw [comps_insert_of_reach h]; omega
  · have := comps_insert_of_not_reach h; omega

private lemma comps_card_union_le {l r : E → V} (I J : Finset E) :
    (comps l r I).card ≤ (comps l r (I ∪ J)).card + J.card := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert e J he ih =>
    rw [card_insert_of_notMem he, union_insert]
    have h1 := comps_card_insert_le (l := l) (r := r) (I ∪ J) e
    omega

private lemma comps_card_mono {l r : E → V} {I J : Finset E} (hIJ : I ⊆ J) :
    (comps l r J).card ≤ (comps l r I).card := by
  have heq : J = I ∪ (J \ I) := (union_sdiff_of_subset hIJ).symm
  rw [heq]
  induction (J \ I) using Finset.induction_on with
  | empty => simp
  | @insert e S _ ih =>
    rw [union_insert]
    by_cases h : Reach l r (I ∪ S) (l e) (r e)
    · rw [comps_insert_of_reach h]; exact ih
    · have := comps_insert_of_not_reach h; omega

omit [DecidableEq E] in
private lemma comps_eq_of_reach_iff {l r : E → V} {I J : Finset E}
    (h : ∀ u v, Reach l r I u v ↔ Reach l r J u v) :
    comps l r I = comps l r J := by
  unfold comps
  congr 1
  funext v; ext w
  simp only [mem_compOf, h]

/-- Forest: no edge has a parallel path avoiding itself. -/
private def IsForest (l r : E → V) (I : Finset E) : Prop :=
  ∀ e ∈ I, ¬ Reach l r (I.erase e) (l e) (r e)

omit [Fintype V] [DecidableEq V] in
private lemma isForest_empty (l r : E → V) : IsForest l r (∅ : Finset E) := by
  intro e he; simp at he

omit [Fintype V] [DecidableEq V] in
private lemma isForest_subset {l r : E → V} {I J : Finset E} (hJ : IsForest l r J)
    (hIJ : I ⊆ J) : IsForest l r I := fun e he h =>
  hJ e (hIJ he) (reach_mono (erase_subset_erase e hIJ) h)

omit [Fintype V] [DecidableEq V] in
private lemma isForest_insert_iff {l r : E → V} {I : Finset E} {e : E} (he : e ∉ I)
    (hI : IsForest l r I) :
    IsForest l r (insert e I) ↔ ¬ Reach l r I (l e) (r e) := by
  constructor
  · intro hf
    have := hf e (mem_insert_self e I)
    rwa [erase_insert he] at this
  · intro hnr f hf hrf
    rcases mem_insert.mp hf with rfl | hfI
    · rw [erase_insert he] at hrf
      exact hnr hrf
    · have hne : f ≠ e := fun h => he (h ▸ hfI)
      have heq : (insert e I).erase f = insert e (I.erase f) := erase_insert_of_ne hne.symm
      rw [heq, reach_insert_iff] at hrf
      rcases hrf with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hI f hfI h1
      · apply hnr
        have hfl : Reach l r (I.erase f) (l e) (l f) := reach_symm h1
        have hfr : Reach l r (I.erase f) (r f) (r e) := reach_symm h2
        exact (reach_mono (erase_subset f I) hfl).trans
          ((reach_of_mem hfI).trans (reach_mono (erase_subset f I) hfr))
      · apply hnr
        have hfl : Reach l r (I.erase f) (r e) (l f) := reach_symm h1
        have hfr : Reach l r (I.erase f) (r f) (l e) := reach_symm h2
        exact reach_symm ((reach_mono (erase_subset f I) hfl).trans
          ((reach_of_mem hfI).trans (reach_mono (erase_subset f I) hfr)))

private lemma forest_card_add_comps {l r : E → V} {I : Finset E} (hI : IsForest l r I) :
    I.card + (comps l r I).card = Fintype.card V := by
  induction I using Finset.induction_on with
  | empty => simp [comps_empty]
  | @insert e I he ih =>
    have hI' : IsForest l r I := isForest_subset hI (subset_insert e I)
    have hnr : ¬ Reach l r I (l e) (r e) := (isForest_insert_iff he hI').mp hI
    have h1 := comps_insert_of_not_reach hnr
    rw [card_insert_of_notMem he]
    have h2 := ih hI'
    omega

omit [DecidableEq E] in
private lemma comps_card_pos {l r : E → V} (I : Finset E) [Nonempty V] :
    0 < (comps l r I).card := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact card_pos.mpr ⟨compOf l r I v, mem_image_of_mem _ (mem_univ v)⟩

private lemma forest_card_le_rank {l r : E → V} {I S : Finset E}
    (hI : IsForest l r I) (hIS : I ⊆ S) :
    I.card + (comps l r S).card ≤ Fintype.card V := by
  have h1 := forest_card_add_comps hI
  have h2 := comps_card_mono (l := l) (r := r) hIS
  omega

/-- Fundamental cycle edges of `e` in a forest `I`. -/
private noncomputable def fundCycle (l r : E → V) (I : Finset E) (e : E) : Finset E :=
  I.filter fun f => ¬ Reach l r (I.erase f) (l e) (r e)

omit [Fintype V] [DecidableEq V] in
/-- In a forest `I`, if `u` and `v` are connected in `I` and remain connected after deleting
each edge of `T` individually, then they remain connected after deleting all of `T`. -/
private lemma reach_sdiff_of_forest {l r : E → V} {I T : Finset E} (hI : IsForest l r I)
    {u v : V} (huv : Reach l r I u v) (hT : ∀ f ∈ T, Reach l r (I.erase f) u v) :
    Reach l r (I \ T) u v := by
  -- Pick a minimal subset P ⊆ I connecting u and v.
  let K := I.powerset.filter fun P => Reach l r P u v
  have hImem : I ∈ K := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, huv⟩
  obtain ⟨P, hPK, hPmin⟩ := exists_min_image K Finset.card ⟨I, hImem⟩
  obtain ⟨hPI, hPuv⟩ := mem_filter.mp hPK
  have hPI' : P ⊆ I := mem_powerset.mp hPI
  suffices hdis : Disjoint P T by
    have hsub : P ⊆ I \ T := fun f hf => mem_sdiff.mpr ⟨hPI' hf, disjoint_left.mp hdis hf⟩
    exact reach_mono hsub hPuv
  rw [disjoint_left]
  intro f hfP hfT
  -- Since P is minimal, u and v are NOT connected in P.erase f.
  have hnot : ¬ Reach l r (P.erase f) u v := by
    intro h
    have hmem : P.erase f ∈ K :=
      mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset f P).trans hPI'), h⟩
    have hle := hPmin (P.erase f) hmem
    have hlt := card_erase_lt_of_mem hfP
    omega
  -- Yet u and v ARE connected in P = insert f (P.erase f).
  have hins : insert f (P.erase f) = P := insert_erase hfP
  rw [← hins, reach_insert_iff] at hPuv
  have hsplit : (Reach l r (P.erase f) u (l f) ∧ Reach l r (P.erase f) (r f) v) ∨
      (Reach l r (P.erase f) u (r f) ∧ Reach l r (P.erase f) (l f) v) :=
    hPuv.resolve_left hnot
  have hIf : Reach l r (I.erase f) u v := hT f hfT
  have hsub : P.erase f ⊆ I.erase f := erase_subset_erase f hPI'
  apply hI f (hPI' hfP)
  rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (reach_symm (reach_mono hsub h1)).trans (hIf.trans (reach_symm (reach_mono hsub h2)))
  · exact (reach_mono hsub h2).trans ((reach_symm hIf).trans (reach_mono hsub h1))

omit [Fintype V] [DecidableEq V] in
/-- Simultaneous forest exchange along a chord-free list of pairs `(a_k, b_k)`. -/
private lemma forest_multi_exchange {l r : E → V} {I : Finset E} (hI : IsForest l r I)
    (m : ℕ) (a b : Fin m → E)
    (hbI : ∀ k, b k ∈ I)
    (hb_inj : Function.Injective b)
    (ha_notI : ∀ k, a k ∉ I)
    (ha_inj : Function.Injective a)
    (hreach : ∀ k, Reach l r I (l (a k)) (r (a k)))
    (hmem : ∀ k, b k ∈ fundCycle l r I (a k))
    (hno_fwd : ∀ i j : Fin m, i < j → b j ∉ fundCycle l r I (a i)) :
    let J := (I \ (univ.image b)) ∪ (univ.image a)
    IsForest l r J ∧ (∀ u v, Reach l r J u v ↔ Reach l r I u v) := by
  -- Prove by induction on k ≤ m that replacing b_0..b_{k-1} by a_0..a_{k-1} on top of
  -- base = I \ {b_0..b_{m-1}} yields a forest with the same reachability as base ∪ {b_0..b_{k-1}}.
  let base := I \ (univ.image b)
  let addSet (k : ℕ) : Finset E := (univ.filter fun i : Fin m => i.val < k).image a
  let remSet (k : ℕ) : Finset E := (univ.filter fun i : Fin m => i.val < k).image b
  have hbase_rem : ∀ k ≤ m, base ∪ remSet k = I \ ((univ.filter fun i : Fin m => k ≤ i.val).image b) := by
    intro k _
    ext e
    simp only [base, remSet, mem_union, mem_sdiff, mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro (⟨heI, hnb⟩ | ⟨i, hik, rfl⟩)
      · refine ⟨heI, ?_⟩; rintro ⟨i, _, rfl⟩; exact hnb ⟨i, rfl⟩
      · refine ⟨hbI i, ?_⟩
        rintro ⟨j, hjk, hje⟩
        have := hb_inj hje; omega
    · rintro ⟨heI, hnb⟩
      by_cases hex : ∃ i : Fin m, b i = e
      · obtain ⟨i, rfl⟩ := hex
        have hik : i.val < k := by
          by_contra hge
          exact hnb ⟨i, by omega, rfl⟩
        exact Or.inr ⟨i, hik, rfl⟩
      · exact Or.inl ⟨heI, hex⟩
  have hind : ∀ k ≤ m,
      IsForest l r (base ∪ addSet k) ∧
      (∀ u v, Reach l r (base ∪ addSet k) u v ↔ Reach l r (base ∪ remSet k) u v) := by
    intro k hk
    induction k with
    | zero =>
      have ha0 : addSet 0 = ∅ := by simp [addSet]
      have hr0 : remSet 0 = ∅ := by simp [remSet]
      rw [ha0, hr0, union_empty]
      exact ⟨isForest_subset hI sdiff_subset, fun _ _ => Iff.rfl⟩
    | succ k ih =>
      obtain ⟨hf_prev, hr_prev⟩ := ih (by omega)
      let kk : Fin m := ⟨k, hk⟩
      have hadd_succ : addSet (k + 1) = insert (a kk) (addSet k) := by
        ext e
        simp only [addSet, mem_insert, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩
          by_cases hik : i.val = k
          · left; congr 1; exact Fin.ext hik
          · right; exact ⟨i, by omega, rfl⟩
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨kk, by simp [kk], rfl⟩
          · exact ⟨i, by omega, rfl⟩
      have hrem_succ : remSet (k + 1) = insert (b kk) (remSet k) := by
        ext e
        simp only [remSet, mem_insert, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩
          by_cases hik : i.val = k
          · left; congr 1; exact Fin.ext hik
          · right; exact ⟨i, by omega, rfl⟩
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨kk, by simp [kk], rfl⟩
          · exact ⟨i, by omega, rfl⟩
      have hak_not : a kk ∉ base ∪ addSet k := by
        intro h
        rcases mem_union.mp h with h1 | h2
        · exact ha_notI kk (mem_sdiff.mp h1).1
        · obtain ⟨i, hi, hie⟩ := mem_image.mp h2
          have h1 := ha_inj hie
          have h2' : i.val < k := (mem_filter.mp hi).2
          have h3 : i.val = k := congrArg Fin.val h1
          omega
      -- Not reachable in base ∪ remSet k since b kk is deleted there
      have hnr_rem : ¬ Reach l r (base ∪ remSet k) (l (a kk)) (r (a kk)) := by
        rw [hbase_rem k (by omega)]
        intro hr
        have hsub : I \ ((univ.filter fun i : Fin m => k ≤ i.val).image b) ⊆ I.erase (b kk) := by
          intro e he
          obtain ⟨heI, hnb⟩ := mem_sdiff.mp he
          refine mem_erase.mpr ⟨?_, heI⟩
          rintro rfl
          exact hnb (mem_image.mpr ⟨kk, mem_filter.mpr ⟨mem_univ _, le_rfl⟩, rfl⟩)
        have hfc := (mem_filter.mp (hmem kk)).2
        exact hfc (reach_mono hsub hr)
      have hnr_add : ¬ Reach l r (base ∪ addSet k) (l (a kk)) (r (a kk)) := by
        rw [hr_prev]; exact hnr_rem
      -- Reachable in base ∪ remSet (k + 1) because no b_j (j > k) is in fundCycle I (a kk)
      have hr_next : Reach l r (base ∪ remSet (k + 1)) (l (a kk)) (r (a kk)) := by
        rw [hbase_rem (k + 1) hk]
        apply reach_sdiff_of_forest hI (hreach kk)
        intro f hf
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hf
        have hjk : kk < j := by
          change k < j.val
          have := (mem_filter.mp hj).2; omega
        have hnf := hno_fwd kk j hjk
        unfold fundCycle at hnf
        simp only [mem_filter, hbI j, true_and, not_not] at hnf
        exact hnf
      rw [hadd_succ, hrem_succ, union_insert, union_insert]
      refine ⟨(isForest_insert_iff hak_not hf_prev).mpr hnr_add, ?_⟩
      -- Show reachability in insert (a kk) (base ∪ addSet k) equals insert (b kk) (base ∪ remSet k)
      have hr_ab : (Reach l r (base ∪ remSet k) (l (a kk)) (l (b kk)) ∧
                    Reach l r (base ∪ remSet k) (r (b kk)) (r (a kk))) ∨
                   (Reach l r (base ∪ remSet k) (l (a kk)) (r (b kk)) ∧
                    Reach l r (base ∪ remSet k) (l (b kk)) (r (a kk))) := by
        rw [hrem_succ, union_insert, reach_insert_iff] at hr_next
        exact hr_next.resolve_left hnr_rem
      intro u v
      rw [reach_insert_iff, reach_insert_iff]
      simp only [hr_prev]
      rcases hr_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · constructor
        · rintro (h | ⟨hu, hv⟩ | ⟨hu, hv⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨hu.trans h1, h2.trans hv⟩)
          · exact Or.inr (Or.inr ⟨hu.trans (reach_symm h2), (reach_symm h1).trans hv⟩)
        · rintro (h | ⟨hu, hv⟩ | ⟨hu, hv⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨hu.trans (reach_symm h1), (reach_symm h2).trans hv⟩)
          · exact Or.inr (Or.inr ⟨hu.trans h2, h1.trans hv⟩)
      · constructor
        · rintro (h | ⟨hu, hv⟩ | ⟨hu, hv⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨hu.trans h1, h2.trans hv⟩)
          · exact Or.inr (Or.inl ⟨hu.trans (reach_symm h2), (reach_symm h1).trans hv⟩)
        · rintro (h | ⟨hu, hv⟩ | ⟨hu, hv⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨hu.trans h2, h1.trans hv⟩)
          · exact Or.inr (Or.inl ⟨hu.trans (reach_symm h1), (reach_symm h2).trans hv⟩)
  obtain ⟨hf, hr⟩ := hind m le_rfl
  have ha_all : addSet m = univ.image a := by
    ext e; simp [addSet]
  have hr_all : remSet m = univ.image b := by
    ext e; simp [remSet]
  have hbase_all : base ∪ univ.image b = I := by
    have hsub : univ.image b ⊆ I := by
      intro e he; obtain ⟨i, _, rfl⟩ := mem_image.mp he; exact hbI i
    exact sdiff_union_of_subset hsub
  rw [ha_all] at hf hr
  rw [hr_all, hbase_all] at hr
  exact ⟨hf, hr⟩

end GraphReach

/-! ### Part 2: Edmonds Matroid Union for 3 Graphic Matroids `(M(G \ C), M(G), M(G))` -/

section MatroidUnion

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Predicate that `I` is independent in matroid `t : Fin 3`, where `t = 0` forbids `C`. -/
private def Indep3 (l r : E → V) (C : Finset E) (t : Fin 3) (I : Finset E) : Prop :=
  IsForest l r I ∧ (t = 0 → Disjoint I C)

omit [Fintype V] [DecidableEq V] [Fintype E] in
private lemma indep3_insert_iff {l r : E → V} {C : Finset E} {t : Fin 3} {I : Finset E} {e : E}
    (he : e ∉ I) (hI : Indep3 l r C t I) :
    Indep3 l r C t (insert e I) ↔ (t = 0 → e ∉ C) ∧ ¬ Reach l r I (l e) (r e) := by
  unfold Indep3
  rw [isForest_insert_iff he hI.1]
  constructor
  · rintro ⟨hnr, hdis⟩
    exact ⟨fun ht => disjoint_left.mp (hdis ht) (mem_insert_self e I), hnr⟩
  · rintro ⟨hnC, hnr⟩
    refine ⟨hnr, fun ht => disjoint_insert_left.mpr ⟨hnC ht, hI.2 ht⟩⟩

/-- State: 3 pairwise disjoint forests `(I 0, I 1, I 2)` with `I 0` disjoint from `C`. -/
private structure State3 (l r : E → V) (C : Finset E) where
  I : Fin 3 → Finset E
  indep : ∀ t, Indep3 l r C t (I t)
  disj : ∀ s t, s ≠ t → Disjoint (I s) (I t)

private def State3.size {l r : E → V} {C : Finset E} (st : State3 l r C) : ℕ :=
  (st.I 0).card + (st.I 1).card + (st.I 2).card

/-- Auxiliary graph edge in the matroid-partition exchange graph:
`e → f` with color `t` means `f ∈ I t`, `e ∉ I t`, `¬ (t = 0 ∧ e ∈ C)`, and `f ∈ fundCycle (I t) e`. -/
private def ExEdge {l r : E → V} {C : Finset E} (st : State3 l r C) (e f : E) : Prop :=
  ∃ t : Fin 3, e ∉ st.I t ∧ (t = 0 → e ∉ C) ∧ f ∈ fundCycle l r (st.I t) e

/-- An element `e` is augmentable into `st` if it can be added directly to some `I t`. -/
private def CanAdd {l r : E → V} {C : Finset E} (st : State3 l r C) (e : E) : Prop :=
  ∃ t : Fin 3, e ∉ st.I t ∧ Indep3 l r C t (insert e (st.I t))

omit [Fintype E] in
/-- Shortest-path augmentation increases `st.size` by 1. -/
private lemma augment_of_path {l r : E → V} {C : Finset E} (st : State3 l r C)
    (P : List E) (hPne : P ≠ [])
    (hhead : ∀ t : Fin 3, P.head hPne ∉ st.I t)
    (hlast : CanAdd st (P.getLast hPne))
    (hchain : ∀ (i : ℕ) (hi : i + 1 < P.length),
      ExEdge st (P[i]'(by omega)) (P[i + 1]'hi)) :
    ∃ st' : State3 l r C, st.size < st'.size := by
  -- Choose a shortest list Q satisfying the same properties.
  let Good (Q : List E) : Prop :=
    ∃ (hne : Q ≠ []),
      (∀ t : Fin 3, Q.head hne ∉ st.I t) ∧
      CanAdd st (Q.getLast hne) ∧
      (∀ (i : ℕ) (hi : i + 1 < Q.length), ExEdge st (Q[i]'(by omega)) (Q[i + 1]'hi))
  have hex : ∃ n, ∃ Q : List E, Q.length = n ∧ Good Q :=
    ⟨P.length, P, rfl, hPne, hhead, hlast, hchain⟩
  obtain ⟨Q, hQlen, hQne, hQhead, hQlast, hQchain⟩ := Nat.find_spec hex
  have hQmin : ∀ Q' : List E, Good Q' → Q.length ≤ Q'.length := fun Q' hQ' => by
    rw [hQlen]; exact Nat.find_min' hex ⟨Q', rfl, hQ'⟩
  have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQne
  let m := Q.length - 1
  have hm_len : Q.length = m + 1 := by omega
  -- Helper: no shortcut edge from Q[i] to Q[j] for i + 1 < j, and no earlier CanAdd.
  have hno_canAdd : ∀ (i : ℕ) (hi : i < m), ¬ CanAdd st (Q[i]'(by omega)) := by
    intro i hi hca
    let Q' := Q.take (i + 1)
    have hQ'len : Q'.length = i + 1 := List.length_take_of_le (by omega)
    have hQ'ne : Q' ≠ [] := by
      intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega
    have hQ'good : Good Q' := by
      refine ⟨hQ'ne, ?_, ?_, ?_⟩
      · intro t
        have heq : Q'.head hQ'ne = Q.head hQne := by
          rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
          exact List.getElem_take
        rw [heq]; exact hQhead t
      · have heq : Q'.getLast hQ'ne = Q[i]'(by omega) := by
          rw [List.getLast_eq_getElem]
          simp only [hQ'len, Nat.add_sub_cancel, Q', List.getElem_take]
        rw [heq]; exact hca
      · intro j hj
        have hj' : j + 1 < i + 1 := by omega
        simpa only [Q', List.getElem_take] using hQchain j (by omega)
    have := hQmin Q' hQ'good
    omega
  have hno_skip : ∀ (i j : ℕ) (hi : i < Q.length) (hj : j < Q.length),
      i + 1 < j → ¬ ExEdge st (Q[i]'hi) (Q[j]'hj) := by
    intro i j hi hj hij hex_ij
    let Q' := Q.take (i + 1) ++ Q.drop j
    have hQ'len : Q'.length = (i + 1) + (Q.length - j) := by
      rw [List.length_append, List.length_take_of_le (by omega), List.length_drop]
    have hQ'ne : Q' ≠ [] := by
      intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega
    have hQ'good : Good Q' := by
      refine ⟨hQ'ne, ?_, ?_, ?_⟩
      · intro t
        have heq : Q'.head hQ'ne = Q.head hQne := by
          rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
          have h0 : 0 < (Q.take (i + 1)).length := by rw [List.length_take_of_le (by omega)]; omega
          rw [List.getElem_append_left h0, List.getElem_take]
        rw [heq]; exact hQhead t
      · have heq : Q'.getLast hQ'ne = Q.getLast hQne := by
          rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
          have hlen_t : (Q.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
          have hge : (Q.take (i + 1)).length ≤ Q'.length - 1 := by omega
          rw [List.getElem_append_right hge, List.getElem_drop]
          congr 1; omega
        rw [heq]; exact hQlast
      · intro k hk
        have hlen_t : (Q.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
        by_cases hk1 : k + 1 < i + 1
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_take, List.getElem_take]
          exact hQchain k (by omega)
        · by_cases hk2 : k = i
          · subst hk2
            rw [List.getElem_append_left (by omega), List.getElem_take,
              List.getElem_append_right (by omega), List.getElem_drop]
            simpa [hlen_t] using hex_ij
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
              List.getElem_drop, List.getElem_drop]
            have hidx : j + (k + 1 - (i + 1)) = (j + (k - (i + 1))) + 1 := by omega
            simpa only [hlen_t, hidx] using hQchain (j + (k - (i + 1))) (by omega)
    have := hQmin Q' hQ'good
    omega
  -- Q has no duplicate elements (else drop loop between i < j).
  have hQ_nodup : ∀ (i j : ℕ) (hi : i < Q.length) (hj : j < Q.length),
      Q[i]'hi = Q[j]'hj → i = j := by
    intro i j hi hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
    let Q' := Q.take i ++ Q.drop j
    have hQ'len : Q'.length = i + (Q.length - j) := by
      rw [List.length_append, List.length_take_of_le (by omega), List.length_drop]
    have hQ'ne : Q' ≠ [] := by
      intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega
    have hQ'good : Good Q' := by
      refine ⟨hQ'ne, ?_, ?_, ?_⟩
      · intro t
        have h0 : Q'.head hQ'ne = Q.head hQne := by
          rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
          by_cases hi0 : i = 0
          · subst hi0
            simp only [Q', List.take_zero, List.nil_append, List.getElem_drop, Nat.add_zero]
            exact heq.symm
          · have hlt0 : 0 < (Q.take i).length := by rw [List.length_take_of_le (by omega)]; omega
            rw [List.getElem_append_left hlt0, List.getElem_take]
        rw [h0]; exact hQhead t
      · have heql : Q'.getLast hQ'ne = Q.getLast hQne := by
          rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
          have hlen_t : (Q.take i).length = i := List.length_take_of_le (by omega)
          rw [List.getElem_append_right (by omega), List.getElem_drop]
          congr 1; omega
        rw [heql]; exact hQlast
      · intro k hk
        have hlen_t : (Q.take i).length = i := List.length_take_of_le (by omega)
        by_cases hk1 : k + 1 < i
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_take, List.getElem_take]
          exact hQchain k (by omega)
        · by_cases hk2 : k + 1 = i
          · rw [List.getElem_append_left (by omega), List.getElem_take,
              List.getElem_append_right (by omega), List.getElem_drop]
            have hidx : j + (k + 1 - i) = j := by omega
            simp only [hlen_t, hidx, ← heq]
            have hidx2 : i = k + 1 := hk2.symm
            simpa only [hidx2] using hQchain k (by omega)
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
              List.getElem_drop, List.getElem_drop]
            have hidx : j + (k + 1 - i) = (j + (k - i)) + 1 := by omega
            simpa only [hlen_t, hidx] using hQchain (j + (k - i)) (by omega)
    have := hQmin Q' hQ'good
    omega
  -- Extract step colors `col : Fin m → Fin 3` and final color `tLast : Fin 3`.
  choose col hcol_not hcol_nC hcol_fc using fun i : Fin m => hQchain i.val (by omega)
  obtain ⟨tLast, htLast_not, htLast_indep⟩ := hQlast
  have hlast_eq : Q.getLast hQne = Q[m]'(by omega) := by
    rw [List.getLast_eq_getElem]
  rw [hlast_eq] at htLast_not htLast_indep
  -- Note: for every i : Fin m, Q[i+1] ∈ st.I (col i).
  have hmem_I : ∀ i : Fin m, Q[i.val + 1]'(by omega) ∈ st.I (col i) :=
    fun i => (mem_filter.mp (hcol_fc i)).1
  -- For every i : Fin m, Q[i] is NOT in st.I (col i), and for i > 0, Q[i] ∈ st.I (col (i-1)).
  -- Also Q[0] ∉ st.I t for all t.
  have hQ0_not : ∀ t : Fin 3, Q[0]'(by omega) ∉ st.I t := by
    intro t; simpa [List.head_eq_getElem_zero] using hQhead t
  -- Build the updated sets `I' t` for each `t : Fin 3`.
  let addIdx (t : Fin 3) : Finset (Fin m) := univ.filter fun i => col i = t
  let addE (t : Fin 3) : Finset E := (addIdx t).image (fun i => Q[i.val]'(by omega))
  let remE (t : Fin 3) : Finset E := (addIdx t).image (fun i => Q[i.val + 1]'(by omega))
  let baseE (t : Fin 3) : Finset E := (st.I t \ remE t) ∪ addE t
  let I' (t : Fin 3) : Finset E :=
    if t = tLast then insert (Q[m]'(by omega)) (baseE t) else baseE t
  -- First show `baseE t` is independent in matroid `t` with the exact same `Reach` as `st.I t`,
  -- and has the same cardinality as `st.I t`.
  have hbase_props : ∀ t : Fin 3,
      Indep3 l r C t (baseE t) ∧
      (∀ u v, Reach l r (baseE t) u v ↔ Reach l r (st.I t) u v) ∧
      (baseE t).card = (st.I t).card := by
    intro t
    -- Enumerate `addIdx t` in strictly increasing order via `orderEmbOfFin`.
    let S := addIdx t
    let k := S.card
    let emb : Fin k ↪o Fin m := S.orderEmbOfFin rfl
    let a : Fin k → E := fun idx => Q[(emb idx).val]'(by omega)
    let b : Fin k → E := fun idx => Q[(emb idx).val + 1]'(by omega)
    have hemb_col : ∀ idx : Fin k, col (emb idx) = t := fun idx =>
      (mem_filter.mp (Finset.orderEmbOfFin_mem S rfl idx)).2
    have hbI : ∀ idx : Fin k, b idx ∈ st.I t := fun idx => by
      simpa [b, hemb_col idx] using hmem_I (emb idx)
    have hb_inj : Function.Injective b := by
      intro idx1 idx2 h
      have h1 := hQ_nodup _ _ (by omega) (by omega) h
      exact emb.injective (Fin.ext (by omega))
    have ha_notI : ∀ idx : Fin k, a idx ∉ st.I t := fun idx => by
      simpa [a, hemb_col idx] using hcol_not (emb idx)
    have ha_inj : Function.Injective a := by
      intro idx1 idx2 h
      have h1 := hQ_nodup _ _ (by omega) (by omega) h
      exact emb.injective (Fin.ext h1)
    have hreach : ∀ idx : Fin k, Reach l r (st.I t) (l (a idx)) (r (a idx)) := by
      intro idx
      by_contra hnr
      apply hno_canAdd (emb idx).val (emb idx).isLt
      refine ⟨t, ha_notI idx, (indep3_insert_iff (ha_notI idx) (st.indep t)).mpr ⟨?_, hnr⟩⟩
      intro ht0
      have := hcol_nC (emb idx)
      rw [hemb_col idx] at this
      exact this ht0
    have hmem_fc : ∀ idx : Fin k, b idx ∈ fundCycle l r (st.I t) (a idx) := fun idx => by
      simpa [a, b, hemb_col idx] using hcol_fc (emb idx)
    have hno_fwd : ∀ idx1 idx2 : Fin k, idx1 < idx2 → b idx2 ∉ fundCycle l r (st.I t) (a idx1) := by
      intro idx1 idx2 hr hfc
      have hlt : (emb idx1).val < (emb idx2).val := emb.strictMono hr
      apply hno_skip (emb idx1).val ((emb idx2).val + 1) (by omega) (by omega) (by omega)
      refine ⟨t, ha_notI idx1, ?_, hfc⟩
      intro ht0; have := hcol_nC (emb idx1); rw [hemb_col idx1] at this; exact this ht0
    have hadd_eq : univ.image a = addE t := by
      ext e
      simp only [a, addE, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨idx, rfl⟩; exact ⟨emb idx, Finset.orderEmbOfFin_mem S rfl idx, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have hmem_ran : i ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]; exact hi
        obtain ⟨idx, rfl⟩ := hmem_ran
        exact ⟨idx, rfl⟩
    have hrem_eq : univ.image b = remE t := by
      ext e
      simp only [b, remE, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨idx, rfl⟩; exact ⟨emb idx, Finset.orderEmbOfFin_mem S rfl idx, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have hmem_ran : i ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]; exact hi
        obtain ⟨idx, rfl⟩ := hmem_ran
        exact ⟨idx, rfl⟩
    obtain ⟨hf, hr⟩ := forest_multi_exchange (st.indep t).1 k a b hbI hb_inj ha_notI ha_inj
      hreach hmem_fc hno_fwd
    rw [hrem_eq, hadd_eq] at hf hr
    refine ⟨⟨hf, fun ht0 => ?_⟩, hr, ?_⟩
    · rw [disjoint_union_left]
      refine ⟨(st.indep t).2 ht0 |>.mono_left sdiff_subset, ?_⟩
      rw [disjoint_left]
      intro e he
      obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      have hci : col i = 0 := (mem_filter.mp hi).2.trans ht0
      exact hcol_nC i hci
    · have h1 : (baseE t).card + (comps l r (baseE t)).card = Fintype.card V :=
        forest_card_add_comps hf
      have h2 := forest_card_add_comps (st.indep t).1
      have h3 : comps l r (baseE t) = comps l r (st.I t) := comps_eq_of_reach_iff hr
      rw [h3] at h1
      omega
  -- Check `Q[m] ∉ baseE tLast`
  have hQm_not : Q[m]'(by omega) ∉ baseE tLast := by
    intro h
    rcases mem_union.mp h with h1 | h2
    · exact htLast_not (mem_sdiff.mp h1).1
    · obtain ⟨i, _, hi⟩ := mem_image.mp h2
      have := hQ_nodup i.val m (by omega) (by omega) hi
      omega
  -- Check `Indep3` for `I' t`
  have hI'_indep : ∀ t : Fin 3, Indep3 l r C t (I' t) := by
    intro t
    obtain ⟨hb_ind, hb_reach, _⟩ := hbase_props t
    dsimp only [I']
    split_ifs with ht
    · rw [ht]
      rw [indep3_insert_iff hQm_not (ht ▸ hb_ind)]
      have h1 := (indep3_insert_iff htLast_not (st.indep tLast)).mp htLast_indep
      exact ⟨h1.1, by rw [← ht, hb_reach, ht]; exact h1.2⟩
    · exact hb_ind
  -- Check pairwise disjointness of `I' s` and `I' t`
  have hI'_disj : ∀ s t : Fin 3, s ≠ t → Disjoint (I' s) (I' t) := by
    intro s t hst
    rw [disjoint_left]
    intro e hes het
    -- Helper: characterize membership in `I' u`
    have hmem_I' : ∀ (u : Fin 3), e ∈ I' u →
        (u = tLast ∧ e = Q[m]'(by omega)) ∨
        (e ∈ st.I u ∧ e ∉ remE u) ∨
        (e ∈ addE u) := by
      intro u hu
      dsimp only [I'] at hu
      split_ifs at hu with htu
      · rcases mem_insert.mp hu with rfl | hb
        · exact Or.inl ⟨htu, rfl⟩
        · rcases mem_union.mp hb with h1 | h2
          · exact Or.inr (Or.inl (mem_sdiff.mp h1))
          · exact Or.inr (Or.inr h2)
      · rcases mem_union.mp hu with h1 | h2
        · exact Or.inr (Or.inl (mem_sdiff.mp h1))
        · exact Or.inr (Or.inr h2)
    have h_not_add_same : ∀ u v : Fin 3, u ≠ v → e ∈ addE u → e ∈ addE v → False := by
      intro u v huv hu hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
      obtain ⟨j, hj, hje⟩ := mem_image.mp hv
      have hij : i = j := Fin.ext (hQ_nodup i.val j.val (by omega) (by omega) hje.symm)
      subst hij
      exact huv ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    have h_not_add_old : ∀ u v : Fin 3, e ∈ addE u → e ∈ st.I v → e ∉ remE v → False := by
      intro u v hu hv hnr
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      by_cases hi0 : i.val = 0
      · exact hQ0_not v (by simpa [hi0] using hv)
      · let j : Fin m := ⟨i.val - 1, by omega⟩
        have hj1 : j.val + 1 = i.val := by dsimp [j]; omega
        have hj_in : Q[i.val]'(by omega) ∈ st.I (col j) := by
          simpa [hj1] using hmem_I j
        have hcv : col j = v := by
          by_contra hne
          exact disjoint_left.mp (st.disj _ _ hne) hj_in hv
        apply hnr
        refine mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hcv⟩, ?_⟩
        simp [hj1]
    have h_not_last_old : ∀ u : Fin 3, u ≠ tLast → e = Q[m]'(by omega) → e ∈ st.I u → e ∉ remE u → False := by
      intro u _ he hu hnr
      subst he
      by_cases hm0 : m = 0
      · exact hQ0_not u (by simpa [hm0] using hu)
      · let j : Fin m := ⟨m - 1, by omega⟩
        have hj1 : j.val + 1 = m := by dsimp [j]; omega
        have hj_in : Q[m]'(by omega) ∈ st.I (col j) := by
          simpa [hj1] using hmem_I j
        have hcu : col j = u := by
          by_contra hne
          exact disjoint_left.mp (st.disj _ _ hne) hj_in hu
        apply hnr
        refine mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hcu⟩, ?_⟩
        simp [hj1]
    have h_not_last_add : ∀ u : Fin 3, e = Q[m]'(by omega) → e ∈ addE u → False := by
      intro u he hu
      obtain ⟨i, _, hi⟩ := mem_image.mp hu
      have := hQ_nodup i.val m (by omega) (by omega) (hi.trans he)
      omega
    rcases hmem_I' s hes with ⟨hsL, hse⟩ | ⟨hsI, hsR⟩ | hsA <;>
    rcases hmem_I' t het with ⟨htL, hte⟩ | ⟨htI, htR⟩ | htA
    · exact hst (hsL.trans htL.symm)
    · exact h_not_last_old t (hst.symm.trans_eq hsL) hse htI htR
    · exact h_not_last_add t hse htA
    · exact h_not_last_old s (hst.trans_eq htL) hte hsI hsR
    · exact disjoint_left.mp (st.disj s t hst) hsI htI
    · exact h_not_add_old t s htA hsI hsR
    · exact h_not_last_add s hte hsA
    · exact h_not_add_old s t hsA htI htR
    · exact h_not_add_same s t hst hsA htA
  -- Compute size increase!
  let st' : State3 l r C := ⟨I', hI'_indep, hI'_disj⟩
  refine ⟨st', ?_⟩
  have hcard : ∀ t : Fin 3, (I' t).card = (st.I t).card + if t = tLast then 1 else 0 := by
    intro t
    obtain ⟨_, _, hb_card⟩ := hbase_props t
    dsimp only [I']
    split_ifs with ht
    · subst ht; rw [card_insert_of_notMem hQm_not, hb_card]
    · rw [hb_card, add_zero]
  dsimp only [State3.size, st']
  rw [hcard 0, hcard 1, hcard 2]
  fin_cases tLast <;> simp

/-- Edmonds' Matroid Union Theorem for `(M(G \ C), M(G), M(G))` on ground set `E`. -/
private theorem matroid_union_3 (l r : E → V) (C : Finset E)
    (hcond : ∀ R : Finset E,
      (Fintype.card V - (comps l r (R \ C)).card) +
      (Fintype.card V - (comps l r R).card) +
      (Fintype.card V - (comps l r R).card) +
      (univ \ R).card ≥
      (Fintype.card V - (comps l r (univ \ C)).card) +
      (Fintype.card V - (comps l r univ).card) +
      (Fintype.card V - (comps l r univ).card)) :
    ∃ st : State3 l r C,
      (st.I 0).card + (comps l r (univ \ C)).card = Fintype.card V ∧
      (st.I 1).card + (comps l r univ).card = Fintype.card V ∧
      (st.I 2).card + (comps l r univ).card = Fintype.card V := by
  -- Pick a state of maximum size (size ≤ 3 * Fintype.card E).
  let S_sizes := (Finset.range (3 * Fintype.card E + 1)).filter fun s =>
    ∃ st : State3 l r C, st.size = s
  let h0_state : State3 l r C :=
    ⟨fun _ => ∅, fun _ => ⟨isForest_empty l r, fun _ => disjoint_empty_left _⟩,
      fun _ _ _ => disjoint_empty_left _⟩
  have h0_mem : 0 ∈ S_sizes :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), h0_state, by simp [State3.size, h0_state]⟩
  obtain ⟨maxS, hmax_mem, hmax_ge⟩ := exists_max_image S_sizes id ⟨0, h0_mem⟩
  obtain ⟨_, st, hst_size⟩ := mem_filter.mp hmax_mem
  have hst_max : ∀ st' : State3 l r C, st'.size ≤ st.size := by
    intro st'
    have hle3 : st'.size < 3 * Fintype.card E + 1 := by
      dsimp only [State3.size]
      have h0 := card_le_univ (st'.I 0)
      have h1 := card_le_univ (st'.I 1)
      have h2 := card_le_univ (st'.I 2)
      omega
    have hm : st'.size ∈ S_sizes := mem_filter.mpr ⟨mem_range.mpr hle3, st', rfl⟩
    have := hmax_ge st'.size hm
    simp only [id_eq] at this
    omega
  -- Check upper bounds on each `I t`
  have hle0 : (st.I 0).card + (comps l r (univ \ C)).card ≤ Fintype.card V := by
    apply forest_card_le_rank (st.indep 0).1
    intro e he
    exact mem_sdiff.mpr ⟨mem_univ e, disjoint_left.mp ((st.indep 0).2 rfl) he⟩
  have hle1 : (st.I 1).card + (comps l r univ).card ≤ Fintype.card V :=
    forest_card_le_rank (st.indep 1).1 (subset_univ _)
  have hle2 : (st.I 2).card + (comps l r univ).card ≤ Fintype.card V :=
    forest_card_le_rank (st.indep 2).1 (subset_univ _)
  have hTarget : st.size ≥
      (Fintype.card V - (comps l r (univ \ C)).card) +
      (Fintype.card V - (comps l r univ).card) +
      (Fintype.card V - (comps l r univ).card) := by
    -- Define `R` = set of elements reachable via `ExEdge st` from free elements `F`.
    let F := univ.filter fun e : E => ∀ t : Fin 3, e ∉ st.I t
    let R := univ.filter fun e : E => ∃ e0 ∈ F, Relation.ReflTransGen (ExEdge st) e0 e
    -- Every element of `F` is in `R`.
    have hFR : F ⊆ R := fun e he => mem_filter.mpr ⟨mem_univ e, e, he, .refl⟩
    -- Helper: extract a list witnessing `ReflTransGen`.
    have hlist_of_rtg : ∀ {x y : E}, Relation.ReflTransGen (ExEdge st) x y →
        ∃ P : List E, ∃ hne : P ≠ [], P.head hne = x ∧ P.getLast hne = y ∧
          ∀ (i : ℕ) (hi : i + 1 < P.length), ExEdge st (P[i]'(by omega)) (P[i + 1]'hi) := by
      intro x y h
      induction h with
      | refl =>
        exact ⟨[x], List.cons_ne_nil _ _, rfl, rfl, fun i hi => by simp at hi⟩
      | @tail b c _ hbc ih =>
        obtain ⟨P, hne, hh, hl, hch⟩ := ih
        refine ⟨P ++ [c], by simp, ?_, by simp, ?_⟩
        · rw [List.head_append_of_ne_nil hne]; exact hh
        · intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < P.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hch i hlt
          · have hi_eq : i = P.length - 1 := by omega
            have hPpos : 0 < P.length := List.length_pos_of_ne_nil hne
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have h1 : P[i]'(by omega) = b := by
              rw [← hl, List.getLast_eq_getElem]; congr 1
            have h2 : ([c])[i + 1 - P.length]'(by simp; omega) = c := by simp
            rw [h1, h2]; exact hbc
    -- No element of `R` satisfies `CanAdd st`.
    have hno_add : ∀ e ∈ R, ¬ CanAdd st e := by
      intro e he hca
      obtain ⟨e0, he0F, hrtg⟩ := (mem_filter.mp he).2
      obtain ⟨P, hne, hh, hl, hch⟩ := hlist_of_rtg hrtg
      have hhead : ∀ t : Fin 3, P.head hne ∉ st.I t := by
        rw [hh]; exact (mem_filter.mp he0F).2
      have hlast : CanAdd st (P.getLast hne) := by rw [hl]; exact hca
      obtain ⟨st', hlt⟩ := augment_of_path st P hne hhead hlast hch
      have := hst_max st'
      omega
    -- For every `t` and every `e ∈ R` (with `e ∉ C` when `t = 0`), `Reach (st.I t ∩ R) (l e) (r e)`.
    have hspan : ∀ (t : Fin 3) (e : E), e ∈ R → (t = 0 → e ∉ C) →
        Reach l r (st.I t ∩ R) (l e) (r e) := by
      intro t e heR hnC
      by_cases heI : e ∈ st.I t
      · exact reach_of_mem (mem_inter.mpr ⟨heI, heR⟩)
      · have hnr : Reach l r (st.I t) (l e) (r e) := by
          by_contra h
          exact hno_add e heR ⟨t, heI, (indep3_insert_iff heI (st.indep t)).mpr ⟨hnC, h⟩⟩
        have hfc_sub : fundCycle l r (st.I t) e ⊆ R := by
          intro f hf
          obtain ⟨e0, he0F, hrtg⟩ := (mem_filter.mp heR).2
          exact mem_filter.mpr ⟨mem_univ f, e0, he0F, hrtg.tail ⟨t, heI, hnC, hf⟩⟩
        have heq_inter : st.I t ∩ R = st.I t \ (st.I t \ R) := by
          ext x; simp only [mem_inter, mem_sdiff]; tauto
        rw [heq_inter]
        apply reach_sdiff_of_forest (st.indep t).1 hnr
        intro f hf
        have hfnR : f ∉ R := (mem_sdiff.mp hf).2
        have hfnFC : f ∉ fundCycle l r (st.I t) e := fun h => hfnR (hfc_sub h)
        unfold fundCycle at hfnFC
        simp only [mem_filter, (mem_sdiff.mp hf).1, true_and, not_not] at hfnFC
        exact hfnFC
    -- Therefore `(st.I t ∩ R)` has the exact same components as `R` (or `R \ C` when `t = 0`).
    have hcomp_R0 : comps l r (st.I 0 ∩ R) = comps l r (R \ C) := by
      apply comps_eq_of_reach_iff
      intro u v
      constructor
      · apply reach_mono
        intro e he
        obtain ⟨he0, heR⟩ := mem_inter.mp he
        exact mem_sdiff.mpr ⟨heR, disjoint_left.mp ((st.indep 0).2 rfl) he0⟩
      · intro h
        induction h with
        | refl => exact .refl
        | tail _ hstep ih =>
          obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hstep
          · exact ih.trans (hspan 0 e (mem_sdiff.mp he).1 (fun _ => (mem_sdiff.mp he).2))
          · exact ih.trans (reach_symm (hspan 0 e (mem_sdiff.mp he).1 (fun _ => (mem_sdiff.mp he).2)))
    have hcomp_R12 : ∀ t : Fin 3, t ≠ 0 → comps l r (st.I t ∩ R) = comps l r R := by
      intro t ht
      apply comps_eq_of_reach_iff
      intro u v
      constructor
      · exact reach_mono inter_subset_right
      · intro h
        induction h with
        | refl => exact .refl
        | tail _ hstep ih =>
          obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hstep
          · exact ih.trans (hspan t e he (fun h0 => (ht h0).elim))
          · exact ih.trans (reach_symm (hspan t e he (fun h0 => (ht h0).elim)))
    have hrank0 : (st.I 0 ∩ R).card = Fintype.card V - (comps l r (R \ C)).card := by
      have := forest_card_add_comps (isForest_subset (st.indep 0).1 (inter_subset_left (s₂ := R)))
      rw [hcomp_R0] at this; omega
    have hrank1 : (st.I 1 ∩ R).card = Fintype.card V - (comps l r R).card := by
      have := forest_card_add_comps (isForest_subset (st.indep 1).1 (inter_subset_left (s₂ := R)))
      rw [hcomp_R12 1 (by decide)] at this; omega
    have hrank2 : (st.I 2 ∩ R).card = Fintype.card V - (comps l r R).card := by
      have := forest_card_add_comps (isForest_subset (st.indep 2).1 (inter_subset_left (s₂ := R)))
      rw [hcomp_R12 2 (by decide)] at this; omega
    -- Also `univ \ R = (st.I 0 \ R) ∪ (st.I 1 \ R) ∪ (st.I 2 \ R)` pairwise disjoint!
    have hcompl_eq : univ \ R = (st.I 0 \ R) ∪ (st.I 1 \ R) ∪ (st.I 2 \ R) := by
      ext e
      simp only [mem_sdiff, mem_univ, true_and, mem_union]
      constructor
      · intro hnR
        have hnF : e ∉ F := fun h => hnR (hFR h)
        simp only [F, mem_filter, mem_univ, true_and, not_forall, not_not] at hnF
        obtain ⟨t, ht⟩ := hnF
        fin_cases t
        · exact Or.inl (Or.inl ⟨ht, hnR⟩)
        · exact Or.inl (Or.inr ⟨ht, hnR⟩)
        · exact Or.inr ⟨ht, hnR⟩
      · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
    have hd01 : Disjoint (st.I 0 \ R) (st.I 1 \ R) :=
      (st.disj 0 1 (by decide)).mono sdiff_subset sdiff_subset
    have hd012 : Disjoint ((st.I 0 \ R) ∪ (st.I 1 \ R)) (st.I 2 \ R) :=
      disjoint_union_left.mpr
        ⟨(st.disj 0 2 (by decide)).mono sdiff_subset sdiff_subset,
         (st.disj 1 2 (by decide)).mono sdiff_subset sdiff_subset⟩
    have hcompl_card : (univ \ R).card =
        (st.I 0 \ R).card + (st.I 1 \ R).card + (st.I 2 \ R).card := by
      rw [hcompl_eq, card_union_of_disjoint hd012, card_union_of_disjoint hd01]
    have hpart : ∀ t : Fin 3, (st.I t ∩ R).card + (st.I t \ R).card = (st.I t).card := by
      intro t
      have := card_sdiff_add_card_inter (st.I t) R
      omega
    have hcondR := hcond R
    dsimp only [State3.size]
    have p0 := hpart 0; have p1 := hpart 1; have p2 := hpart 2
    omega
  refine ⟨st, ?_, ?_, ?_⟩ <;> dsimp only [State3.size] at hTarget <;> omega

end MatroidUnion

/-! ### Part 3: 3-Edge-Connected Cubic Case via `2G = E × Bool` -/

section ThreeEdgeConnected

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Edges crossing the cut `W` (`l e ∈ W` and `r e ∉ W`, or vice versa). -/
private def cutEdges (l r : E → V) (W : Finset V) : Finset E :=
  univ.filter fun e => (l e ∈ W ∧ r e ∉ W) ∨ (r e ∈ W ∧ l e ∉ W)

omit [DecidableEq E] in
private lemma cutEdges_compl (l r : E → V) (W : Finset V) :
    cutEdges l r Wᶜ = cutEdges l r W := by
  ext e
  simp only [cutEdges, mem_filter, mem_univ, true_and, mem_compl]
  tauto

omit [Fintype V] in
/-- Sum of `|cutEdges W ∩ A|` over a pairwise-disjoint family `ℱ` of vertex sets is `≤ 2 * A.card`. -/
private lemma sum_cutEdges_inter_le (l r : E → V) (ℱ : Finset (Finset V))
    (hdis : ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → Disjoint A B) (A : Finset E) :
    ∑ W ∈ ℱ, (cutEdges l r W ∩ A).card ≤ 2 * A.card := by
  have h1 : ∑ W ∈ ℱ, (cutEdges l r W ∩ A).card =
      ∑ e ∈ A, (ℱ.filter fun W => e ∈ cutEdges l r W).card := by
    have hl : ∀ W ∈ ℱ, (cutEdges l r W ∩ A).card = ∑ e ∈ A, if e ∈ cutEdges l r W then 1 else 0 := by
      intro W _
      rw [← card_filter]
      congr 1; ext e; simp [mem_inter, mem_filter, and_comm]
    calc ∑ W ∈ ℱ, (cutEdges l r W ∩ A).card
        = ∑ W ∈ ℱ, ∑ e ∈ A, if e ∈ cutEdges l r W then 1 else 0 := sum_congr rfl hl
      _ = ∑ e ∈ A, ∑ W ∈ ℱ, if e ∈ cutEdges l r W then 1 else 0 := sum_comm
      _ = ∑ e ∈ A, (ℱ.filter fun W => e ∈ cutEdges l r W).card := by
          refine sum_congr rfl fun e _ => ?_; rw [card_filter]
  rw [h1, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun e _ => ?_
  -- At most 2 sets W ∈ ℱ can contain l e or r e (at most one containing l e, at most one containing r e).
  let Fl := ℱ.filter fun W => l e ∈ W
  let Fr := ℱ.filter fun W => r e ∈ W
  have hsub : (ℱ.filter fun W => e ∈ cutEdges l r W) ⊆ Fl ∪ Fr := by
    intro W hW
    obtain ⟨hWF, hcut⟩ := mem_filter.mp hW
    rcases (mem_filter.mp hcut).2 with ⟨hl, _⟩ | ⟨hr, _⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hWF, hl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hWF, hr⟩)
  have hFl : Fl.card ≤ 1 := card_le_one.mpr fun W1 h1 W2 h2 => by
    by_contra hne
    exact disjoint_left.mp (hdis W1 (mem_filter.mp h1).1 W2 (mem_filter.mp h2).1 hne)
      (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hFr : Fr.card ≤ 1 := card_le_one.mpr fun W1 h1 W2 h2 => by
    by_contra hne
    exact disjoint_left.mp (hdis W1 (mem_filter.mp h1).1 W2 (mem_filter.mp h2).1 hne)
      (mem_filter.mp h1).2 (mem_filter.mp h2).2
  exact (card_le_card hsub).trans ((card_union_le Fl Fr).trans (by omega))

omit [Fintype V] [Fintype E] [DecidableEq E] in
private lemma card_filter_mem_ends (ends : E → Sym2 V) (l r : E → V)
    (hend : ∀ e, ends e = s(l e, r e)) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (W : Finset V) (e : E) :
    (W.filter fun v => v ∈ ends e).card =
      (if l e ∈ W then 1 else 0) + (if r e ∈ W then 1 else 0) := by
  have hne : l e ≠ r e := fun h => hloop e (by rw [hend, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have heq : (W.filter fun v => v ∈ ends e) =
      (if l e ∈ W then {l e} else ∅) ∪ (if r e ∈ W then {r e} else ∅) := by
    ext v
    simp only [mem_filter, hend, Sym2.mem_iff, mem_union]
    by_cases hl : l e ∈ W <;> by_cases hr : r e ∈ W <;> simp only [hl, hr, ↓reduceIte,
      mem_singleton, notMem_empty, or_false, false_or]
    · exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
    · exact ⟨fun ⟨hv, h⟩ => h.resolve_right (fun h' => hr (h' ▸ hv)), fun h => ⟨h ▸ hl, Or.inl h⟩⟩
    · exact ⟨fun ⟨hv, h⟩ => h.resolve_left (fun h' => hl (h' ▸ hv)), fun h => ⟨h ▸ hr, Or.inr h⟩⟩
    · exact ⟨fun ⟨hv, h⟩ => by rcases h with rfl | rfl <;> contradiction, False.elim⟩
  rw [heq]
  by_cases hl : l e ∈ W <;> by_cases hr : r e ∈ W <;> simp [hl, hr, hne]

omit [Fintype V] in
/-- For an even subgraph `C` (every vertex has even degree in `C`), `|cutEdges W ∩ C|` is even. -/
private lemma even_cutEdges_inter_even (ends : E → Sym2 V) (l r : E → V)
    (hend : ∀ e, ends e = s(l e, r e)) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (C : Finset E) (hC : IsEven ends C) (W : Finset V) :
    Even (cutEdges l r W ∩ C).card := by
  -- Sum over v ∈ W of deg_C(v) is even; on the other hand each edge with 2 ends in W contributes 2,
  -- each edge in cutEdges W ∩ C contributes 1, each edge with 0 ends in W contributes 0.
  have hsum_even : Even (∑ v ∈ W, (C.filter fun e => v ∈ ends e).card) :=
    Finset.even_sum _ fun v _ => hC v
  have hdouble : ∑ v ∈ W, (C.filter fun e => v ∈ ends e).card =
      ∑ e ∈ C, ((if l e ∈ W then 1 else 0) + (if r e ∈ W then 1 else 0)) := by
    calc ∑ v ∈ W, (C.filter fun e => v ∈ ends e).card
        = ∑ v ∈ W, ∑ e ∈ C, if v ∈ ends e then 1 else 0 :=
          sum_congr rfl fun v _ => by rw [card_filter]
      _ = ∑ e ∈ C, ∑ v ∈ W, if v ∈ ends e then 1 else 0 := sum_comm
      _ = ∑ e ∈ C, ((if l e ∈ W then 1 else 0) + (if r e ∈ W then 1 else 0)) :=
          sum_congr rfl fun e _ => by
            rw [← card_filter]; exact card_filter_mem_ends ends l r hend hloop W e
  rw [hdouble] at hsum_even
  have hmod : (∑ e ∈ C, ((if l e ∈ W then 1 else 0) + (if r e ∈ W then 1 else 0))) % 2 =
      (cutEdges l r W ∩ C).card % 2 := by
    have hsplit : ∀ e ∈ C, ((if l e ∈ W then 1 else 0) + (if r e ∈ W then 1 else 0)) % 2 =
        (if e ∈ cutEdges l r W then 1 else 0) % 2 := by
      intro e _
      simp only [cutEdges, mem_filter, mem_univ, true_and]
      by_cases hl : l e ∈ W <;> by_cases hr : r e ∈ W <;> simp [hl, hr]
    have h1 : (∑ e ∈ C, ((if l e ∈ W then 1 else 0) + (if r e ∈ W then 1 else 0))) % 2 =
        (∑ e ∈ C, if e ∈ cutEdges l r W then 1 else 0) % 2 := by
      calc (∑ e ∈ C, ((if l e ∈ W then 1 else 0) + (if r e ∈ W then 1 else 0))) % 2
          = (∑ e ∈ C, ((if l e ∈ W then 1 else 0) + (if r e ∈ W then 1 else 0)) % 2) % 2 :=
            Finset.sum_nat_mod _ _ _
        _ = (∑ e ∈ C, (if e ∈ cutEdges l r W then 1 else 0) % 2) % 2 := by
            congr 1; exact sum_congr rfl hsplit
        _ = (∑ e ∈ C, if e ∈ cutEdges l r W then 1 else 0) % 2 :=
            (Finset.sum_nat_mod _ _ _).symm
    rw [h1, ← card_filter]
    congr 2; ext e; simp [mem_inter, mem_filter, and_comm]
  rw [Nat.even_iff] at hsum_even ⊢
  omega

omit [Fintype V] in
/-- Every nonempty proper cut separating a circuit `C` meets `C` in at least 2 edges. -/
private lemma two_le_cutEdges_circuit (ends : E → Sym2 V) (l r : E → V)
    (hend : ∀ e, ends e = s(l e, r e)) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (C : Finset E) (hC : IsCircuit ends C) (W : Finset V)
    (h1 : ∃ e ∈ C, l e ∈ W ∨ r e ∈ W) (h2 : ∃ e ∈ C, l e ∉ W ∨ r e ∉ W) :
    2 ≤ (cutEdges l r W ∩ C).card := by
  have hev := even_cutEdges_inter_even ends l r hend hloop C hC.2.1 W
  have hpos : 0 < (cutEdges l r W ∩ C).card := by
    by_contra! h0
    have hempty : cutEdges l r W ∩ C = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
    -- Then every edge of C lies wholly inside W or wholly outside W.
    let C_in := C.filter fun e => l e ∈ W ∧ r e ∈ W
    have hC_in_even : IsEven ends C_in := by
      intro v
      by_cases hv : v ∈ W
      · have heq : C_in.filter (fun e => v ∈ ends e) = C.filter (fun e => v ∈ ends e) := by
          ext e
          simp only [C_in, mem_filter, hend, Sym2.mem_iff]
          constructor
          · rintro ⟨⟨heC, _⟩, hve⟩; exact ⟨heC, hve⟩
          · rintro ⟨heC, rfl | rfl⟩
            · refine ⟨⟨heC, hv, ?_⟩, Or.inl rfl⟩
              by_contra hr
              have : e ∈ cutEdges l r W ∩ C :=
                mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inl ⟨hv, hr⟩⟩, heC⟩
              rw [hempty] at this; simp at this
            · refine ⟨⟨heC, ?_, hv⟩, Or.inr rfl⟩
              by_contra hl
              have : e ∈ cutEdges l r W ∩ C :=
                mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inr ⟨hv, hl⟩⟩, heC⟩
              rw [hempty] at this; simp at this
        rw [heq]; exact hC.2.1 v
      · have heq : C_in.filter (fun e => v ∈ ends e) = ∅ := by
          ext e; simp only [C_in, mem_filter, hend, Sym2.mem_iff, notMem_empty, iff_false]
          rintro ⟨⟨_, hl, hr⟩, rfl | rfl⟩ <;> exact hv ‹_›
        rw [heq, card_empty]; exact Even.zero
    have hC_in_ne : C_in.Nonempty := by
      obtain ⟨e, heC, hlr⟩ := h1
      refine ⟨e, mem_filter.mpr ⟨heC, ?_⟩⟩
      rcases hlr with hl | hr
      · refine ⟨hl, ?_⟩
        by_contra hr
        have : e ∈ cutEdges l r W ∩ C :=
          mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inl ⟨hl, hr⟩⟩, heC⟩
        rw [hempty] at this; simp at this
      · refine ⟨?_, hr⟩
        by_contra hl
        have : e ∈ cutEdges l r W ∩ C :=
          mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inr ⟨hr, hl⟩⟩, heC⟩
        rw [hempty] at this; simp at this
    have heqC : C_in = C := hC.2.2 C_in (filter_subset _ _) hC_in_ne hC_in_even
    obtain ⟨e, heC, hlr⟩ := h2
    rw [← heqC] at heC
    obtain ⟨_, hl, hr⟩ := mem_filter.mp heC
    rcases hlr with h | h <;> exact h ‹_›
  obtain ⟨k, hk⟩ := hev
  omega

/-- Key counting inequality `(***)` for a 3-edge-connected graph and `C = ∅ ∨ IsCircuit ends C`. -/
private lemma matroid_cond_3ec (ends : E → Sym2 V) (l r : E → V)
    (hend : ∀ e, ends e = s(l e, r e)) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (h3ec : ∀ W : Finset V, W.Nonempty → W ≠ univ → 3 ≤ (cutEdges l r W).card)
    (C : Finset E) (hC : C = ∅ ∨ IsCircuit ends C)
    (X : Finset E) :
    2 * ((comps l r X).card - 1) + ((comps l r (X \ C)).card - (comps l r (univ \ C)).card) ≤
      2 * (univ \ X).card := by
  let Y := univ \ X
  let Y0 := Y \ C
  let YC := Y ∩ C
  have hY_card : Y.card = Y0.card + YC.card := (card_sdiff_add_card_inter Y C).symm
  have hY_eq : univ \ X = Y := rfl
  rw [hY_eq]
  -- Case 1: `(comps l r X).card ≤ 1`
  by_cases hk1 : (comps l r X).card ≤ 1
  · have h1 : (comps l r X).card - 1 = 0 := by omega
    rw [h1, mul_zero, zero_add]
    have hunion : (X \ C) ∪ Y0 = univ \ C := by
      ext e; simp only [Y0, Y, mem_union, mem_sdiff, mem_univ, true_and]; tauto
    have h2 := comps_card_union_le (l := l) (r := r) (X \ C) Y0
    rw [hunion] at h2
    have h3 : Y0.card ≤ Y.card := card_le_card sdiff_subset
    omega
  -- Case 2: `2 ≤ (comps l r X).card`
  have hk2 : 2 ≤ (comps l r X).card := by omega
  let compsX := comps l r X
  let compsXC := comps l r (X \ C)
  let compsGC := comps l r (univ \ C)
  have hk2' : 2 ≤ compsX.card := hk2
  change 2 * (compsX.card - 1) + (compsXC.card - compsGC.card) ≤ 2 * Y.card
  -- Partition `compsXC` into Type A (no edge of `Y0` leaves `W`) and Type B (`cutEdges W ∩ Y0 ≠ ∅`).
  let A := compsXC.filter fun W => (cutEdges l r W ∩ Y0).card = 0
  let B := compsXC.filter fun W => 0 < (cutEdges l r W ∩ Y0).card
  have hAB_card : A.card + B.card = compsXC.card := by
    have := card_filter_add_card_filter_not (s := compsXC) (fun W => (cutEdges l r W ∩ Y0).card = 0)
    simpa [A, B, Nat.pos_iff_ne_zero] using this
  -- Every `W ∈ A` is a connected component of `univ \ C`.
  have hA_sub : A ⊆ compsGC := by
    intro W hW
    obtain ⟨hWxc, hW0⟩ := mem_filter.mp hW
    obtain ⟨v, _, rfl⟩ := mem_image.mp hWxc
    refine mem_image.mpr ⟨v, mem_univ v, ?_⟩
    ext w
    simp only [mem_compOf]
    constructor
    · intro h
      -- Induction along path in `univ \ C`: cannot leave `compOf (X \ C) v` because `cutEdges ∩ Y0 = ∅`
      -- and no edge of `X \ C` leaves `compOf (X \ C) v`.
      induction h with
      | refl => exact .refl
      | @tail a b _ hab ih =>
        obtain ⟨e, he, hlr⟩ := hab
        by_cases heX : e ∈ X \ C
        · exact ih.trans (Relation.ReflTransGen.single ⟨e, heX, hlr⟩)
        · have heY0 : e ∈ Y0 := by
            simp only [Y0, Y, mem_sdiff, mem_univ, true_and] at he ⊢
            exact ⟨fun hx => heX (mem_sdiff.mpr ⟨hx, he⟩), he⟩
          by_contra hb
          have ha : a ∈ compOf l r (X \ C) v := mem_compOf.mpr ih
          have hbn : b ∉ compOf l r (X \ C) v := fun h => hb (mem_compOf.mp h)
          have hcut : e ∈ cutEdges l r (compOf l r (X \ C) v) ∩ Y0 := by
            refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, heY0⟩
            rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨ha, hbn⟩
            · exact Or.inr ⟨ha, hbn⟩
          have hpos := card_pos.mpr ⟨e, hcut⟩
          omega
    · exact reach_mono (sdiff_subset_sdiff (subset_univ X) Subset.rfl)
  have hA_le_s : A.card ≤ compsGC.card := card_le_card hA_sub
  -- Helper: any `V_i ∈ compsX` is nonempty and proper (since `2 ≤ compsX.card`).
  have hVi_proper : ∀ Vi ∈ compsX, Vi.Nonempty ∧ Vi ≠ univ := by
    intro Vi hVi
    refine ⟨comps_nonempty hVi, fun hun => ?_⟩
    have : compsX.card ≤ 1 := card_le_one.mpr fun U1 hU1 U2 hU2 => by
      by_contra hne
      have hdis := comps_disjoint hU1 hU2 hne
      by_cases h1 : U1 = Vi
      · subst h1; rw [hun] at hdis
        obtain ⟨x, hx⟩ := comps_nonempty hU2
        exact disjoint_left.mp hdis (mem_univ x) hx
      · have hdis1 := comps_disjoint hU1 hVi h1
        rw [hun] at hdis1
        obtain ⟨x, hx⟩ := comps_nonempty hU1
        exact disjoint_left.mp hdis1 hx (mem_univ x)
    omega
  -- Helper: every edge in `cutEdges Vi` (for `Vi ∈ compsX`) lies in `Y`.
  have hcut_sub_Y : ∀ Vi ∈ compsX, cutEdges l r Vi ⊆ Y := by
    intro Vi hVi e he
    obtain ⟨v, _, rfl⟩ := mem_image.mp hVi
    refine mem_sdiff.mpr ⟨mem_univ e, fun heX => ?_⟩
    rcases (mem_filter.mp he).2 with ⟨hl, hr⟩ | ⟨hr, hl⟩
    · exact hr (mem_compOf.mpr ((mem_compOf.mp hl).trans (reach_of_mem heX)))
    · exact hl (mem_compOf.mpr ((mem_compOf.mp hr).trans (reach_symm (reach_of_mem heX))))
  -- Split `compsX` into `M` (meeting an endpoint of `C`) and `N` (disjoint from `C`'s endpoints).
  let meetsC (Vi : Finset V) : Prop := ∃ e ∈ C, l e ∈ Vi ∨ r e ∈ Vi
  let M := compsX.filter meetsC
  let N := compsX.filter fun Vi => ¬ meetsC Vi
  have hMN_card : M.card + N.card = compsX.card :=
    card_filter_add_card_filter_not (s := compsX) meetsC
  -- Every `Vi ∈ N` belongs to `B` and has `3 ≤ (cutEdges Vi ∩ Y0).card`.
  have hN_props : ∀ Vi ∈ N, Vi ∈ B ∧ 3 ≤ (cutEdges l r Vi ∩ Y0).card := by
    intro Vi hVi
    obtain ⟨hViX, hnoC⟩ := mem_filter.mp hVi
    have hcut_Y0 : cutEdges l r Vi ∩ Y0 = cutEdges l r Vi := by
      ext e
      simp only [mem_inter, and_iff_left_iff_imp]
      intro he
      refine mem_sdiff.mpr ⟨hcut_sub_Y Vi hViX he, fun heC => hnoC ?_⟩
      rcases (mem_filter.mp he).2 with ⟨hl, _⟩ | ⟨hr, _⟩
      · exact ⟨e, heC, Or.inl hl⟩
      · exact ⟨e, heC, Or.inr hr⟩
    obtain ⟨hne, hprop⟩ := hVi_proper Vi hViX
    have h3 : 3 ≤ (cutEdges l r Vi ∩ Y0).card := by rw [hcut_Y0]; exact h3ec Vi hne hprop
    -- Show `Vi ∈ compsXC`: since no edge of `C` touches `Vi`, reachability in `X \ C` from `v ∈ Vi`
    -- is identical to reachability in `X`.
    obtain ⟨v, _, rfl⟩ := mem_image.mp hViX
    have hVi_xc : compOf l r X v ∈ compsXC := by
      refine mem_image.mpr ⟨v, mem_univ v, ?_⟩
      ext w
      simp only [mem_compOf]
      constructor
      · exact reach_mono sdiff_subset
      · intro h
        induction h with
        | refl => exact .refl
        | @tail a b _ hab ih =>
          obtain ⟨e, heX, hlr⟩ := hab
          have hneC : e ∉ C := by
            intro heC
            apply hnoC
            have ha : a ∈ compOf l r X v := mem_compOf.mpr (reach_mono sdiff_subset ih)
            rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨e, heC, Or.inl ha⟩
            · exact ⟨e, heC, Or.inr ha⟩
          exact ih.trans (Relation.ReflTransGen.single ⟨e, mem_sdiff.mpr ⟨heX, hneC⟩, hlr⟩)
    exact ⟨mem_filter.mpr ⟨hVi_xc, by omega⟩, h3⟩
  have hN_sub_B : N ⊆ B := fun Vi hVi => (hN_props Vi hVi).1
  -- Lower bound `2 * Y0.card ≥ B.card + 2 * N.card`
  have hY0_lb : B.card + 2 * N.card ≤ 2 * Y0.card := by
    have hdisB : ∀ W1 ∈ B, ∀ W2 ∈ B, W1 ≠ W2 → Disjoint W1 W2 :=
      fun W1 h1 W2 h2 hne => comps_disjoint (mem_filter.mp h1).1 (mem_filter.mp h2).1 hne
    have hsum_le := sum_cutEdges_inter_le l r B hdisB Y0
    have hsplit : ∑ W ∈ B, (cutEdges l r W ∩ Y0).card =
        (∑ W ∈ N, (cutEdges l r W ∩ Y0).card) + (∑ W ∈ B \ N, (cutEdges l r W ∩ Y0).card) := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hN_sub_B]
    have hNsum : 3 * N.card ≤ ∑ W ∈ N, (cutEdges l r W ∩ Y0).card := by
      calc 3 * N.card = ∑ _W ∈ N, 3 := by simp [mul_comm]
        _ ≤ ∑ W ∈ N, (cutEdges l r W ∩ Y0).card := sum_le_sum fun W hW => (hN_props W hW).2
    have hBNsum : (B \ N).card ≤ ∑ W ∈ B \ N, (cutEdges l r W ∩ Y0).card := by
      calc (B \ N).card = ∑ _W ∈ B \ N, 1 := by simp
        _ ≤ ∑ W ∈ B \ N, (cutEdges l r W ∩ Y0).card :=
          sum_le_sum fun W hW => (mem_filter.mp (mem_sdiff.mp hW).1).2
    have hcard_sdiff : (B \ N).card + N.card = B.card := card_sdiff_add_card_eq_card hN_sub_B
    omega
  -- Now consider `M.card`:
  rcases hC with rfl | hCcirc
  · -- `C = ∅`, so `M = ∅` and `N.card = compsX.card`.
    have hM0 : M.card = 0 := card_eq_zero.mpr (by ext Vi; simp [M, meetsC])
    omega
  · -- `C` is a circuit, so `1 ≤ M.card`.
    by_cases hM1 : M.card ≤ 1
    · -- `N.card ≥ compsX.card - 1`, so `B.card + 2 * (compsX.card - 1) ≤ 2 * Y0.card ≤ 2 * Y.card`.
      omega
    · -- `2 ≤ M.card`: every `Vi ∈ M` satisfies `2 ≤ (cutEdges Vi ∩ YC).card`!
      have hM2 : 2 ≤ M.card := by omega
      have hYC_lb : 2 * M.card ≤ 2 * YC.card := by
        have hdisM : ∀ W1 ∈ M, ∀ W2 ∈ M, W1 ≠ W2 → Disjoint W1 W2 :=
          fun W1 h1 W2 h2 hne => comps_disjoint (mem_filter.mp h1).1 (mem_filter.mp h2).1 hne
        have hsum_le := sum_cutEdges_inter_le l r M hdisM YC
        have hMsum : 2 * M.card ≤ ∑ Vi ∈ M, (cutEdges l r Vi ∩ YC).card := by
          calc 2 * M.card = ∑ _Vi ∈ M, 2 := by simp [mul_comm]
            _ ≤ ∑ Vi ∈ M, (cutEdges l r Vi ∩ YC).card := by
              refine sum_le_sum fun Vi hVi => ?_
              obtain ⟨hViX, h1⟩ := mem_filter.mp hVi
              -- Find another `Vj ∈ M` with `Vj ≠ Vi`, hence disjoint from `Vi`, giving `h2`!
              obtain ⟨Vj, hVjM, hne⟩ : ∃ Vj ∈ M, Vj ≠ Vi := by
                obtain ⟨Vj, hVj⟩ := card_pos.mp (show 0 < (M.erase Vi).card by
                  rw [card_erase_of_mem hVi]; omega)
                exact ⟨Vj, (mem_erase.mp hVj).2, (mem_erase.mp hVj).1⟩
              have hdis := comps_disjoint (mem_filter.mp hVjM).1 hViX hne
              obtain ⟨e, heC, hlr⟩ := (mem_filter.mp hVjM).2
              have h2 : ∃ e ∈ C, l e ∉ Vi ∨ r e ∉ Vi :=
                ⟨e, heC, hlr.imp (fun h => disjoint_left.mp hdis h) (fun h => disjoint_left.mp hdis h)⟩
              have heq_YC : cutEdges l r Vi ∩ YC = cutEdges l r Vi ∩ C := by
                ext e
                simp only [YC, mem_inter]
                exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hcut_sub_Y Vi hViX h.1, h.2⟩⟩
              rw [heq_YC]
              exact two_le_cutEdges_circuit ends l r hend hloop C hCcirc Vi h1 h2
        omega
      omega

/-- Every component of `G \ C` in a cubic graph (with `C` even) has even cardinality. -/
private lemma even_card_comp_sdiff_even (ends : E → Sym2 V) (l r : E → V)
    (hend : ∀ e, ends e = s(l e, r e)) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hcub : ∀ v, (univ.filter fun e => v ∈ ends e).card = 3)
    (C : Finset E) (hC : IsEven ends C) (W : Finset V) (hW : W ∈ comps l r (univ \ C)) :
    Even W.card := by
  have hne : ∀ e, l e ≠ r e := fun e h => hloop e (by rw [hend, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  -- Every vertex v ∈ W has odd degree in `G \ C` (namely 3 - deg_C(v)).
  let GC := univ \ C
  have hdeg_odd : ∀ v ∈ W, Odd (GC.filter fun e => v ∈ ends e).card := by
    intro v _
    have hsplit : (GC.filter fun e => v ∈ ends e).card + (C.filter fun e => v ∈ ends e).card = 3 := by
      have hdis : Disjoint (GC.filter fun e => v ∈ ends e) (C.filter fun e => v ∈ ends e) :=
        disjoint_sdiff_self_left.mono (filter_subset _ _) (filter_subset _ _)
      rw [← card_union_of_disjoint hdis]
      have hun : (GC.filter fun e => v ∈ ends e) ∪ (C.filter fun e => v ∈ ends e) =
          univ.filter fun e => v ∈ ends e := by
        ext e; simp only [GC, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
      rw [hun, hcub v]
    obtain ⟨k, hk⟩ := hC v
    exact ⟨1 - k, by omega⟩
  -- Every edge of `GC` has either both ends in `W` or neither end in `W` (since `W` is a component of `GC`).
  have hno_cut : ∀ e ∈ GC, l e ∈ W ↔ r e ∈ W := by
    intro e he
    obtain ⟨v, _, rfl⟩ := mem_image.mp hW
    simp only [mem_compOf]
    exact ⟨fun h => h.trans (reach_of_mem he), fun h => h.trans (reach_symm (reach_of_mem he))⟩
  -- Sum of `deg_GC(v)` over `v ∈ W` is even (equals `2 * |{e ∈ GC | l e ∈ W}|`).
  have hsum_even : Even (∑ v ∈ W, (GC.filter fun e => v ∈ ends e).card) := by
    have hdouble : ∑ v ∈ W, (GC.filter fun e => v ∈ ends e).card =
        ∑ e ∈ GC, ((if l e ∈ W then 1 else 0) + (if r e ∈ W then 1 else 0)) := by
      calc ∑ v ∈ W, (GC.filter fun e => v ∈ ends e).card
          = ∑ v ∈ W, ∑ e ∈ GC, if v ∈ ends e then 1 else 0 :=
            sum_congr rfl fun v _ => by rw [card_filter]
        _ = ∑ e ∈ GC, ∑ v ∈ W, if v ∈ ends e then 1 else 0 := sum_comm
        _ = ∑ e ∈ GC, ((if l e ∈ W then 1 else 0) + (if r e ∈ W then 1 else 0)) :=
            sum_congr rfl fun e _ => by
              rw [← card_filter]; exact card_filter_mem_ends ends l r hend hloop W e
    rw [hdouble]
    refine Finset.even_sum _ fun e he => ?_
    by_cases hl : l e ∈ W
    · have hr : r e ∈ W := (hno_cut e he).mp hl
      simp [hl, hr]
    · have hr : r e ∉ W := fun h => hl ((hno_cut e he).mpr h)
      simp [hl, hr]
  -- Sum of odd numbers over `W` has the same parity as `W.card`.
  have hmod : (∑ v ∈ W, (GC.filter fun e => v ∈ ends e).card) % 2 = W.card % 2 := by
    rw [Finset.sum_nat_mod]
    have h1 : ∑ v ∈ W, (GC.filter fun e => v ∈ ends e).card % 2 = W.card := by
      calc ∑ v ∈ W, (GC.filter fun e => v ∈ ends e).card % 2
          = ∑ _v ∈ W, 1 := sum_congr rfl fun v hv => Nat.odd_iff.mp (hdeg_odd v hv)
        _ = W.card := by simp
    rw [h1]
  rw [Nat.even_iff] at hsum_even ⊢
  omega

omit [Fintype E] in
/-- Any forest `T` disjoint from `X` whose components all have even total `X`-degree can be
augmented by a subset `S ⊆ T` to make `X ∪ S` an even subgraph. -/
private lemma exists_sub_forest_even (ends : E → Sym2 V) (l r : E → V)
    (hend : ∀ e, ends e = s(l e, r e)) (hloop : ∀ e, ¬ (ends e).IsDiag) :
    ∀ (k : ℕ) (T X : Finset E), T.card = k → IsForest l r T → Disjoint T X →
      (∀ W ∈ comps l r T, Even (∑ v ∈ W, (X.filter fun e => v ∈ ends e).card)) →
      ∃ S ⊆ T, IsEven ends (X ∪ S) := by
  intro k
  induction k with
  | zero =>
    intro T X hT0 _ _ hpar
    have hTe : T = ∅ := card_eq_zero.mp hT0
    subst hTe
    refine ⟨∅, Subset.rfl, fun v => ?_⟩
    rw [union_empty]
    have hW : compOf l r (∅ : Finset E) v = {v} := by
      ext w
      simp only [mem_compOf, mem_singleton]
      constructor
      · intro h
        induction h with
        | refl => rfl
        | tail _ hstep _ => obtain ⟨e, he, _⟩ := hstep; simp at he
      · rintro rfl; exact .refl
    have hmem : {v} ∈ comps l r (∅ : Finset E) := by
      rw [← hW]; exact mem_image_of_mem _ (mem_univ v)
    simpa using hpar {v} hmem
  | succ k ih =>
    intro T X hTk hT hdis hpar
    obtain ⟨e, heT⟩ := card_pos.mp (by omega : 0 < T.card)
    let T' := T.erase e
    have hT'card : T'.card = k := by rw [card_erase_of_mem heT]; omega
    have hT'ins : insert e T' = T := insert_erase heT
    have hT'f : IsForest l r T' := isForest_subset hT (erase_subset e T)
    have hnr : ¬ Reach l r T' (l e) (r e) := hT e heT
    let Wl := compOf l r T' (l e)
    let Wr := compOf l r T' (r e)
    let W0 := compOf l r T (l e)
    have hWlr_disj : Disjoint Wl Wr := by
      rw [disjoint_left]
      intro v hvl hvr
      exact hnr ((mem_compOf.mp hvl).trans (reach_symm (mem_compOf.mp hvr)))
    have hW0_eq : W0 = Wl ∪ Wr := by
      ext v
      simp only [W0, Wl, Wr, mem_union, mem_compOf, ← hT'ins, reach_insert_iff]
      constructor
      · rintro (h | ⟨_, h2⟩ | ⟨_, h2⟩)
        · exact Or.inl h
        · exact Or.inr h2
        · exact Or.inl h2
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨.refl, h⟩)
    -- Every component `U` of `T'` other than `Wl` and `Wr` is also a component of `T`.
    have hother : ∀ U ∈ comps l r T', U ≠ Wl → U ≠ Wr → U ∈ comps l r T := by
      intro U hU hUl hUr
      obtain ⟨v, _, rfl⟩ := mem_image.mp hU
      have hnl : ¬ Reach l r T' v (l e) := fun h => hUl (compOf_eq_iff.mpr h)
      have hnr' : ¬ Reach l r T' v (r e) := fun h => hUr (compOf_eq_iff.mpr h)
      refine mem_image.mpr ⟨v, mem_univ v, ?_⟩
      ext w
      simp only [mem_compOf, ← hT'ins, reach_insert_iff, hnl, hnr', false_and, or_false]
    have hW0_even : Even (∑ v ∈ W0, (X.filter fun f => v ∈ ends f).card) :=
      hpar W0 (mem_image_of_mem _ (mem_univ (l e)))
    rw [hW0_eq, sum_union hWlr_disj] at hW0_even
    by_cases hWl_even : Even (∑ v ∈ Wl, (X.filter fun f => v ∈ ends f).card)
    · have hWr_even : Even (∑ v ∈ Wr, (X.filter fun f => v ∈ ends f).card) := by
        obtain ⟨a, ha⟩ := hW0_even; obtain ⟨b, hb⟩ := hWl_even; exact ⟨a - b, by omega⟩
      obtain ⟨S, hST', hSev⟩ := ih T' X hT'card hT'f (hdis.mono_left (erase_subset e T)) (by
        intro U hU
        by_cases h1 : U = Wl
        · rwa [h1]
        · by_cases h2 : U = Wr
          · rwa [h2]
          · exact hpar U (hother U hU h1 h2))
      exact ⟨S, hST'.trans (erase_subset e T), hSev⟩
    · -- Both `Wl` and `Wr` have odd sum; add `e` to `X`!
      have hne : l e ≠ r e := fun h => hloop e (by rw [hend, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
      have he_notX : e ∉ X := disjoint_left.mp hdis heT
      have hdeg_ins : ∀ v : V, ((insert e X).filter fun f => v ∈ ends f).card =
          (X.filter fun f => v ∈ ends f).card + if v = l e ∨ v = r e then 1 else 0 := by
        intro v
        rw [filter_insert]
        have hmem : v ∈ ends e ↔ v = l e ∨ v = r e := by rw [hend, Sym2.mem_iff]
        by_cases h1 : v ∈ ends e
        · rw [if_pos h1, if_pos (hmem.mp h1),
            card_insert_of_notMem (fun h => he_notX (mem_filter.mp h).1)]
        · rw [if_neg h1, if_neg (mt hmem.mpr h1), add_zero]
      have hsum_ins : ∀ U : Finset V,
          ∑ v ∈ U, ((insert e X).filter fun f => v ∈ ends f).card =
          (∑ v ∈ U, (X.filter fun f => v ∈ ends f).card) +
          (if l e ∈ U then 1 else 0) + (if r e ∈ U then 1 else 0) := by
        intro U
        calc ∑ v ∈ U, ((insert e X).filter fun f => v ∈ ends f).card
            = (∑ v ∈ U, (X.filter fun f => v ∈ ends f).card) +
              ∑ v ∈ U, if v = l e ∨ v = r e then 1 else 0 := by
                rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => hdeg_ins v
          _ = (∑ v ∈ U, (X.filter fun f => v ∈ ends f).card) +
              (if l e ∈ U then 1 else 0) + (if r e ∈ U then 1 else 0) := by
                have h2 : ∑ v ∈ U, (if v = l e ∨ v = r e then 1 else 0) =
                    (if l e ∈ U then 1 else 0) + (if r e ∈ U then 1 else 0) := by
                  have hsplit : ∀ v ∈ U, (if v = l e ∨ v = r e then 1 else 0) =
                      (if v = l e then 1 else 0) + (if v = r e then 1 else 0) := fun v _ => by
                    by_cases h1 : v = l e <;> by_cases h2 : v = r e
                    · exact (hne (h1.symm.trans h2)).elim
                    · rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, add_zero]
                    · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, zero_add]
                    · rw [if_neg (not_or.mpr ⟨h1, h2⟩), if_neg h1, if_neg h2]
                  rw [sum_congr rfl hsplit, sum_add_distrib]
                  simp only [Finset.sum_ite_eq']
                omega
      have hpar_ins : ∀ U ∈ comps l r T',
          Even (∑ v ∈ U, ((insert e X).filter fun f => v ∈ ends f).card) := by
        intro U hU
        rw [hsum_ins U]
        by_cases h1 : U = Wl
        · subst h1
          have hl_in : l e ∈ Wl := mem_compOf.mpr .refl
          have hr_not : r e ∉ Wl := fun h => hnr (mem_compOf.mp h)
          simp only [hl_in, hr_not, ↓reduceIte, add_zero]
          rw [Nat.even_iff] at hWl_even ⊢; omega
        · by_cases h2 : U = Wr
          · subst h2
            have hr_in : r e ∈ Wr := mem_compOf.mpr .refl
            have hl_not : l e ∉ Wr := fun h => hnr (reach_symm (mem_compOf.mp h))
            simp only [hr_in, hl_not, ↓reduceIte, add_zero]
            rw [Nat.even_iff] at hW0_even hWl_even ⊢; omega
          · have hl_not : l e ∉ U := by
              intro h
              obtain ⟨v, _, rfl⟩ := mem_image.mp hU
              exact h1 (compOf_eq_iff.mpr (mem_compOf.mp h))
            have hr_not : r e ∉ U := by
              intro h
              obtain ⟨v, _, rfl⟩ := mem_image.mp hU
              exact h2 (compOf_eq_iff.mpr (mem_compOf.mp h))
            simp only [hl_not, hr_not, ↓reduceIte, add_zero]
            exact hpar U (hother U hU h1 h2)
      have hdis_ins : Disjoint T' (insert e X) :=
        disjoint_insert_right.mpr ⟨notMem_erase e T, hdis.mono_left (erase_subset e T)⟩
      obtain ⟨S', hS'T', hS'ev⟩ := ih T' (insert e X) hT'card hT'f hdis_ins hpar_ins
      refine ⟨insert e S', insert_subset heT (hS'T'.trans (erase_subset e T)), ?_⟩
      simpa only [union_insert, insert_union] using hS'ev

/-- From a forest `T` in a cubic graph whose components all have even cardinality, there exists an
even subgraph `F` covering `univ \ T`. -/
private lemma even_cover_of_even_forest (ends : E → Sym2 V) (l r : E → V)
    (hend : ∀ e, ends e = s(l e, r e)) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hcub : ∀ v, (univ.filter fun e => v ∈ ends e).card = 3)
    (T : Finset E) (hT : IsForest l r T)
    (heven : ∀ W ∈ comps l r T, Even W.card) :
    ∃ F : Finset E, IsEven ends F ∧ univ \ T ⊆ F := by
  have hne : ∀ e, l e ≠ r e := fun e h => hloop e (by rw [hend, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  let X := univ \ T
  have hpar : ∀ W ∈ comps l r T, Even (∑ v ∈ W, (X.filter fun e => v ∈ ends e).card) := by
    intro W hW
    -- `deg_X(v) + deg_T(v) = 3` for every `v`, so `∑_{v ∈ W} deg_X(v) + ∑_{v ∈ W} deg_T(v) = 3 * W.card`.
    have hsum_add : (∑ v ∈ W, (X.filter fun e => v ∈ ends e).card) +
        (∑ v ∈ W, (T.filter fun e => v ∈ ends e).card) = 3 * W.card := by
      rw [← sum_add_distrib]
      calc ∑ v ∈ W, ((X.filter fun e => v ∈ ends e).card + (T.filter fun e => v ∈ ends e).card)
          = ∑ v ∈ W, 3 := by
            refine sum_congr rfl fun v _ => ?_
            have hdis : Disjoint (X.filter fun e => v ∈ ends e) (T.filter fun e => v ∈ ends e) :=
              disjoint_sdiff_self_left.mono (filter_subset _ _) (filter_subset _ _)
            rw [← card_union_of_disjoint hdis]
            have hun : (X.filter fun e => v ∈ ends e) ∪ (T.filter fun e => v ∈ ends e) =
                univ.filter fun e => v ∈ ends e := by
              ext e; simp only [X, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
            rw [hun, hcub v]
        _ = 3 * W.card := by simp [mul_comm]
    -- Every edge of `T` has either both ends in `W` or neither end in `W`, so `∑_{v ∈ W} deg_T(v)` is even!
    have hno_cut : ∀ e ∈ T, l e ∈ W ↔ r e ∈ W := by
      intro e he
      obtain ⟨v, _, rfl⟩ := mem_image.mp hW
      simp only [mem_compOf]
      exact ⟨fun h => h.trans (reach_of_mem he), fun h => h.trans (reach_symm (reach_of_mem he))⟩
    have hT_even : Even (∑ v ∈ W, (T.filter fun e => v ∈ ends e).card) := by
      have hdouble : ∑ v ∈ W, (T.filter fun e => v ∈ ends e).card =
          ∑ e ∈ T, ((if l e ∈ W then 1 else 0) + (if r e ∈ W then 1 else 0)) := by
        calc ∑ v ∈ W, (T.filter fun e => v ∈ ends e).card
            = ∑ v ∈ W, ∑ e ∈ T, if v ∈ ends e then 1 else 0 :=
              sum_congr rfl fun v _ => by rw [card_filter]
          _ = ∑ e ∈ T, ∑ v ∈ W, if v ∈ ends e then 1 else 0 := sum_comm
          _ = ∑ e ∈ T, ((if l e ∈ W then 1 else 0) + (if r e ∈ W then 1 else 0)) :=
              sum_congr rfl fun e _ => by
                rw [← card_filter]; exact card_filter_mem_ends ends l r hend hloop W e
      rw [hdouble]
      refine Finset.even_sum _ fun e he => ?_
      by_cases hl : l e ∈ W
      · simp [hl, (hno_cut e he).mp hl]
      · simp [hl, mt (hno_cut e he).mpr hl]
    obtain ⟨a, ha⟩ := heven W hW
    obtain ⟨b, hb⟩ := hT_even
    rw [Nat.even_iff]; omega
  obtain ⟨S, _, hSev⟩ := exists_sub_forest_even ends l r hend hloop T.card T X rfl hT
    disjoint_sdiff_self_right hpar
  exact ⟨X ∪ S, hSev, subset_union_left⟩

/-- Complete 3-even-subgraph cover for 3-edge-connected cubic graphs. -/
private theorem solve_3ec_cover (ends : E → Sym2 V) (l r : E → V)
    (hend : ∀ e, ends e = s(l e, r e)) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hcub : ∀ v, (univ.filter fun e => v ∈ ends e).card = 3)
    (h3ec : ∀ W : Finset V, W.Nonempty → W ≠ univ → 3 ≤ (cutEdges l r W).card)
    (C : Finset E) (hC : C = ∅ ∨ IsCircuit ends C) :
    ∃ U A B : Finset E, C ⊆ U ∧ IsEven ends U ∧ IsEven ends A ∧ IsEven ends B ∧
      ∀ e : E, e ∈ U ∨ e ∈ A ∨ e ∈ B := by
  -- Work on the doubled edge set `E2 := E × Bool`.
  let l2 : E × Bool → V := fun e => l e.1
  let r2 : E × Bool → V := fun e => r e.1
  let C2 : Finset (E × Bool) := univ.filter fun e => e.1 ∈ C
  -- Helper: projection `proj R = R.image Prod.fst` has the same `comps` as `R`.
  have hproj_comps : ∀ R : Finset (E × Bool),
      comps l2 r2 R = comps l r (R.image Prod.fst) := by
    intro R
    unfold comps
    congr 1; funext v; ext w
    simp only [mem_compOf]
    constructor
    · intro h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih =>
        obtain ⟨e, he, hlr⟩ := hstep
        exact ih.trans (Relation.ReflTransGen.single ⟨e.1, mem_image_of_mem _ he, hlr⟩)
    · intro h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih =>
        obtain ⟨e, he, hlr⟩ := hstep
        obtain ⟨⟨e', b⟩, heR, rfl⟩ := mem_image.mp he
        exact ih.trans (Relation.ReflTransGen.single ⟨(e', b), heR, hlr⟩)
  have hproj_sdiff : ∀ R : Finset (E × Bool),
      (R \ C2).image Prod.fst = R.image Prod.fst \ C := by
    intro R; ext e
    simp only [C2, mem_image, mem_sdiff, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨e', b⟩, ⟨hR, hnC⟩, rfl⟩; exact ⟨⟨(e', b), hR, rfl⟩, hnC⟩
    · rintro ⟨⟨⟨e', b⟩, hR, rfl⟩, hnC⟩; exact ⟨(e', b), ⟨hR, hnC⟩, rfl⟩
  have huniv_proj : (univ : Finset (E × Bool)).image Prod.fst = univ := by
    ext e; simp only [mem_image, mem_univ, true_and, iff_true]; exact ⟨(e, false), rfl⟩
  -- Verify Edmonds' matroid union condition on `E × Bool`.
  have hcond : ∀ R : Finset (E × Bool),
      (Fintype.card V - (comps l2 r2 (R \ C2)).card) +
      (Fintype.card V - (comps l2 r2 R).card) +
      (Fintype.card V - (comps l2 r2 R).card) +
      (univ \ R).card ≥
      (Fintype.card V - (comps l2 r2 (univ \ C2)).card) +
      (Fintype.card V - (comps l2 r2 univ).card) +
      (Fintype.card V - (comps l2 r2 univ).card) := by
    intro R
    let X := R.image Prod.fst
    rw [hproj_comps (R \ C2), hproj_sdiff R, hproj_comps R,
      hproj_comps (univ \ C2), hproj_sdiff univ, huniv_proj,
      hproj_comps univ, huniv_proj]
    have hcomp_le : 2 * (univ \ X).card ≤ (univ \ R).card := by
      have hsub : ((univ \ X) ×ˢ (univ : Finset Bool)) ⊆ univ \ R := by
        intro eb heb
        obtain ⟨h1, _⟩ := mem_product.mp heb
        refine mem_sdiff.mpr ⟨mem_univ _, fun hR => ?_⟩
        exact (mem_sdiff.mp h1).2 (mem_image.mpr ⟨eb, hR, rfl⟩)
      have := card_le_card hsub
      rw [card_product, card_univ, Fintype.card_bool, mul_comm] at this
      exact this
    have huniv_c : (comps l r univ).card ≤ 1 := by
      by_contra! hgt
      obtain ⟨W, hW⟩ := card_pos.mp (by omega : 0 < (comps l r univ).card)
      have hne := comps_nonempty hW
      have hprop : W ≠ univ := by
        intro hun
        have : (comps l r univ).card ≤ 1 := card_le_one.mpr fun U1 h1 U2 h2 => by
          by_contra hne'
          have hdis := comps_disjoint h1 h2 hne'
          by_cases h1W : U1 = W
          · subst h1W; rw [hun] at hdis
            obtain ⟨x, hx⟩ := comps_nonempty h2
            exact disjoint_left.mp hdis (mem_univ x) hx
          · have hd := comps_disjoint h1 hW h1W
            rw [hun] at hd
            obtain ⟨x, hx⟩ := comps_nonempty h1
            exact disjoint_left.mp hd hx (mem_univ x)
        omega
      have h3 := h3ec W hne hprop
      obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < (cutEdges l r W).card)
      obtain ⟨v, _, rfl⟩ := mem_image.mp hW
      rcases (mem_filter.mp he).2 with ⟨hl, hr⟩ | ⟨hr, hl⟩
      · exact hr (mem_compOf.mpr ((mem_compOf.mp hl).trans (reach_of_mem (mem_univ e))))
      · exact hl (mem_compOf.mpr ((mem_compOf.mp hr).trans (reach_symm (reach_of_mem (mem_univ e)))))
    by_cases hV0 : Fintype.card V = 0
    · simp [hV0]
    have hVpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hV0
    have : Nonempty V := Fintype.card_pos_iff.mp hVpos
    have hc1 : (comps l r univ).card = 1 := le_antisymm huniv_c (comps_card_pos univ)
    have hkey := matroid_cond_3ec ends l r hend hloop h3ec C hC X
    have hb1 : (comps l r (X \ C)).card ≤ Fintype.card V := by
      have := comps_card_mono (l := l) (r := r) (empty_subset (X \ C))
      rwa [comps_empty] at this
    have hb2 : (comps l r X).card ≤ Fintype.card V := by
      have := comps_card_mono (l := l) (r := r) (empty_subset X)
      rwa [comps_empty] at this
    have hb3 : (comps l r (univ \ C)).card ≤ (comps l r (X \ C)).card :=
      comps_card_mono (sdiff_subset_sdiff (subset_univ X) Subset.rfl)
    have hb4 : 1 ≤ (comps l r X).card := comps_card_pos X
    rw [hc1]
    change (Fintype.card V - (comps l r (X \ C)).card) +
      (Fintype.card V - (comps l r X).card) +
      (Fintype.card V - (comps l r X).card) +
      (univ \ R).card ≥
      (Fintype.card V - (comps l r (univ \ C)).card) +
      (Fintype.card V - 1) +
      (Fintype.card V - 1)
    omega
  obtain ⟨st, h0, h1, h2⟩ := matroid_union_3 l2 r2 C2 hcond
  let T : Fin 3 → Finset E := fun t => (st.I t).image Prod.fst
  -- Each `T t` is a forest in `G` (since `st.I t` is a forest in `2G`, no two parallel copies can be in `st.I t`).
  have hT_forest : ∀ t : Fin 3, IsForest l r (T t) := by
    intro t e he hreach
    obtain ⟨eb, heb, rfl⟩ := mem_image.mp he
    -- Every edge of `T t` other than `eb.1` lifts to an edge of `(st.I t).erase eb`.
    apply (st.indep t).1 eb heb
    suffices ∀ u v, Reach l r ((T t).erase eb.1) u v → Reach l2 r2 ((st.I t).erase eb) u v from
      this (l eb.1) (r eb.1) hreach
    intro u v hr
    induction hr with
    | refl => exact .refl
    | tail _ hstep ih =>
      obtain ⟨f, hf, hlr⟩ := hstep
      obtain ⟨hfne, hfT⟩ := mem_erase.mp hf
      obtain ⟨fb, hfb, rfl⟩ := mem_image.mp hfT
      have hfb_ne : fb ≠ eb := fun h => hfne (congrArg Prod.fst h)
      exact ih.trans (Relation.ReflTransGen.single ⟨fb, mem_erase.mpr ⟨hfb_ne, hfb⟩, hlr⟩)
  have hdisC : Disjoint (T 0) C := by
    rw [disjoint_left]
    intro e he heC
    obtain ⟨eb, heb, rfl⟩ := mem_image.mp he
    exact disjoint_left.mp ((st.indep 0).2 rfl) heb (mem_filter.mpr ⟨mem_univ _, heC⟩)
  have hinter : ∀ e : E, e ∉ T 0 ∨ e ∉ T 1 ∨ e ∉ T 2 := by
    intro e
    by_contra h
    push Not at h
    obtain ⟨h0m', h1m', h2m'⟩ := h
    obtain ⟨⟨e0, b0⟩, h0m, he0⟩ := mem_image.mp h0m'
    obtain ⟨⟨e1, b1⟩, h1m, he1⟩ := mem_image.mp h1m'
    obtain ⟨⟨e2, b2⟩, h2m, he2⟩ := mem_image.mp h2m'
    dsimp only at he0 he1 he2
    subst he0; subst he1; subst he2
    cases b0 <;> cases b1 <;> cases b2
    · exact disjoint_left.mp (st.disj 0 1 (by decide)) h0m h1m
    · exact disjoint_left.mp (st.disj 0 1 (by decide)) h0m h1m
    · exact disjoint_left.mp (st.disj 0 2 (by decide)) h0m h2m
    · exact disjoint_left.mp (st.disj 1 2 (by decide)) h1m h2m
    · exact disjoint_left.mp (st.disj 1 2 (by decide)) h1m h2m
    · exact disjoint_left.mp (st.disj 0 2 (by decide)) h0m h2m
    · exact disjoint_left.mp (st.disj 0 1 (by decide)) h0m h1m
    · exact disjoint_left.mp (st.disj 0 1 (by decide)) h0m h1m
  have hcomp_eq_of_card : ∀ (A B : Finset E), A ⊆ B →
      (comps l r A).card = (comps l r B).card → comps l r A = comps l r B := by
    intro A B hAB hcard
    apply comps_eq_of_reach_iff
    intro u v
    refine ⟨reach_mono hAB, fun hB => ?_⟩
    by_contra hnotA
    have hex : ∃ e ∈ B, ¬ Reach l r A (l e) (r e) := by
      by_contra hall
      push Not at hall
      apply hnotA
      clear hnotA
      induction hB with
      | refl => exact .refl
      | tail _ hstep ih =>
        obtain ⟨e, heB, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hstep
        · exact ih.trans (hall e heB)
        · exact ih.trans (reach_symm (hall e heB))
    obtain ⟨e, heB, hnr⟩ := hex
    have h1 := comps_insert_of_not_reach hnr
    have h2 := comps_card_mono (l := l) (r := r) (insert_subset heB hAB)
    omega
  have hC_even : IsEven ends C := by
    rcases hC with rfl | hCc
    · intro v; simp
    · exact hCc.2.1
  have heven : ∀ i : Fin 3, ∀ W ∈ comps l r (T i), Even W.card := by
    intro i W hW
    fin_cases i
    · change W ∈ comps l r (T 0) at hW
      have hfc0 := forest_card_add_comps (st.indep 0).1
      rw [hproj_comps (st.I 0)] at hfc0
      rw [hproj_comps (univ \ C2), hproj_sdiff univ, huniv_proj] at h0
      have hsub : T 0 ⊆ univ \ C := fun e he =>
        mem_sdiff.mpr ⟨mem_univ e, disjoint_left.mp hdisC he⟩
      have hcard0 : (comps l r (T 0)).card = (comps l r (univ \ C)).card := by
        change (st.I 0).card + (comps l r (T 0)).card = Fintype.card V at hfc0
        omega
      have heq := hcomp_eq_of_card (T 0) (univ \ C) hsub hcard0
      rw [heq] at hW
      exact even_card_comp_sdiff_even ends l r hend hloop hcub C hC_even W hW
    · change W ∈ comps l r (T 1) at hW
      have hfc1 := forest_card_add_comps (st.indep 1).1
      rw [hproj_comps (st.I 1)] at hfc1
      rw [hproj_comps univ, huniv_proj] at h1
      have hcard1 : (comps l r (T 1)).card = (comps l r univ).card := by
        change (st.I 1).card + (comps l r (T 1)).card = Fintype.card V at hfc1
        omega
      have heq := hcomp_eq_of_card (T 1) univ (subset_univ _) hcard1
      rw [heq] at hW
      have h0e : IsEven ends (∅ : Finset E) := fun v => by simp
      have hW' : W ∈ comps l r (univ \ ∅) := by simpa using hW
      exact even_card_comp_sdiff_even ends l r hend hloop hcub ∅ h0e W hW'
    · change W ∈ comps l r (T 2) at hW
      have hfc2 := forest_card_add_comps (st.indep 2).1
      rw [hproj_comps (st.I 2)] at hfc2
      rw [hproj_comps univ, huniv_proj] at h2
      have hcard2 : (comps l r (T 2)).card = (comps l r univ).card := by
        change (st.I 2).card + (comps l r (T 2)).card = Fintype.card V at hfc2
        omega
      have heq := hcomp_eq_of_card (T 2) univ (subset_univ _) hcard2
      rw [heq] at hW
      have h0e : IsEven ends (∅ : Finset E) := fun v => by simp
      have hW' : W ∈ comps l r (univ \ ∅) := by simpa using hW
      exact even_card_comp_sdiff_even ends l r hend hloop hcub ∅ h0e W hW'
  obtain ⟨U, hUev, hUcov⟩ := even_cover_of_even_forest ends l r hend hloop hcub (T 0) (hT_forest 0) (heven 0)
  obtain ⟨A, hAev, hAcov⟩ := even_cover_of_even_forest ends l r hend hloop hcub (T 1) (hT_forest 1) (heven 1)
  obtain ⟨B, hBev, hBcov⟩ := even_cover_of_even_forest ends l r hend hloop hcub (T 2) (hT_forest 2) (heven 2)
  refine ⟨U, A, B, ?_, hUev, hAev, hBev, ?_⟩
  · intro e heC
    exact hUcov (mem_sdiff.mpr ⟨mem_univ e, disjoint_right.mp hdisC heC⟩)
  · intro e
    rcases hinter e with h | h | h
    · exact Or.inl (hUcov (mem_sdiff.mpr ⟨mem_univ e, h⟩))
    · exact Or.inr (Or.inl (hAcov (mem_sdiff.mpr ⟨mem_univ e, h⟩)))
    · exact Or.inr (Or.inr (hBcov (mem_sdiff.mpr ⟨mem_univ e, h⟩)))

end ThreeEdgeConnected

/-! ### Part 4: Strong Induction on `|V|` (3-Even-Subgraph Cover via Disconnected & 2-Cut Splitting) -/

section Reduction

/-- Symmetric difference of two even subgraphs is even. -/
private lemma isEven_symmDiff {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    (ends : E → Sym2 V) {X Y : Finset E} (hX : IsEven ends X) (hY : IsEven ends Y) :
    IsEven ends (symmDiff X Y) := by
  intro v
  have hf : (symmDiff X Y).filter (fun e => v ∈ ends e) =
      symmDiff (X.filter fun e => v ∈ ends e) (Y.filter fun e => v ∈ ends e) := by
    ext e; simp only [mem_filter, mem_symmDiff]; tauto
  rw [hf]
  set P := X.filter fun e => v ∈ ends e
  set Q := Y.filter fun e => v ∈ ends e
  have h1 : symmDiff P Q = (P ∪ Q) \ (P ∩ Q) := by
    ext e; simp only [mem_symmDiff, mem_sdiff, mem_union, mem_inter]; tauto
  rw [h1, card_sdiff_of_subset inter_subset_union]
  have h3 := card_union_add_card_inter P Q
  have h4 : (P ∩ Q).card ≤ (P ∪ Q).card := card_le_card inter_subset_union
  obtain ⟨a, ha⟩ := hX v; obtain ⟨b, hb⟩ := hY v
  change P.card = a + a at ha; change Q.card = b + b at hb
  exact ⟨a + b - (P ∩ Q).card, by omega⟩

/-- Adjust a 3-even-subgraph cover `(U, A, B)` on `E` (when `C = ∅`) so that a chosen edge `f`
matches a prescribed nonzero membership triple `(bU, bA, bB) : Bool × Bool × Bool`. -/
private lemma align_cover_free {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    (ends : E → Sym2 V) (f : E) (U A B : Finset E)
    (hU : IsEven ends U) (hA : IsEven ends A) (hB : IsEven ends B)
    (hcov : ∀ e : E, e ∈ U ∨ e ∈ A ∨ e ∈ B)
    (bU bA bB : Bool) (hnz : bU = true ∨ bA = true ∨ bB = true) :
    ∃ U' A' B' : Finset E, IsEven ends U' ∧ IsEven ends A' ∧ IsEven ends B' ∧
      (∀ e : E, e ∈ U' ∨ e ∈ A' ∨ e ∈ B') ∧
      (decide (f ∈ U') = bU) ∧ (decide (f ∈ A') = bA) ∧ (decide (f ∈ B') = bB) := by
  -- Step 1: permute `(U, A, B)` so that `f ∈ U1` (always possible since `hcov f`).
  have hstep1 : ∃ U1 A1 B1 : Finset E, IsEven ends U1 ∧ IsEven ends A1 ∧ IsEven ends B1 ∧
      (∀ e : E, e ∈ U1 ∨ e ∈ A1 ∨ e ∈ B1) ∧ f ∈ U1 := by
    rcases hcov f with hf | hf | hf
    · exact ⟨U, A, B, hU, hA, hB, hcov, hf⟩
    · exact ⟨A, U, B, hA, hU, hB, fun e => by rcases hcov e with h | h | h <;> tauto, hf⟩
    · exact ⟨B, A, U, hB, hA, hU, fun e => by rcases hcov e with h | h | h <;> tauto, hf⟩
  obtain ⟨U1, A1, B1, hU1, hA1, hB1, hcov1, hf1⟩ := hstep1
  -- Step 2: adjust `A1, B1` by XOR with `U1` to get ANY target `(true, x, y)`.
  have hmatch_first : ∀ x y : Bool,
      ∃ U' A' B' : Finset E, IsEven ends U' ∧ IsEven ends A' ∧ IsEven ends B' ∧
        (∀ e : E, e ∈ U' ∨ e ∈ A' ∨ e ∈ B') ∧
        (decide (f ∈ U') = true) ∧ (decide (f ∈ A') = x) ∧ (decide (f ∈ B') = y) := by
    intro x y
    let A2 := if decide (f ∈ A1) = x then A1 else symmDiff A1 U1
    let B2 := if decide (f ∈ B1) = y then B1 else symmDiff B1 U1
    refine ⟨U1, A2, B2, hU1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [A2]; split_ifs; exact hA1; exact isEven_symmDiff ends hA1 hU1
    · dsimp only [B2]; split_ifs; exact hB1; exact isEven_symmDiff ends hB1 hU1
    · intro e
      by_cases heU : e ∈ U1
      · exact Or.inl heU
      · rcases hcov1 e with h | h | h
        · exact (heU h).elim
        · refine Or.inr (Or.inl ?_)
          dsimp only [A2]; split_ifs
          · exact h
          · exact mem_symmDiff.mpr (Or.inl ⟨h, heU⟩)
        · refine Or.inr (Or.inr ?_)
          dsimp only [B2]; split_ifs
          · exact h
          · exact mem_symmDiff.mpr (Or.inl ⟨h, heU⟩)
    · simp [hf1]
    · dsimp only [A2]
      by_cases hx : decide (f ∈ A1) = x
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        cases x <;> simp_all [mem_symmDiff]
    · dsimp only [B2]
      by_cases hy : decide (f ∈ B1) = y
      · simp [hy]
      · simp only [hy, ↓reduceIte]
        cases y <;> simp_all [mem_symmDiff]
  -- Step 3: permute coordinates back to match `(bU, bA, bB)`.
  rcases hnz with rfl | rfl | rfl
  · exact hmatch_first bA bB
  · obtain ⟨U', A', B', hU', hA', hB', hc', m1, m2, m3⟩ := hmatch_first bU bB
    exact ⟨A', U', B', hA', hU', hB', fun e => by rcases hc' e with h | h | h <;> tauto, m2, m1, m3⟩
  · obtain ⟨U', A', B', hU', hA', hB', hc', m1, m2, m3⟩ := hmatch_first bA bU
    exact ⟨B', A', U', hB', hA', hU', fun e => by rcases hc' e with h | h | h <;> tauto, m3, m2, m1⟩

/-- Adjust a 3-even-subgraph cover `(U, A, B)` keeping `U` fixed (when `f ∈ U`), to match `(true, bA, bB)`. -/
private lemma align_cover_fixedU {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    (ends : E → Sym2 V) (f : E) (U A B : Finset E)
    (hU : IsEven ends U) (hA : IsEven ends A) (hB : IsEven ends B)
    (hcov : ∀ e : E, e ∈ U ∨ e ∈ A ∨ e ∈ B) (hfU : f ∈ U) (bA bB : Bool) :
    ∃ A' B' : Finset E, IsEven ends A' ∧ IsEven ends B' ∧
      (∀ e : E, e ∈ U ∨ e ∈ A' ∨ e ∈ B') ∧
      (decide (f ∈ A') = bA) ∧ (decide (f ∈ B') = bB) := by
  let A2 := if decide (f ∈ A) = bA then A else symmDiff A U
  let B2 := if decide (f ∈ B) = bB then B else symmDiff B U
  refine ⟨A2, B2, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [A2]; split_ifs; exact hA; exact isEven_symmDiff ends hA hU
  · dsimp only [B2]; split_ifs; exact hB; exact isEven_symmDiff ends hB hU
  · intro e
    by_cases heU : e ∈ U
    · exact Or.inl heU
    · rcases hcov e with h | h | h
      · exact (heU h).elim
      · refine Or.inr (Or.inl ?_); dsimp only [A2]; split_ifs
        · exact h
        · exact mem_symmDiff.mpr (Or.inl ⟨h, heU⟩)
      · refine Or.inr (Or.inr ?_); dsimp only [B2]; split_ifs
        · exact h
        · exact mem_symmDiff.mpr (Or.inl ⟨h, heU⟩)
  · dsimp only [A2]
    by_cases hx : decide (f ∈ A) = bA
    · simp [hx]
    · simp only [hx, ↓reduceIte]; cases bA <;> simp_all [mem_symmDiff]
  · dsimp only [B2]
    by_cases hy : decide (f ∈ B) = bB
    · simp [hy]
    · simp only [hy, ↓reduceIte]; cases bB <;> simp_all [mem_symmDiff]

/-- Bridgeless implies no cut of size 1. -/
private lemma cut_card_ne_one {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (l r : E → V) (hend : ∀ e, ends e = s(l e, r e))
    (hbr : Bridgeless ends) (W : Finset V) :
    (cutEdges l r W).card ≠ 1 := by
  intro h1
  obtain ⟨e, he_eq⟩ := card_eq_one.mp h1
  have he : e ∈ cutEdges l r W := by rw [he_eq]; exact mem_singleton_self e
  have hrtg := hbr e (l e) (r e) (hend e)
  have hsame : l e ∈ W ↔ r e ∈ W := by
    suffices ∀ u v, Relation.ReflTransGen (fun a b => ∃ e', e' ≠ e ∧ ends e' = s(a, b)) u v →
        (u ∈ W ↔ v ∈ W) from this (l e) (r e) hrtg
    intro u v h
    induction h with
    | refl => exact Iff.rfl
    | @tail a b _ hab ih =>
      obtain ⟨e', he'ne, he'end⟩ := hab
      have he'not : e' ∉ cutEdges l r W := by
        rw [he_eq, mem_singleton]; exact he'ne
      have hpair : (l e' = a ∧ r e' = b) ∨ (l e' = b ∧ r e' = a) := by
        rw [hend] at he'end; exact Sym2.eq_iff.mp he'end
      have hab_iff : a ∈ W ↔ b ∈ W := by
        simp only [cutEdges, mem_filter, mem_univ, true_and] at he'not
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      exact ih.trans hab_iff
  rcases (mem_filter.mp he).2 with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · exact hr (hsame.mp hl)
  · exact hl (hsame.mpr hr)

/-- Helper for 2-edge-cut splitting: in a bridgeless cubic graph, if `cutEdges W = {e1, e2}`,
the two endpoints of `e1, e2` in `W` are distinct. -/
private lemma two_cut_distinct_ends {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (l r : E → V) (hend : ∀ e, ends e = s(l e, r e))
    (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hcub : ∀ v, (univ.filter fun e => v ∈ ends e).card = 3)
    (hbr : Bridgeless ends)
    (W : Finset V) (e1 e2 : E) (hne12 : e1 ≠ e2) (hcut : cutEdges l r W = {e1, e2})
    (u1 u2 : V) (hu1W : u1 ∈ W) (hu2W : u2 ∈ W) (hu1 : u1 ∈ ends e1) (hu2 : u2 ∈ ends e2) :
    u1 ≠ u2 := by
  intro heq
  subst heq
  have he1_in : e1 ∈ univ.filter fun e => u1 ∈ ends e := mem_filter.mpr ⟨mem_univ _, hu1⟩
  have he2_in : e2 ∈ univ.filter fun e => u1 ∈ ends e := mem_filter.mpr ⟨mem_univ _, hu2⟩
  let S := (univ.filter fun e => u1 ∈ ends e) \ {e1, e2}
  have hScard : S.card = 1 := by
    have hsub : ({e1, e2} : Finset E) ⊆ univ.filter fun e => u1 ∈ ends e := by
      intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    rw [card_sdiff_of_subset hsub, hcub u1, card_pair hne12]
  obtain ⟨e3, he3_eq⟩ := card_eq_one.mp hScard
  have he3_mem : e3 ∈ S := by rw [he3_eq]; exact mem_singleton_self e3
  have he3_inc : u1 ∈ ends e3 := (mem_filter.mp (mem_sdiff.mp he3_mem).1).2
  have he3_ne1 : e3 ≠ e1 := fun h => (mem_sdiff.mp he3_mem).2 (by simp [h])
  have he3_ne2 : e3 ≠ e2 := fun h => (mem_sdiff.mp he3_mem).2 (by simp [h])
  have he3_notcut : e3 ∉ cutEdges l r W := by
    rw [hcut]; simp [he3_ne1, he3_ne2]
  have hcut_erase : cutEdges l r (W.erase u1) = {e3} := by
    have hne : ∀ e, l e ≠ r e := fun e h =>
      hloop e (by rw [hend, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
    have he1_cut : e1 ∈ cutEdges l r W := by rw [hcut]; simp
    have he2_cut : e2 ∈ cutEdges l r W := by rw [hcut]; simp
    ext e
    simp only [cutEdges, mem_filter, mem_univ, true_and, mem_erase, mem_singleton]
    constructor
    · intro he
      by_cases hu1e : u1 ∈ ends e
      · have hmem : e ∈ ({e1, e2, e3} : Finset E) := by
          by_cases h12 : e ∈ ({e1, e2} : Finset E)
          · simp only [mem_insert, mem_singleton] at h12 ⊢; tauto
          · have : e ∈ S := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hu1e⟩, h12⟩
            rw [he3_eq, mem_singleton] at this; simp [this]
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · rcases (mem_filter.mp he1_cut).2 with ⟨hl, hr⟩ | ⟨hr, hl⟩
          · have : l e = u1 := by
              rw [hend, Sym2.mem_iff] at hu1
              rcases hu1 with h | h
              · exact h.symm
              · exact (hr (h ▸ hu1W)).elim
            rcases he with ⟨⟨h, _⟩, _⟩ | ⟨⟨_, h⟩, _⟩ <;> [exact (h this).elim; exact (hr h).elim]
          · have : r e = u1 := by
              rw [hend, Sym2.mem_iff] at hu1
              rcases hu1 with h | h
              · exact (hl (h ▸ hu1W)).elim
              · exact h.symm
            rcases he with ⟨⟨_, h⟩, _⟩ | ⟨⟨h, _⟩, _⟩ <;> [exact (hl h).elim; exact (h this).elim]
        · rcases (mem_filter.mp he2_cut).2 with ⟨hl, hr⟩ | ⟨hr, hl⟩
          · have : l e = u1 := by
              rw [hend, Sym2.mem_iff] at hu2
              rcases hu2 with h | h
              · exact h.symm
              · exact (hr (h ▸ hu1W)).elim
            rcases he with ⟨⟨h, _⟩, _⟩ | ⟨⟨_, h⟩, _⟩ <;> [exact (h this).elim; exact (hr h).elim]
          · have : r e = u1 := by
              rw [hend, Sym2.mem_iff] at hu2
              rcases hu2 with h | h
              · exact (hl (h ▸ hu1W)).elim
              · exact h.symm
            rcases he with ⟨⟨_, h⟩, _⟩ | ⟨⟨h, _⟩, _⟩ <;> [exact (hl h).elim; exact (h this).elim]
        · rfl
      · rw [hend, Sym2.mem_iff, not_or] at hu1e
        have hcutW : e ∈ cutEdges l r W := by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rcases he with ⟨⟨_, hl⟩, hr⟩ | ⟨⟨_, hr⟩, hl⟩
          · exact Or.inl ⟨hl, fun h => hr ⟨Ne.symm hu1e.2, h⟩⟩
          · exact Or.inr ⟨hr, fun h => hl ⟨Ne.symm hu1e.1, h⟩⟩
        rw [hcut, mem_insert, mem_singleton] at hcutW
        rcases hcutW with rfl | rfl
        · exact (hu1e.1 (by rw [hend, Sym2.mem_iff] at hu1; rcases hu1 with h | h; exact h; exact (hu1e.2 h).elim)).elim
        · exact (hu1e.1 (by rw [hend, Sym2.mem_iff] at hu2; rcases hu2 with h | h; exact h; exact (hu1e.2 h).elim)).elim
    · rintro rfl
      rw [hend, Sym2.mem_iff] at he3_inc
      simp only [cutEdges, mem_filter, mem_univ, true_and] at he3_notcut
      rcases he3_inc with hl | hr
      · refine Or.inr ⟨⟨(hne e).symm.trans_eq hl.symm, ?_⟩, fun h => h.1 hl.symm⟩
        by_contra hrW
        exact he3_notcut (Or.inl ⟨hl ▸ hu1W, hrW⟩)
      · refine Or.inl ⟨⟨(hne e).trans_eq hr.symm, ?_⟩, fun h => h.1 hr.symm⟩
        by_contra hlW
        exact he3_notcut (Or.inr ⟨hr ▸ hu1W, hlW⟩)
  exact cut_card_ne_one ends l r hend hbr (W.erase u1) (by rw [hcut_erase, card_singleton])

/-- Case A of `exists_cover_strong`: disconnected cut (`cutEdges l r W = ∅`). -/
private lemma exists_cover_strong_0cut {N : ℕ}
    (ih : ∀ m < N, ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E],
      Fintype.card V = m →
      ∀ (ends : E → Sym2 V) (l r : E → V), (∀ e, ends e = s(l e, r e)) →
      (∀ e, ¬ (ends e).IsDiag) →
      (∀ v, (univ.filter fun e => v ∈ ends e).card = 3) →
      Bridgeless ends →
      ∀ C : Finset E, (C = ∅ ∨ IsCircuit ends C) →
      ∃ U A B : Finset E, C ⊆ U ∧ IsEven ends U ∧ IsEven ends A ∧ IsEven ends B ∧
        ∀ e : E, e ∈ U ∨ e ∈ A ∨ e ∈ B)
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (l r : E → V) (hend : ∀ e, ends e = s(l e, r e))
    (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hcub : ∀ v, (univ.filter fun e => v ∈ ends e).card = 3)
    (hbr : Bridgeless ends)
    (C : Finset E) (hC : C = ∅ ∨ IsCircuit ends C)
    (W : Finset V) (hWltN : W.card < N) (hWcltN : Wᶜ.card < N)
    (hcut0 : (cutEdges l r W).card = 0) :
    ∃ U A B : Finset E, C ⊆ U ∧ IsEven ends U ∧ IsEven ends A ∧ IsEven ends B ∧
      ∀ e : E, e ∈ U ∨ e ∈ A ∨ e ∈ B := by
      have hcutE : cutEdges l r W = ∅ := card_eq_zero.mp hcut0
      have hlr_iff : ∀ e : E, l e ∈ W ↔ r e ∈ W := by
        intro e
        have hnot : e ∉ cutEdges l r W := by rw [hcutE]; simp
        simp only [cutEdges, mem_filter, mem_univ, true_and] at hnot
        tauto
      let V1 := {v : V // v ∈ W}
      let V2 := {v : V // v ∈ Wᶜ}
      let E1 := {e : E // l e ∈ W}
      let E2 := {e : E // l e ∉ W}
      let l1 : E1 → V1 := fun e => ⟨l e.1, e.2⟩
      let r1 : E1 → V1 := fun e => ⟨r e.1, (hlr_iff e.1).mp e.2⟩
      let ends1 : E1 → Sym2 V1 := fun e => s(l1 e, r1 e)
      let l2 : E2 → V2 := fun e => ⟨l e.1, mem_compl.mpr e.2⟩
      let r2 : E2 → V2 := fun e => ⟨r e.1, mem_compl.mpr (mt (hlr_iff e.1).mpr e.2)⟩
      let ends2 : E2 → Sym2 V2 := fun e => s(l2 e, r2 e)
      have hloop1 : ∀ e : E1, ¬ (ends1 e).IsDiag := fun e h => by
        rw [Sym2.mk_isDiag_iff] at h
        exact hloop e.1 (by rw [hend, Subtype.mk.inj h]; exact Sym2.mk_isDiag_iff.mpr rfl)
      have hloop2 : ∀ e : E2, ¬ (ends2 e).IsDiag := fun e h => by
        rw [Sym2.mk_isDiag_iff] at h
        exact hloop e.1 (by rw [hend, Subtype.mk.inj h]; exact Sym2.mk_isDiag_iff.mpr rfl)
      have hcub1 : ∀ v : V1, (univ.filter fun e : E1 => v ∈ ends1 e).card = 3 := by
        intro v
        rw [← hcub v.1]
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he
          have hv := (mem_filter.mp he).2
          rw [Sym2.mem_iff] at hv
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [hend, Sym2.mem_iff]
          exact hv.imp (congrArg Subtype.val) (congrArg Subtype.val)
        · intro a _ b _ h; exact Subtype.ext h
        · intro e he
          have hv := (mem_filter.mp he).2
          rw [hend, Sym2.mem_iff] at hv
          have hlW : l e ∈ W := by
            rcases hv with h | h
            · exact h ▸ v.2
            · exact (hlr_iff e).mpr (h ▸ v.2)
          refine ⟨⟨e, hlW⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
          rw [Sym2.mem_iff]
          exact hv.imp Subtype.ext Subtype.ext
      have hcub2 : ∀ v : V2, (univ.filter fun e : E2 => v ∈ ends2 e).card = 3 := by
        intro v
        rw [← hcub v.1]
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he
          have hv := (mem_filter.mp he).2
          rw [Sym2.mem_iff] at hv
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [hend, Sym2.mem_iff]
          exact hv.imp (congrArg Subtype.val) (congrArg Subtype.val)
        · intro a _ b _ h; exact Subtype.ext h
        · intro e he
          have hv := (mem_filter.mp he).2
          rw [hend, Sym2.mem_iff] at hv
          have hlW : l e ∉ W := by
            rcases hv with h | h
            · exact mem_compl.mp (h ▸ v.2)
            · exact mt (hlr_iff e).mp (mem_compl.mp (h ▸ v.2))
          refine ⟨⟨e, hlW⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
          rw [Sym2.mem_iff]
          exact hv.imp Subtype.ext Subtype.ext
      have hbr1 : Bridgeless ends1 := by
        intro e u v huv
        have huv' : ends e.1 = s(u.1, v.1) := by
          have := Sym2.eq_iff.mp huv
          rw [hend]; rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← congrArg Subtype.val h1, ← congrArg Subtype.val h2]
          · rw [← congrArg Subtype.val h1, ← congrArg Subtype.val h2, Sym2.eq_swap]
        have hrtg := hbr e.1 u.1 v.1 huv'
        suffices ∀ (a b : V) (ha : a ∈ W) (hb : b ∈ W),
            Relation.ReflTransGen (fun x y => ∃ e', e' ≠ e.1 ∧ ends e' = s(x, y)) a b →
            Relation.ReflTransGen (fun x y : V1 => ∃ e' : E1, e' ≠ e ∧ ends1 e' = s(x, y)) ⟨a, ha⟩ ⟨b, hb⟩ by
          exact this u.1 v.1 u.2 v.2 hrtg
        intro a b ha hb h
        induction h with
        | refl => exact .refl
        | @tail x y _ hxy ih =>
          obtain ⟨e', he'ne, he'end⟩ := hxy
          have hpair : (l e' = x ∧ r e' = y) ∨ (l e' = y ∧ r e' = x) := by
            rw [hend] at he'end; exact Sym2.eq_iff.mp he'end
          have hxW : x ∈ W := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hlr_iff e').mpr hb
            · exact (hlr_iff e').mp hb
          have hle'W : l e' ∈ W := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          refine (ih hxW).tail ⟨⟨e', hle'W⟩, fun h => he'ne (congrArg Subtype.val h), ?_⟩
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · change s(l1 ⟨e', hle'W⟩, r1 ⟨e', hle'W⟩) = s(⟨x, hxW⟩, ⟨y, hb⟩)
            rw [show l1 ⟨e', hle'W⟩ = ⟨x, hxW⟩ from Subtype.ext h1,
                show r1 ⟨e', hle'W⟩ = ⟨y, hb⟩ from Subtype.ext h2]
          · change s(l1 ⟨e', hle'W⟩, r1 ⟨e', hle'W⟩) = s(⟨x, hxW⟩, ⟨y, hb⟩)
            rw [show l1 ⟨e', hle'W⟩ = ⟨y, hb⟩ from Subtype.ext h1,
                show r1 ⟨e', hle'W⟩ = ⟨x, hxW⟩ from Subtype.ext h2, Sym2.eq_swap]
      have hbr2 : Bridgeless ends2 := by
        intro e u v huv
        have huv' : ends e.1 = s(u.1, v.1) := by
          have := Sym2.eq_iff.mp huv
          rw [hend]; rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← congrArg Subtype.val h1, ← congrArg Subtype.val h2]
          · rw [← congrArg Subtype.val h1, ← congrArg Subtype.val h2, Sym2.eq_swap]
        have hrtg := hbr e.1 u.1 v.1 huv'
        suffices ∀ (a b : V) (ha : a ∈ Wᶜ) (hb : b ∈ Wᶜ),
            Relation.ReflTransGen (fun x y => ∃ e', e' ≠ e.1 ∧ ends e' = s(x, y)) a b →
            Relation.ReflTransGen (fun x y : V2 => ∃ e' : E2, e' ≠ e ∧ ends2 e' = s(x, y)) ⟨a, ha⟩ ⟨b, hb⟩ by
          exact this u.1 v.1 u.2 v.2 hrtg
        intro a b ha hb h
        induction h with
        | refl => exact .refl
        | @tail x y _ hxy ih =>
          obtain ⟨e', he'ne, he'end⟩ := hxy
          have hpair : (l e' = x ∧ r e' = y) ∨ (l e' = y ∧ r e' = x) := by
            rw [hend] at he'end; exact Sym2.eq_iff.mp he'end
          have hxW : x ∈ Wᶜ := by
            rw [mem_compl] at hb ⊢
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact mt (hlr_iff e').mp hb
            · exact mt (hlr_iff e').mpr hb
          have hle'W : l e' ∉ W := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact mem_compl.mp hxW
            · exact mem_compl.mp hb
          refine (ih hxW).tail ⟨⟨e', hle'W⟩, fun h => he'ne (congrArg Subtype.val h), ?_⟩
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · change s(l2 ⟨e', hle'W⟩, r2 ⟨e', hle'W⟩) = s(⟨x, hxW⟩, ⟨y, hb⟩)
            rw [show l2 ⟨e', hle'W⟩ = ⟨x, hxW⟩ from Subtype.ext h1,
                show r2 ⟨e', hle'W⟩ = ⟨y, hb⟩ from Subtype.ext h2]
          · change s(l2 ⟨e', hle'W⟩, r2 ⟨e', hle'W⟩) = s(⟨x, hxW⟩, ⟨y, hb⟩)
            rw [show l2 ⟨e', hle'W⟩ = ⟨y, hb⟩ from Subtype.ext h1,
                show r2 ⟨e', hle'W⟩ = ⟨x, hxW⟩ from Subtype.ext h2, Sym2.eq_swap]
      have heven1 : ∀ B : Finset E1, IsEven ends1 B ↔ IsEven ends (B.image Subtype.val) := by
        intro B
        constructor
        · intro hB v
          by_cases hv : v ∈ W
          · have heq : ((B.image Subtype.val).filter fun e => v ∈ ends e).card =
                (B.filter fun e => ⟨v, hv⟩ ∈ ends1 e).card := by
              refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
              · obtain ⟨e', _, rfl⟩ := mem_image.mp (mem_filter.mp he).1; exact e'.2
              · intro e he
                obtain ⟨himg, hve⟩ := mem_filter.mp he
                obtain ⟨e', he'B, rfl⟩ := mem_image.mp himg
                refine mem_filter.mpr ⟨he'B, ?_⟩
                rw [hend, Sym2.mem_iff] at hve; rw [Sym2.mem_iff]
                exact hve.imp Subtype.ext Subtype.ext
              · intro a _ b _ h; exact congrArg Subtype.val h
              · intro e he
                obtain ⟨heB, hve⟩ := mem_filter.mp he
                refine ⟨e.1, mem_filter.mpr ⟨mem_image_of_mem _ heB, ?_⟩, Subtype.ext rfl⟩
                rw [Sym2.mem_iff] at hve; rw [hend, Sym2.mem_iff]
                exact hve.imp (congrArg Subtype.val) (congrArg Subtype.val)
            rw [heq]; exact hB ⟨v, hv⟩
          · have heq : (B.image Subtype.val).filter (fun e => v ∈ ends e) = ∅ := by
              ext e; simp only [mem_filter, mem_image, hend, Sym2.mem_iff, notMem_empty, iff_false]
              rintro ⟨⟨e', _, rfl⟩, rfl | rfl⟩
              · exact hv e'.2
              · exact hv ((hlr_iff e'.1).mp e'.2)
            rw [heq, card_empty]; exact Even.zero
        · intro hB v
          have heq : (B.filter fun e => v ∈ ends1 e).card =
              ((B.image Subtype.val).filter fun e => v.1 ∈ ends e).card := by
            refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
            · intro e he
              obtain ⟨heB, hve⟩ := mem_filter.mp he
              refine mem_filter.mpr ⟨mem_image_of_mem _ heB, ?_⟩
              rw [Sym2.mem_iff] at hve; rw [hend, Sym2.mem_iff]
              exact hve.imp (congrArg Subtype.val) (congrArg Subtype.val)
            · intro a _ b _ h; exact Subtype.ext h
            · intro e he
              obtain ⟨himg, hve⟩ := mem_filter.mp he
              obtain ⟨e', he'B, rfl⟩ := mem_image.mp himg
              refine ⟨e', mem_filter.mpr ⟨he'B, ?_⟩, rfl⟩
              rw [hend, Sym2.mem_iff] at hve; rw [Sym2.mem_iff]
              exact hve.imp Subtype.ext Subtype.ext
          rw [heq]; exact hB v.1
      have heven2 : ∀ B : Finset E2, IsEven ends2 B ↔ IsEven ends (B.image Subtype.val) := by
        intro B
        constructor
        · intro hB v
          by_cases hv : v ∈ Wᶜ
          · have heq : ((B.image Subtype.val).filter fun e => v ∈ ends e).card =
                (B.filter fun e => ⟨v, hv⟩ ∈ ends2 e).card := by
              refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
              · obtain ⟨e', _, rfl⟩ := mem_image.mp (mem_filter.mp he).1; exact e'.2
              · intro e he
                obtain ⟨himg, hve⟩ := mem_filter.mp he
                obtain ⟨e', he'B, rfl⟩ := mem_image.mp himg
                refine mem_filter.mpr ⟨he'B, ?_⟩
                rw [hend, Sym2.mem_iff] at hve; rw [Sym2.mem_iff]
                exact hve.imp Subtype.ext Subtype.ext
              · intro a _ b _ h; exact congrArg Subtype.val h
              · intro e he
                obtain ⟨heB, hve⟩ := mem_filter.mp he
                refine ⟨e.1, mem_filter.mpr ⟨mem_image_of_mem _ heB, ?_⟩, Subtype.ext rfl⟩
                rw [Sym2.mem_iff] at hve; rw [hend, Sym2.mem_iff]
                exact hve.imp (congrArg Subtype.val) (congrArg Subtype.val)
            rw [heq]; exact hB ⟨v, hv⟩
          · have heq : (B.image Subtype.val).filter (fun e => v ∈ ends e) = ∅ := by
              ext e; simp only [mem_filter, mem_image, hend, Sym2.mem_iff, notMem_empty, iff_false]
              rintro ⟨⟨e', _, rfl⟩, rfl | rfl⟩
              · exact e'.2 (by simpa using hv)
              · exact (mt (hlr_iff e'.1).mpr e'.2) (by simpa using hv)
            rw [heq, card_empty]; exact Even.zero
        · intro hB v
          have heq : (B.filter fun e => v ∈ ends2 e).card =
              ((B.image Subtype.val).filter fun e => v.1 ∈ ends e).card := by
            refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
            · intro e he
              obtain ⟨heB, hve⟩ := mem_filter.mp he
              refine mem_filter.mpr ⟨mem_image_of_mem _ heB, ?_⟩
              rw [Sym2.mem_iff] at hve; rw [hend, Sym2.mem_iff]
              exact hve.imp (congrArg Subtype.val) (congrArg Subtype.val)
            · intro a _ b _ h; exact Subtype.ext h
            · intro e he
              obtain ⟨himg, hve⟩ := mem_filter.mp he
              obtain ⟨e', he'B, rfl⟩ := mem_image.mp himg
              refine ⟨e', mem_filter.mpr ⟨he'B, ?_⟩, rfl⟩
              rw [hend, Sym2.mem_iff] at hve; rw [Sym2.mem_iff]
              exact hve.imp Subtype.ext Subtype.ext
          rw [heq]; exact hB v.1
      let C1 : Finset E1 := univ.filter fun e => e.1 ∈ C
      let C2 : Finset E2 := univ.filter fun e => e.1 ∈ C
      have hC12 : (C1 = ∅ ∨ IsCircuit ends1 C1) ∧ (C2 = ∅ ∨ IsCircuit ends2 C2) := by
        rcases hC with rfl | hCc
        · exact ⟨Or.inl (by simp [C1]), Or.inl (by simp [C2])⟩
        · have hdis : ∀ e ∈ C, l e ∈ W ↔ C1.Nonempty := by
            have hnotboth : ¬ (C1.Nonempty ∧ C2.Nonempty) := by
              rintro ⟨⟨e1, he1⟩, ⟨e2, he2⟩⟩
              have h2 := two_le_cutEdges_circuit ends l r hend hloop C hCc W
                ⟨e1.1, (mem_filter.mp he1).2, Or.inl e1.2⟩
                ⟨e2.1, (mem_filter.mp he2).2, Or.inl e2.2⟩
              rw [hcutE, empty_inter, card_empty] at h2; omega
            intro e heC
            constructor
            · intro hW'; exact ⟨⟨e, hW'⟩, mem_filter.mpr ⟨mem_univ _, heC⟩⟩
            · intro h1; by_contra hnW
              exact hnotboth ⟨h1, ⟨⟨e, hnW⟩, mem_filter.mpr ⟨mem_univ _, heC⟩⟩⟩
          by_cases h1 : C1.Nonempty
          · have hC1_img : C1.image Subtype.val = C := by
              ext e; simp only [C1, mem_image, mem_filter, mem_univ, true_and]
              constructor
              · rintro ⟨_, he', rfl⟩; exact he'
              · intro he; exact ⟨⟨e, (hdis e he).mpr h1⟩, he, rfl⟩
            have hC2_empty : C2 = ∅ := by
              ext e; simp only [C2, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
              intro heC; exact e.2 ((hdis e.1 heC).mpr h1)
            refine ⟨Or.inr ⟨h1, (heven1 C1).mpr (hC1_img.symm ▸ hCc.2.1), ?_⟩, Or.inl hC2_empty⟩
            intro B hB hBne hBev
            have himg := hCc.2.2 (B.image Subtype.val) (hC1_img ▸ Finset.image_subset_image hB)
              (hBne.image _) ((heven1 B).mp hBev)
            ext e; constructor
            · exact fun h => hB h
            · intro he
              have : e.1 ∈ B.image Subtype.val := himg.symm ▸ (mem_filter.mp he).2
              obtain ⟨e', he'B, heq⟩ := mem_image.mp this
              exact Subtype.ext heq ▸ he'B
          · have hC1_empty : C1 = ∅ := not_nonempty_iff_eq_empty.mp h1
            have hC2_img : C2.image Subtype.val = C := by
              ext e; simp only [C2, mem_image, mem_filter, mem_univ, true_and]
              constructor
              · rintro ⟨_, he', rfl⟩; exact he'
              · intro he; exact ⟨⟨e, fun hW' => h1 ⟨⟨e, hW'⟩, mem_filter.mpr ⟨mem_univ _, he⟩⟩⟩, he, rfl⟩
            have hC2_ne : C2.Nonempty := by
              obtain ⟨e, heC⟩ := hCc.1
              have hnW : l e ∉ W := fun hW' => h1 ⟨⟨e, hW'⟩, mem_filter.mpr ⟨mem_univ _, heC⟩⟩
              exact ⟨⟨e, hnW⟩, mem_filter.mpr ⟨mem_univ _, heC⟩⟩
            refine ⟨Or.inl hC1_empty, Or.inr ⟨hC2_ne, (heven2 C2).mpr (hC2_img.symm ▸ hCc.2.1), ?_⟩⟩
            intro B hB hBne hBev
            have himg := hCc.2.2 (B.image Subtype.val) (hC2_img ▸ Finset.image_subset_image hB)
              (hBne.image _) ((heven2 B).mp hBev)
            ext e; constructor
            · exact fun h => hB h
            · intro he
              have : e.1 ∈ B.image Subtype.val := himg.symm ▸ (mem_filter.mp he).2
              obtain ⟨e', he'B, heq⟩ := mem_image.mp this
              exact Subtype.ext heq ▸ he'B
      obtain ⟨U1, A1, B1, hCU1, hU1, hA1, hB1, hcov1⟩ := ih W.card hWltN V1 E1 (Fintype.card_coe W)
        ends1 l1 r1 (fun _ => rfl) hloop1 hcub1 hbr1 C1 hC12.1
      obtain ⟨U2, A2, B2, hCU2, hU2, hA2, hB2, hcov2⟩ := ih Wᶜ.card hWcltN V2 E2 (Fintype.card_coe Wᶜ)
        ends2 l2 r2 (fun _ => rfl) hloop2 hcub2 hbr2 C2 hC12.2
      have hunion_even : ∀ (X1 : Finset E1) (X2 : Finset E2),
          IsEven ends1 X1 → IsEven ends2 X2 →
          IsEven ends (X1.image Subtype.val ∪ X2.image Subtype.val) := by
        intro X1 X2 h1 h2
        have hdis : Disjoint (X1.image Subtype.val) (X2.image Subtype.val) := by
          rw [disjoint_left]
          intro e he1 he2
          obtain ⟨a, _, rfl⟩ := mem_image.mp he1
          obtain ⟨b, _, hab⟩ := mem_image.mp he2
          exact b.2 (hab ▸ a.2)
        have heq : X1.image Subtype.val ∪ X2.image Subtype.val =
            symmDiff (X1.image Subtype.val) (X2.image Subtype.val) := by
          ext e; simp only [mem_union, mem_symmDiff]
          constructor
          · rintro (h | h)
            · exact Or.inl ⟨h, disjoint_left.mp hdis h⟩
            · exact Or.inr ⟨h, disjoint_right.mp hdis h⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact Or.inl h; exact Or.inr h]
        rw [heq]
        exact isEven_symmDiff ends ((heven1 X1).mp h1) ((heven2 X2).mp h2)
      refine ⟨U1.image Subtype.val ∪ U2.image Subtype.val,
        A1.image Subtype.val ∪ A2.image Subtype.val,
        B1.image Subtype.val ∪ B2.image Subtype.val, ?_,
        hunion_even U1 U2 hU1 hU2, hunion_even A1 A2 hA1 hA2, hunion_even B1 B2 hB1 hB2, ?_⟩
      · intro e heC
        by_cases hlW : l e ∈ W
        · exact mem_union_left _ (mem_image_of_mem Subtype.val (hCU1 (mem_filter.mpr ⟨mem_univ ⟨e, hlW⟩, heC⟩)))
        · exact mem_union_right _ (mem_image_of_mem Subtype.val (hCU2 (mem_filter.mpr ⟨mem_univ ⟨e, hlW⟩, heC⟩)))
      · intro e
        by_cases hlW : l e ∈ W
        · rcases hcov1 ⟨e, hlW⟩ with h | h | h
          · exact Or.inl (mem_union_left _ (mem_image_of_mem _ h))
          · exact Or.inr (Or.inl (mem_union_left _ (mem_image_of_mem _ h)))
          · exact Or.inr (Or.inr (mem_union_left _ (mem_image_of_mem _ h)))
        · rcases hcov2 ⟨e, hlW⟩ with h | h | h
          · exact Or.inl (mem_union_right _ (mem_image_of_mem _ h))
          · exact Or.inr (Or.inl (mem_union_right _ (mem_image_of_mem _ h)))
          · exact Or.inr (Or.inr (mem_union_right _ (mem_image_of_mem _ h)))

/-- Bridgelessness of the `W`-side contracted graph across a 2-edge-cut `{e1, e2}`. -/
private lemma bridgeless_2cut_in {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (l r : E → V) (hend : ∀ e, ends e = s(l e, r e))
    (hbr : Bridgeless ends) (W : Finset V) (e1 e2 : E) (hne12 : e1 ≠ e2)
    (u1 w1 u2 w2 : V) (hu1W : u1 ∈ W ∧ w1 ∈ Wᶜ ∧ ends e1 = s(u1, w1))
    (hu2W : u2 ∈ W ∧ w2 ∈ Wᶜ ∧ ends e2 = s(u2, w2))
    (hlr_noncut : ∀ e : E, e ≠ e1 → e ≠ e2 → (l e ∈ W ↔ r e ∈ W))
    (hE1i_ne : ∀ e : {e : E // l e ∈ W ∧ r e ∈ W}, e.1 ≠ e1 ∧ e.1 ≠ e2) :
    Bridgeless (fun e : {e : E // l e ∈ W ∧ r e ∈ W} ⊕ Unit =>
      s((match e with | .inl e' => (⟨l e'.1, e'.2.1⟩ : {v : V // v ∈ W}) | .inr () => ⟨u1, hu1W.1⟩),
        (match e with | .inl e' => (⟨r e'.1, e'.2.2⟩ : {v : V // v ∈ W}) | .inr () => ⟨u2, hu2W.1⟩))) := by
  let V1 := {v : V // v ∈ W}
  let E1 := {e : E // l e ∈ W ∧ r e ∈ W} ⊕ Unit
  let l1 : E1 → V1 := fun e => match e with
    | .inl e' => ⟨l e'.1, e'.2.1⟩
    | .inr () => ⟨u1, hu1W.1⟩
  let r1 : E1 → V1 := fun e => match e with
    | .inl e' => ⟨r e'.1, e'.2.2⟩
    | .inr () => ⟨u2, hu2W.1⟩
  let ends1 : E1 → Sym2 V1 := fun e => s(l1 e, r1 e)
  change Bridgeless ends1
  intro e u v huv
  by_contra hnr
  let R1 := fun a b : V1 => ∃ e' : E1, e' ≠ e ∧ ends1 e' = s(a, b)
  let T1 : Finset V1 := univ.filter fun x => Relation.ReflTransGen R1 u x
  have huT : u ∈ T1 := mem_filter.mpr ⟨mem_univ _, .refl⟩
  have hvT : v ∉ T1 := fun h => hnr (mem_filter.mp h).2
  have hcut1 : cutEdges l1 r1 T1 = {e} := by
    ext e'
    simp only [cutEdges, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hce
      by_contra hne
      rcases hce with ⟨hl, hr⟩ | ⟨hr, hl⟩
      · exact hr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2.tail ⟨e', hne, rfl⟩⟩)
      · exact hl (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2.tail ⟨e', hne, Sym2.eq_swap⟩⟩)
    · rintro rfl
      rcases Sym2.eq_iff.mp huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1 ▸ huT, h2 ▸ hvT⟩
      · exact Or.inr ⟨h2 ▸ huT, h1 ▸ hvT⟩
  let T : Finset V := T1.image Subtype.val
  have hTW : T ⊆ W := fun x hx => by obtain ⟨a, _, rfl⟩ := mem_image.mp hx; exact a.2
  have hT_iff : ∀ a : V1, a.1 ∈ T ↔ a ∈ T1 := fun a => by
    simp only [T, mem_image]
    exact ⟨fun ⟨b, hb, hba⟩ => Subtype.ext hba ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩
  cases e with
  | inr unit_e =>
    cases unit_e
    have hu12_sep : (u1 ∈ T ∧ u2 ∉ T) ∨ (u2 ∈ T ∧ u1 ∉ T) := by
      have hmem : (.inr () : E1) ∈ cutEdges l1 r1 T1 := by rw [hcut1]; simp
      rcases (mem_filter.mp hmem).2 with ⟨hl, hr⟩ | ⟨hr, hl⟩
      · exact Or.inl ⟨(hT_iff ⟨u1, hu1W.1⟩).mpr hl, mt (hT_iff ⟨u2, hu2W.1⟩).mp hr⟩
      · exact Or.inr ⟨(hT_iff ⟨u2, hu2W.1⟩).mpr hr, mt (hT_iff ⟨u1, hu1W.1⟩).mp hl⟩
    have hcut_G : cutEdges l r T = if u1 ∈ T then {e1} else {e2} := by
      ext f
      have hf1 : f = e1 → (f ∈ cutEdges l r T ↔ u1 ∈ T) := by
        rintro rfl
        have hw1nT : w1 ∉ T := fun h => (mem_compl.mp hu1W.2.1) (hTW h)
        have he1eq := hu1W.2.2; rw [hend] at he1eq
        simp only [cutEdges, mem_filter, mem_univ, true_and]
        rcases Sym2.eq_iff.mp he1eq with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · rw [hl, hr]; simp [hw1nT]
        · rw [hl, hr]; simp [hw1nT]
      have hf2 : f = e2 → (f ∈ cutEdges l r T ↔ u2 ∈ T) := by
        rintro rfl
        have hw2nT : w2 ∉ T := fun h => (mem_compl.mp hu2W.2.1) (hTW h)
        have he2eq := hu2W.2.2; rw [hend] at he2eq
        simp only [cutEdges, mem_filter, mem_univ, true_and]
        rcases Sym2.eq_iff.mp he2eq with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · rw [hl, hr]; simp [hw2nT]
        · rw [hl, hr]; simp [hw2nT]
      by_cases h1 : f = e1
      · rw [hf1 h1]; split_ifs with hu <;> simp [h1, hne12, hu]
      · by_cases h2 : f = e2
        · rw [hf2 h2]
          rcases hu12_sep with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [h2, hne12.symm, ha, hb]
        · have hnot : f ∉ cutEdges l r T := by
            intro hcf
            have hlrW : l f ∈ W ∧ r f ∈ W := by
              rcases (mem_filter.mp hcf).2 with ⟨hl, _⟩ | ⟨hr, _⟩
              · exact ⟨hTW hl, (hlr_noncut f h1 h2).mp (hTW hl)⟩
              · exact ⟨(hlr_noncut f h1 h2).mpr (hTW hr), hTW hr⟩
            have hmem1 : (.inl ⟨f, hlrW⟩ : E1) ∈ cutEdges l1 r1 T1 := by
              refine mem_filter.mpr ⟨mem_univ _, ?_⟩
              rcases (mem_filter.mp hcf).2 with ⟨hl, hr⟩ | ⟨hr, hl⟩
              · exact Or.inl ⟨(hT_iff ⟨l f, hlrW.1⟩).mp hl, mt (hT_iff ⟨r f, hlrW.2⟩).mpr hr⟩
              · exact Or.inr ⟨(hT_iff ⟨r f, hlrW.2⟩).mp hr, mt (hT_iff ⟨l f, hlrW.1⟩).mpr hl⟩
            rw [hcut1, mem_singleton] at hmem1
            cases hmem1
          split_ifs <;> simp [hnot, h1, h2]
    apply cut_card_ne_one ends l r hend hbr T
    rw [hcut_G]; split_ifs <;> simp
  | inl e' =>
    have hu12_same : u1 ∈ T ↔ u2 ∈ T := by
      have hnot : (.inr () : E1) ∉ cutEdges l1 r1 T1 := by rw [hcut1]; simp
      simp only [cutEdges, mem_filter, mem_univ, true_and] at hnot
      rw [hT_iff ⟨u1, hu1W.1⟩, hT_iff ⟨u2, hu2W.1⟩]
      tauto
    by_cases hu1T : u1 ∈ T
    · have hu2T : u2 ∈ T := hu12_same.mp hu1T
      have hcut_G : cutEdges l r (T ∪ Wᶜ) = {e'.1} := by
        ext f
        by_cases h1 : f = e1
        · rw [h1]
          have he1eq := hu1W.2.2; rw [hend] at he1eq
          have hne' : e1 ≠ e'.1 := (hE1i_ne e').1.symm
          simp only [cutEdges, mem_filter, mem_univ, true_and, mem_union, mem_singleton, hne', iff_false]
          rcases Sym2.eq_iff.mp he1eq with ⟨hl, hr⟩ | ⟨hl, hr⟩
          · rw [hl, hr]; simp [hu1T, hu1W.2.1]
          · rw [hl, hr]; simp [hu1T, hu1W.2.1]
        · by_cases h2 : f = e2
          · rw [h2]
            have he2eq := hu2W.2.2; rw [hend] at he2eq
            have hne' : e2 ≠ e'.1 := (hE1i_ne e').2.symm
            simp only [cutEdges, mem_filter, mem_univ, true_and, mem_union, mem_singleton, hne', iff_false]
            rcases Sym2.eq_iff.mp he2eq with ⟨hl, hr⟩ | ⟨hl, hr⟩
            · rw [hl, hr]; simp [hu2T, hu2W.2.1]
            · rw [hl, hr]; simp [hu2T, hu2W.2.1]
          · by_cases hfW : l f ∈ W
            · have hlrW : l f ∈ W ∧ r f ∈ W := ⟨hfW, (hlr_noncut f h1 h2).mp hfW⟩
              have hiff : f ∈ cutEdges l r (T ∪ Wᶜ) ↔ (.inl ⟨f, hlrW⟩ : E1) ∈ cutEdges l1 r1 T1 := by
                simp only [cutEdges, mem_filter, mem_univ, true_and, mem_union, mem_compl,
                  hlrW.1, hlrW.2, not_true_eq_false, or_false]
                rw [hT_iff ⟨l f, hlrW.1⟩, hT_iff ⟨r f, hlrW.2⟩]
              rw [hiff, hcut1, mem_singleton, mem_singleton]
              exact ⟨fun h => congrArg (fun x : {e : E // l e ∈ W ∧ r e ∈ W} => x.1) (Sum.inl.inj h),
                fun h => congrArg Sum.inl (Subtype.ext h)⟩
            · have hrfW : r f ∉ W := mt (hlr_noncut f h1 h2).mpr hfW
              have hne' : f ≠ e'.1 := fun h => hfW (h ▸ e'.2.1)
              simp only [cutEdges, mem_filter, mem_univ, true_and, mem_union, mem_compl,
                hfW, hrfW, not_false_eq_true, or_true, mem_singleton, hne']
              tauto
      exact cut_card_ne_one ends l r hend hbr (T ∪ Wᶜ) (by rw [hcut_G, card_singleton])
    · have hu2T : u2 ∉ T := mt hu12_same.mpr hu1T
      have hcut_G : cutEdges l r T = {e'.1} := by
        ext f
        by_cases h1 : f = e1
        · rw [h1]
          have he1eq := hu1W.2.2; rw [hend] at he1eq
          have hne' : e1 ≠ e'.1 := (hE1i_ne e').1.symm
          have hw1nT : w1 ∉ T := fun h => (mem_compl.mp hu1W.2.1) (hTW h)
          simp only [cutEdges, mem_filter, mem_univ, true_and, mem_singleton, hne', iff_false]
          rcases Sym2.eq_iff.mp he1eq with ⟨hl, hr⟩ | ⟨hl, hr⟩
          · rw [hl, hr]; simp [hu1T, hw1nT]
          · rw [hl, hr]; simp [hu1T, hw1nT]
        · by_cases h2 : f = e2
          · rw [h2]
            have he2eq := hu2W.2.2; rw [hend] at he2eq
            have hne' : e2 ≠ e'.1 := (hE1i_ne e').2.symm
            have hw2nT : w2 ∉ T := fun h => (mem_compl.mp hu2W.2.1) (hTW h)
            simp only [cutEdges, mem_filter, mem_univ, true_and, mem_singleton, hne', iff_false]
            rcases Sym2.eq_iff.mp he2eq with ⟨hl, hr⟩ | ⟨hl, hr⟩
            · rw [hl, hr]; simp [hu2T, hw2nT]
            · rw [hl, hr]; simp [hu2T, hw2nT]
          · by_cases hfW : l f ∈ W
            · have hlrW : l f ∈ W ∧ r f ∈ W := ⟨hfW, (hlr_noncut f h1 h2).mp hfW⟩
              have hiff : f ∈ cutEdges l r T ↔ (.inl ⟨f, hlrW⟩ : E1) ∈ cutEdges l1 r1 T1 := by
                simp only [cutEdges, mem_filter, mem_univ, true_and]
                rw [hT_iff ⟨l f, hlrW.1⟩, hT_iff ⟨r f, hlrW.2⟩]
              rw [hiff, hcut1, mem_singleton, mem_singleton]
              exact ⟨fun h => congrArg (fun x : {e : E // l e ∈ W ∧ r e ∈ W} => x.1) (Sum.inl.inj h),
                fun h => congrArg Sum.inl (Subtype.ext h)⟩
            · have hrfW : r f ∉ W := mt (hlr_noncut f h1 h2).mpr hfW
              have hne' : f ≠ e'.1 := fun h => hfW (h ▸ e'.2.1)
              have hlnT : l f ∉ T := fun h => hfW (hTW h)
              have hrnT : r f ∉ T := fun h => hrfW (hTW h)
              simp [cutEdges, hlnT, hrnT, hne']
      exact cut_card_ne_one ends l r hend hbr T (by rw [hcut_G, card_singleton])

/-- Bridgelessness of the `Wᶜ`-side contracted graph across a 2-edge-cut `{e1, e2}`. -/
private lemma bridgeless_2cut_out {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (l r : E → V) (hend : ∀ e, ends e = s(l e, r e))
    (hbr : Bridgeless ends) (W : Finset V) (e1 e2 : E) (hne12 : e1 ≠ e2)
    (u1 w1 u2 w2 : V) (hu1W : u1 ∈ W ∧ w1 ∈ Wᶜ ∧ ends e1 = s(u1, w1))
    (hu2W : u2 ∈ W ∧ w2 ∈ Wᶜ ∧ ends e2 = s(u2, w2))
    (hlr_noncut : ∀ e : E, e ≠ e1 → e ≠ e2 → (l e ∈ W ↔ r e ∈ W))
    (hE2i_ne : ∀ e : {e : E // l e ∉ W ∧ r e ∉ W}, e.1 ≠ e1 ∧ e.1 ≠ e2) :
    Bridgeless (fun e : {e : E // l e ∉ W ∧ r e ∉ W} ⊕ Unit =>
      s((match e with | .inl e' => (⟨l e'.1, mem_compl.mpr e'.2.1⟩ : {v : V // v ∈ Wᶜ}) | .inr () => ⟨w1, hu1W.2.1⟩),
        (match e with | .inl e' => (⟨r e'.1, mem_compl.mpr e'.2.2⟩ : {v : V // v ∈ Wᶜ}) | .inr () => ⟨w2, hu2W.2.1⟩))) := by
  let V2 := {v : V // v ∈ Wᶜ}
  let E2 := {e : E // l e ∉ W ∧ r e ∉ W} ⊕ Unit
  let l2 : E2 → V2 := fun e => match e with
    | .inl e' => ⟨l e'.1, mem_compl.mpr e'.2.1⟩
    | .inr () => ⟨w1, hu1W.2.1⟩
  let r2 : E2 → V2 := fun e => match e with
    | .inl e' => ⟨r e'.1, mem_compl.mpr e'.2.2⟩
    | .inr () => ⟨w2, hu2W.2.1⟩
  let ends2 : E2 → Sym2 V2 := fun e => s(l2 e, r2 e)
  change Bridgeless ends2
  intro e u v huv
  by_contra hnr
  let R2 := fun a b : V2 => ∃ e' : E2, e' ≠ e ∧ ends2 e' = s(a, b)
  let T2 : Finset V2 := univ.filter fun x => Relation.ReflTransGen R2 u x
  have huT : u ∈ T2 := mem_filter.mpr ⟨mem_univ _, .refl⟩
  have hvT : v ∉ T2 := fun h => hnr (mem_filter.mp h).2
  have hcut2' : cutEdges l2 r2 T2 = {e} := by
    ext e'
    simp only [cutEdges, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hce
      by_contra hne
      rcases hce with ⟨hl, hr⟩ | ⟨hr, hl⟩
      · exact hr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2.tail ⟨e', hne, rfl⟩⟩)
      · exact hl (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2.tail ⟨e', hne, Sym2.eq_swap⟩⟩)
    · rintro rfl
      rcases Sym2.eq_iff.mp huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1 ▸ huT, h2 ▸ hvT⟩
      · exact Or.inr ⟨h2 ▸ huT, h1 ▸ hvT⟩
  let T : Finset V := T2.image Subtype.val
  have hTW : T ⊆ Wᶜ := fun x hx => by obtain ⟨a, _, rfl⟩ := mem_image.mp hx; exact a.2
  have hT_iff : ∀ a : V2, a.1 ∈ T ↔ a ∈ T2 := fun a => by
    simp only [T, mem_image]
    exact ⟨fun ⟨b, hb, hba⟩ => Subtype.ext hba ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩
  cases e with
  | inr unit_e =>
    cases unit_e
    have hw12_sep : (w1 ∈ T ∧ w2 ∉ T) ∨ (w2 ∈ T ∧ w1 ∉ T) := by
      have hmem : (.inr () : E2) ∈ cutEdges l2 r2 T2 := by rw [hcut2']; simp
      rcases (mem_filter.mp hmem).2 with ⟨hl, hr⟩ | ⟨hr, hl⟩
      · exact Or.inl ⟨(hT_iff ⟨w1, hu1W.2.1⟩).mpr hl, mt (hT_iff ⟨w2, hu2W.2.1⟩).mp hr⟩
      · exact Or.inr ⟨(hT_iff ⟨w2, hu2W.2.1⟩).mpr hr, mt (hT_iff ⟨w1, hu1W.2.1⟩).mp hl⟩
    have hcut_G : cutEdges l r T = if w1 ∈ T then {e1} else {e2} := by
      ext f
      have hf1 : f = e1 → (f ∈ cutEdges l r T ↔ w1 ∈ T) := by
        rintro rfl
        have hu1nT : u1 ∉ T := fun h => (mem_compl.mp (hTW h)) hu1W.1
        have he1eq := hu1W.2.2; rw [hend] at he1eq
        simp only [cutEdges, mem_filter, mem_univ, true_and]
        rcases Sym2.eq_iff.mp he1eq with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · rw [hl, hr]; simp [hu1nT]
        · rw [hl, hr]; simp [hu1nT]
      have hf2 : f = e2 → (f ∈ cutEdges l r T ↔ w2 ∈ T) := by
        rintro rfl
        have hu2nT : u2 ∉ T := fun h => (mem_compl.mp (hTW h)) hu2W.1
        have he2eq := hu2W.2.2; rw [hend] at he2eq
        simp only [cutEdges, mem_filter, mem_univ, true_and]
        rcases Sym2.eq_iff.mp he2eq with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · rw [hl, hr]; simp [hu2nT]
        · rw [hl, hr]; simp [hu2nT]
      by_cases h1 : f = e1
      · rw [hf1 h1]; split_ifs with hw <;> simp [h1, hne12, hw]
      · by_cases h2 : f = e2
        · rw [hf2 h2]
          rcases hw12_sep with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [h2, hne12.symm, ha, hb]
        · have hnot : f ∉ cutEdges l r T := by
            intro hcf
            have hlrW : l f ∉ W ∧ r f ∉ W := by
              rcases (mem_filter.mp hcf).2 with ⟨hl, _⟩ | ⟨hr, _⟩
              · have hln := mem_compl.mp (hTW hl)
                exact ⟨hln, mt (hlr_noncut f h1 h2).mpr hln⟩
              · have hrn := mem_compl.mp (hTW hr)
                exact ⟨mt (hlr_noncut f h1 h2).mp hrn, hrn⟩
            have hmem2 : (.inl ⟨f, hlrW⟩ : E2) ∈ cutEdges l2 r2 T2 := by
              refine mem_filter.mpr ⟨mem_univ _, ?_⟩
              rcases (mem_filter.mp hcf).2 with ⟨hl, hr⟩ | ⟨hr, hl⟩
              · exact Or.inl ⟨(hT_iff ⟨l f, mem_compl.mpr hlrW.1⟩).mp hl,
                  mt (hT_iff ⟨r f, mem_compl.mpr hlrW.2⟩).mpr hr⟩
              · exact Or.inr ⟨(hT_iff ⟨r f, mem_compl.mpr hlrW.2⟩).mp hr,
                  mt (hT_iff ⟨l f, mem_compl.mpr hlrW.1⟩).mpr hl⟩
            rw [hcut2', mem_singleton] at hmem2
            cases hmem2
          split_ifs <;> simp [hnot, h1, h2]
    apply cut_card_ne_one ends l r hend hbr T
    rw [hcut_G]; split_ifs <;> simp
  | inl e' =>
    have hw12_same : w1 ∈ T ↔ w2 ∈ T := by
      have hnot : (.inr () : E2) ∉ cutEdges l2 r2 T2 := by rw [hcut2']; simp
      simp only [cutEdges, mem_filter, mem_univ, true_and] at hnot
      rw [hT_iff ⟨w1, hu1W.2.1⟩, hT_iff ⟨w2, hu2W.2.1⟩]
      tauto
    by_cases hw1T : w1 ∈ T
    · have hw2T : w2 ∈ T := hw12_same.mp hw1T
      have hcut_G : cutEdges l r (T ∪ W) = {e'.1} := by
        ext f
        by_cases h1 : f = e1
        · rw [h1]
          have he1eq := hu1W.2.2; rw [hend] at he1eq
          have hne' : e1 ≠ e'.1 := (hE2i_ne e').1.symm
          simp only [cutEdges, mem_filter, mem_univ, true_and, mem_union, mem_singleton, hne', iff_false]
          rcases Sym2.eq_iff.mp he1eq with ⟨hl, hr⟩ | ⟨hl, hr⟩
          · rw [hl, hr]; simp [hw1T, hu1W.1]
          · rw [hl, hr]; simp [hw1T, hu1W.1]
        · by_cases h2 : f = e2
          · rw [h2]
            have he2eq := hu2W.2.2; rw [hend] at he2eq
            have hne' : e2 ≠ e'.1 := (hE2i_ne e').2.symm
            simp only [cutEdges, mem_filter, mem_univ, true_and, mem_union, mem_singleton, hne', iff_false]
            rcases Sym2.eq_iff.mp he2eq with ⟨hl, hr⟩ | ⟨hl, hr⟩
            · rw [hl, hr]; simp [hw2T, hu2W.1]
            · rw [hl, hr]; simp [hw2T, hu2W.1]
          · by_cases hfW : l f ∉ W
            · have hlrW : l f ∉ W ∧ r f ∉ W := ⟨hfW, mt (hlr_noncut f h1 h2).mpr hfW⟩
              have hiff : f ∈ cutEdges l r (T ∪ W) ↔ (.inl ⟨f, hlrW⟩ : E2) ∈ cutEdges l2 r2 T2 := by
                simp only [cutEdges, mem_filter, mem_univ, true_and, mem_union,
                  hlrW.1, hlrW.2, or_false]
                rw [hT_iff ⟨l f, mem_compl.mpr hlrW.1⟩, hT_iff ⟨r f, mem_compl.mpr hlrW.2⟩]
              rw [hiff, hcut2', mem_singleton, mem_singleton]
              exact ⟨fun h => congrArg (fun x : {e : E // l e ∉ W ∧ r e ∉ W} => x.1) (Sum.inl.inj h),
                fun h => congrArg Sum.inl (Subtype.ext h)⟩
            · push Not at hfW
              have hrfW : r f ∈ W := (hlr_noncut f h1 h2).mp hfW
              have hne' : f ≠ e'.1 := fun h => e'.2.1 (h ▸ hfW)
              simp only [cutEdges, mem_filter, mem_univ, mem_union,
                hfW, hrfW, or_true, not_true_eq_false, and_false, or_self, mem_singleton, hne']
      exact cut_card_ne_one ends l r hend hbr (T ∪ W) (by rw [hcut_G, card_singleton])
    · have hw2T : w2 ∉ T := mt hw12_same.mpr hw1T
      have hcut_G : cutEdges l r T = {e'.1} := by
        ext f
        by_cases h1 : f = e1
        · rw [h1]
          have he1eq := hu1W.2.2; rw [hend] at he1eq
          have hne' : e1 ≠ e'.1 := (hE2i_ne e').1.symm
          have hu1nT : u1 ∉ T := fun h => (mem_compl.mp (hTW h)) hu1W.1
          simp only [cutEdges, mem_filter, mem_univ, true_and, mem_singleton, hne', iff_false]
          rcases Sym2.eq_iff.mp he1eq with ⟨hl, hr⟩ | ⟨hl, hr⟩
          · rw [hl, hr]; simp [hw1T, hu1nT]
          · rw [hl, hr]; simp [hw1T, hu1nT]
        · by_cases h2 : f = e2
          · rw [h2]
            have he2eq := hu2W.2.2; rw [hend] at he2eq
            have hne' : e2 ≠ e'.1 := (hE2i_ne e').2.symm
            have hu2nT : u2 ∉ T := fun h => (mem_compl.mp (hTW h)) hu2W.1
            simp only [cutEdges, mem_filter, mem_univ, true_and, mem_singleton, hne', iff_false]
            rcases Sym2.eq_iff.mp he2eq with ⟨hl, hr⟩ | ⟨hl, hr⟩
            · rw [hl, hr]; simp [hw2T, hu2nT]
            · rw [hl, hr]; simp [hw2T, hu2nT]
          · by_cases hfW : l f ∉ W
            · have hlrW : l f ∉ W ∧ r f ∉ W := ⟨hfW, mt (hlr_noncut f h1 h2).mpr hfW⟩
              have hiff : f ∈ cutEdges l r T ↔ (.inl ⟨f, hlrW⟩ : E2) ∈ cutEdges l2 r2 T2 := by
                simp only [cutEdges, mem_filter, mem_univ, true_and]
                rw [hT_iff ⟨l f, mem_compl.mpr hlrW.1⟩, hT_iff ⟨r f, mem_compl.mpr hlrW.2⟩]
              rw [hiff, hcut2', mem_singleton, mem_singleton]
              exact ⟨fun h => congrArg (fun x : {e : E // l e ∉ W ∧ r e ∉ W} => x.1) (Sum.inl.inj h),
                fun h => congrArg Sum.inl (Subtype.ext h)⟩
            · push Not at hfW
              have hrfW : r f ∈ W := (hlr_noncut f h1 h2).mp hfW
              have hne' : f ≠ e'.1 := fun h => e'.2.1 (h ▸ hfW)
              have hlnT : l f ∉ T := fun h => (mem_compl.mp (hTW h)) hfW
              have hrnT : r f ∉ T := fun h => (mem_compl.mp (hTW h)) hrfW
              simp [cutEdges, hlnT, hrnT, hne']
      exact cut_card_ne_one ends l r hend hbr T (by rw [hcut_G, card_singleton])

/-- Case B of `exists_cover_strong`: 2-edge-cut (`cutEdges l r W = {e1, e2}`). -/
private lemma exists_cover_strong_2cut {N : ℕ}
    (ih : ∀ m < N, ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E],
      Fintype.card V = m →
      ∀ (ends : E → Sym2 V) (l r : E → V), (∀ e, ends e = s(l e, r e)) →
      (∀ e, ¬ (ends e).IsDiag) →
      (∀ v, (univ.filter fun e => v ∈ ends e).card = 3) →
      Bridgeless ends →
      ∀ C : Finset E, (C = ∅ ∨ IsCircuit ends C) →
      ∃ U A B : Finset E, C ⊆ U ∧ IsEven ends U ∧ IsEven ends A ∧ IsEven ends B ∧
        ∀ e : E, e ∈ U ∨ e ∈ A ∨ e ∈ B)
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (l r : E → V) (hend : ∀ e, ends e = s(l e, r e))
    (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hcub : ∀ v, (univ.filter fun e => v ∈ ends e).card = 3)
    (hbr : Bridgeless ends)
    (C : Finset E) (hC : C = ∅ ∨ IsCircuit ends C)
    (W : Finset V) (hWltN : W.card < N) (hWcltN : Wᶜ.card < N)
    (hcut2 : (cutEdges l r W).card = 2) :
    ∃ U A B : Finset E, C ⊆ U ∧ IsEven ends U ∧ IsEven ends A ∧ IsEven ends B ∧
      ∀ e : E, e ∈ U ∨ e ∈ A ∨ e ∈ B := by
      obtain ⟨e1, e2, hne12, hcut_eq⟩ := card_eq_two.mp hcut2
      have he1_cut : e1 ∈ cutEdges l r W := by rw [hcut_eq]; simp
      have he2_cut : e2 ∈ cutEdges l r W := by rw [hcut_eq]; simp
      let u1 : V := if l e1 ∈ W then l e1 else r e1
      let w1 : V := if l e1 ∈ W then r e1 else l e1
      let u2 : V := if l e2 ∈ W then l e2 else r e2
      let w2 : V := if l e2 ∈ W then r e2 else l e2
      have hu1W : u1 ∈ W ∧ w1 ∈ Wᶜ ∧ ends e1 = s(u1, w1) := by
        rcases (mem_filter.mp he1_cut).2 with ⟨hl, hr⟩ | ⟨hr, hl⟩
        · exact ⟨by simp [u1, hl], by simp [w1, hl, hr], by simp [u1, w1, hl, hend]⟩
        · exact ⟨by simp [u1, hl, hr], by simp [w1, hl], by simp [u1, w1, hl, hend, Sym2.eq_swap]⟩
      have hu2W : u2 ∈ W ∧ w2 ∈ Wᶜ ∧ ends e2 = s(u2, w2) := by
        rcases (mem_filter.mp he2_cut).2 with ⟨hl, hr⟩ | ⟨hr, hl⟩
        · exact ⟨by simp [u2, hl], by simp [w2, hl, hr], by simp [u2, w2, hl, hend]⟩
        · exact ⟨by simp [u2, hl, hr], by simp [w2, hl], by simp [u2, w2, hl, hend, Sym2.eq_swap]⟩
      have hu12_ne : u1 ≠ u2 := two_cut_distinct_ends ends l r hend hloop hcub hbr W e1 e2
        hne12 hcut_eq u1 u2 hu1W.1 hu2W.1
        (by rw [hu1W.2.2]; exact Sym2.mem_mk_left _ _)
        (by rw [hu2W.2.2]; exact Sym2.mem_mk_left _ _)
      have hw12_ne : w1 ≠ w2 := two_cut_distinct_ends ends l r hend hloop hcub hbr Wᶜ e1 e2
        hne12 (by rw [cutEdges_compl]; exact hcut_eq) w1 w2 hu1W.2.1 hu2W.2.1
        (by rw [hu1W.2.2]; exact Sym2.mem_mk_right _ _)
        (by rw [hu2W.2.2]; exact Sym2.mem_mk_right _ _)
      have hlr_noncut : ∀ e : E, e ≠ e1 → e ≠ e2 → (l e ∈ W ↔ r e ∈ W) := by
        intro e h1 h2
        have hnot : e ∉ cutEdges l r W := by rw [hcut_eq]; simp [h1, h2]
        simp only [cutEdges, mem_filter, mem_univ, true_and] at hnot
        tauto
      let V1 := {v : V // v ∈ W}
      let V2 := {v : V // v ∈ Wᶜ}
      let E1i := {e : E // l e ∈ W ∧ r e ∈ W}
      let E2i := {e : E // l e ∉ W ∧ r e ∉ W}
      let E1 := E1i ⊕ Unit
      let E2 := E2i ⊕ Unit
      let l1 : E1 → V1 := fun e => match e with
        | .inl e' => ⟨l e'.1, e'.2.1⟩
        | .inr () => ⟨u1, hu1W.1⟩
      let r1 : E1 → V1 := fun e => match e with
        | .inl e' => ⟨r e'.1, e'.2.2⟩
        | .inr () => ⟨u2, hu2W.1⟩
      let ends1 : E1 → Sym2 V1 := fun e => s(l1 e, r1 e)
      let l2 : E2 → V2 := fun e => match e with
        | .inl e' => ⟨l e'.1, mem_compl.mpr e'.2.1⟩
        | .inr () => ⟨w1, hu1W.2.1⟩
      let r2 : E2 → V2 := fun e => match e with
        | .inl e' => ⟨r e'.1, mem_compl.mpr e'.2.2⟩
        | .inr () => ⟨w2, hu2W.2.1⟩
      let ends2 : E2 → Sym2 V2 := fun e => s(l2 e, r2 e)
      have hloop1 : ∀ e : E1, ¬ (ends1 e).IsDiag := by
        rintro (e' | ⟨⟩) h
        · rw [Sym2.mk_isDiag_iff] at h
          exact hloop e'.1 (by rw [hend, Subtype.mk.inj h]; exact Sym2.mk_isDiag_iff.mpr rfl)
        · rw [Sym2.mk_isDiag_iff] at h
          exact hu12_ne (congrArg Subtype.val h)
      have hloop2 : ∀ e : E2, ¬ (ends2 e).IsDiag := by
        rintro (e' | ⟨⟩) h
        · rw [Sym2.mk_isDiag_iff] at h
          exact hloop e'.1 (by rw [hend, Subtype.mk.inj h]; exact Sym2.mk_isDiag_iff.mpr rfl)
        · rw [Sym2.mk_isDiag_iff] at h
          exact hw12_ne (congrArg Subtype.val h)
      have hE1i_ne : ∀ e : E1i, e.1 ≠ e1 ∧ e.1 ≠ e2 := fun e => by
        refine ⟨?_, ?_⟩ <;> rintro h
        · have := (mem_filter.mp (h ▸ he1_cut)).2; exact this.elim (fun x => x.2 e.2.2) (fun x => x.2 e.2.1)
        · have := (mem_filter.mp (h ▸ he2_cut)).2; exact this.elim (fun x => x.2 e.2.2) (fun x => x.2 e.2.1)
      have hE2i_ne : ∀ e : E2i, e.1 ≠ e1 ∧ e.1 ≠ e2 := fun e => by
        refine ⟨?_, ?_⟩ <;> rintro h
        · have := (mem_filter.mp (h ▸ he1_cut)).2; exact this.elim (fun x => e.2.1 x.1) (fun x => e.2.2 x.1)
        · have := (mem_filter.mp (h ▸ he2_cut)).2; exact this.elim (fun x => e.2.1 x.1) (fun x => e.2.2 x.1)
      -- Cubicity of G1 and G2
      have hcub1 : ∀ v : V1, (univ.filter fun e : E1 => v ∈ ends1 e).card = 3 := by
        intro v
        rw [← hcub v.1]
        let mapE1 : E1 → E := fun e => match e with
          | .inl e' => e'.1
          | .inr () => if v.1 = u1 then e1 else e2
        refine Finset.card_bij (fun e _ => mapE1 e) ?_ ?_ ?_
        · intro e he
          have hv := (mem_filter.mp he).2
          cases e with
          | inl e' =>
            rw [Sym2.mem_iff] at hv
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            rw [hend, Sym2.mem_iff]
            exact hv.imp (congrArg Subtype.val) (congrArg Subtype.val)
          | inr u =>
            cases u
            rw [Sym2.mem_iff] at hv
            rcases hv with h | h
            · have hv1 : v.1 = u1 := congrArg Subtype.val h
              simp only [mapE1, hv1, ↓reduceIte, mem_filter, mem_univ, true_and, hu1W.2.2]
              exact Sym2.mem_mk_left _ _
            · have hv2 : v.1 = u2 := congrArg Subtype.val h
              have hv1 : v.1 ≠ u1 := hv2 ▸ hu12_ne.symm
              dsimp only [mapE1]; rw [if_neg hv1]
              refine mem_filter.mpr ⟨mem_univ _, ?_⟩
              rw [hu2W.2.2, hv2]; exact Sym2.mem_mk_left _ _
        · intro a _ b _ hab
          cases a with
          | inl a' =>
            cases b with
            | inl b' => exact congrArg Sum.inl (Subtype.ext hab)
            | inr u =>
              cases u; dsimp only [mapE1] at hab
              split_ifs at hab
              · exact ((hE1i_ne a').1 hab).elim
              · exact ((hE1i_ne a').2 hab).elim
          | inr u =>
            cases u
            cases b with
            | inl b' =>
              dsimp only [mapE1] at hab
              split_ifs at hab
              · exact ((hE1i_ne b').1 hab.symm).elim
              · exact ((hE1i_ne b').2 hab.symm).elim
            | inr u' => cases u'; rfl
        · intro e he
          have hv := (mem_filter.mp he).2
          by_cases h1 : e = e1
          · subst h1
            rw [hu1W.2.2, Sym2.mem_iff] at hv
            have hvu1 : v.1 = u1 := hv.resolve_right (fun h => (mem_compl.mp hu1W.2.1) (h ▸ v.2))
            refine ⟨.inr (), mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp [mapE1, hvu1]⟩
            rw [Sym2.mem_iff]; exact Or.inl (Subtype.ext hvu1)
          · by_cases h2 : e = e2
            · subst h2
              rw [hu2W.2.2, Sym2.mem_iff] at hv
              have hvu2 : v.1 = u2 := hv.resolve_right (fun h => (mem_compl.mp hu2W.2.1) (h ▸ v.2))
              have hvu1 : v.1 ≠ u1 := hvu2 ▸ hu12_ne.symm
              refine ⟨.inr (), mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp [mapE1, hvu1]⟩
              rw [Sym2.mem_iff]; exact Or.inr (Subtype.ext hvu2)
            · rw [hend, Sym2.mem_iff] at hv
              have hlrW : l e ∈ W ∧ r e ∈ W := by
                rcases hv with h | h
                · exact ⟨h ▸ v.2, (hlr_noncut e h1 h2).mp (h ▸ v.2)⟩
                · exact ⟨(hlr_noncut e h1 h2).mpr (h ▸ v.2), h ▸ v.2⟩
              refine ⟨.inl ⟨e, hlrW⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
              rw [Sym2.mem_iff]
              exact hv.imp Subtype.ext Subtype.ext
      have hcub2 : ∀ v : V2, (univ.filter fun e : E2 => v ∈ ends2 e).card = 3 := by
        intro v
        rw [← hcub v.1]
        let mapE2 : E2 → E := fun e => match e with
          | .inl e' => e'.1
          | .inr () => if v.1 = w1 then e1 else e2
        refine Finset.card_bij (fun e _ => mapE2 e) ?_ ?_ ?_
        · intro e he
          have hv := (mem_filter.mp he).2
          cases e with
          | inl e' =>
            rw [Sym2.mem_iff] at hv
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            rw [hend, Sym2.mem_iff]
            exact hv.imp (congrArg Subtype.val) (congrArg Subtype.val)
          | inr u =>
            cases u
            rw [Sym2.mem_iff] at hv
            rcases hv with h | h
            · have hv1 : v.1 = w1 := congrArg Subtype.val h
              simp only [mapE2, hv1, ↓reduceIte, mem_filter, mem_univ, true_and, hu1W.2.2]
              exact Sym2.mem_mk_right _ _
            · have hv2 : v.1 = w2 := congrArg Subtype.val h
              have hv1 : v.1 ≠ w1 := hv2 ▸ hw12_ne.symm
              dsimp only [mapE2]; rw [if_neg hv1]
              refine mem_filter.mpr ⟨mem_univ _, ?_⟩
              rw [hu2W.2.2, hv2]; exact Sym2.mem_mk_right _ _
        · intro a _ b _ hab
          cases a with
          | inl a' =>
            cases b with
            | inl b' => exact congrArg Sum.inl (Subtype.ext hab)
            | inr u =>
              cases u; dsimp only [mapE2] at hab
              split_ifs at hab
              · exact ((hE2i_ne a').1 hab).elim
              · exact ((hE2i_ne a').2 hab).elim
          | inr u =>
            cases u
            cases b with
            | inl b' =>
              dsimp only [mapE2] at hab
              split_ifs at hab
              · exact ((hE2i_ne b').1 hab.symm).elim
              · exact ((hE2i_ne b').2 hab.symm).elim
            | inr u' => cases u'; rfl
        · intro e he
          have hv := (mem_filter.mp he).2
          by_cases h1 : e = e1
          · subst h1
            rw [hu1W.2.2, Sym2.mem_iff] at hv
            have hvw1 : v.1 = w1 := hv.resolve_left (fun h => (mem_compl.mp v.2) (h ▸ hu1W.1))
            refine ⟨.inr (), mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp [mapE2, hvw1]⟩
            rw [Sym2.mem_iff]; exact Or.inl (Subtype.ext hvw1)
          · by_cases h2 : e = e2
            · subst h2
              rw [hu2W.2.2, Sym2.mem_iff] at hv
              have hvw2 : v.1 = w2 := hv.resolve_left (fun h => (mem_compl.mp v.2) (h ▸ hu2W.1))
              have hvw1 : v.1 ≠ w1 := hvw2 ▸ hw12_ne.symm
              refine ⟨.inr (), mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp [mapE2, hvw1]⟩
              rw [Sym2.mem_iff]; exact Or.inr (Subtype.ext hvw2)
            · rw [hend, Sym2.mem_iff] at hv
              have hlrW : l e ∉ W ∧ r e ∉ W := by
                have hv' := mem_compl.mp v.2
                rcases hv with h | h
                · exact ⟨h ▸ hv', mt (hlr_noncut e h1 h2).mpr (h ▸ hv')⟩
                · exact ⟨mt (hlr_noncut e h1 h2).mp (h ▸ hv'), h ▸ hv'⟩
              refine ⟨.inl ⟨e, hlrW⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
              rw [Sym2.mem_iff]
              exact hv.imp Subtype.ext Subtype.ext
      -- Bridgelessness of G1 and G2
      have hbr1 : Bridgeless ends1 := by
        have heq1 : ends1 = (fun e : {e : E // l e ∈ W ∧ r e ∈ W} ⊕ Unit =>
            s((match e with | .inl e' => (⟨l e'.1, e'.2.1⟩ : {v : V // v ∈ W}) | .inr () => ⟨u1, hu1W.1⟩),
              (match e with | .inl e' => (⟨r e'.1, e'.2.2⟩ : {v : V // v ∈ W}) | .inr () => ⟨u2, hu2W.1⟩))) := by
          funext e; cases e <;> rfl
        rw [heq1]
        exact bridgeless_2cut_in ends l r hend hbr W e1 e2 hne12 u1 w1 u2 w2 hu1W hu2W hlr_noncut hE1i_ne
      have hbr2 : Bridgeless ends2 := by
        have heq2 : ends2 = (fun e : {e : E // l e ∉ W ∧ r e ∉ W} ⊕ Unit =>
            s((match e with | .inl e' => (⟨l e'.1, mem_compl.mpr e'.2.1⟩ : {v : V // v ∈ Wᶜ}) | .inr () => ⟨w1, hu1W.2.1⟩),
              (match e with | .inl e' => (⟨r e'.1, mem_compl.mpr e'.2.2⟩ : {v : V // v ∈ Wᶜ}) | .inr () => ⟨w2, hu2W.2.1⟩))) := by
          funext e; cases e <;> rfl
        rw [heq2]
        exact bridgeless_2cut_out ends l r hend hbr W e1 e2 hne12 u1 w1 u2 w2 hu1W hu2W hlr_noncut hE2i_ne
      -- Helper: glue two even subgraphs `X1 ⊆ E1` and `X2 ⊆ E2` that agree on `.inr ()`!
      let glueSet (X1 : Finset E1) (X2 : Finset E2) : Finset E :=
        univ.filter fun e =>
          (∃ h : l e ∈ W ∧ r e ∈ W, (.inl ⟨e, h⟩ : E1) ∈ X1) ∨
          (∃ h : l e ∉ W ∧ r e ∉ W, (.inl ⟨e, h⟩ : E2) ∈ X2) ∨
          ((e = e1 ∨ e = e2) ∧ (.inr () : E1) ∈ X1)
      have hglue_even : ∀ (X1 : Finset E1) (X2 : Finset E2),
          IsEven ends1 X1 → IsEven ends2 X2 →
          ((.inr () : E1) ∈ X1 ↔ (.inr () : E2) ∈ X2) →
          IsEven ends (glueSet X1 X2) := by
        intro X1 X2 hX1 hX2 hagree v
        by_cases hvW : v ∈ W
        · -- Bijection between `(glueSet X1 X2).filter (v ∈ ends e)` and `X1.filter (⟨v, hvW⟩ ∈ ends1 e)`!
          have heq : ((glueSet X1 X2).filter fun e => v ∈ ends e).card =
              (X1.filter fun e => (⟨v, hvW⟩ : V1) ∈ ends1 e).card := by
            let mapE1 : E1 → E := fun e => match e with
              | .inl e' => e'.1
              | .inr () => if v = u1 then e1 else e2
            symm
            refine Finset.card_bij (fun e _ => mapE1 e) ?_ ?_ ?_
            · intro e he
              obtain ⟨heX1, hve⟩ := mem_filter.mp he
              cases e with
              | inl e' =>
                rw [Sym2.mem_iff] at hve
                refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inl ⟨e'.2, heX1⟩⟩, ?_⟩
                rw [hend, Sym2.mem_iff]
                exact hve.imp (congrArg Subtype.val) (congrArg Subtype.val)
              | inr u =>
                cases u
                rw [Sym2.mem_iff] at hve
                rcases hve with h | h
                · have hv1 : v = u1 := congrArg Subtype.val h
                  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨Or.inl (by simp [mapE1, hv1]), heX1⟩)⟩, ?_⟩
                  simp only [mapE1, hv1, ↓reduceIte, hu1W.2.2]; exact Sym2.mem_mk_left _ _
                · have hv2 : v = u2 := congrArg Subtype.val h
                  have hv1 : v ≠ u1 := hv2 ▸ hu12_ne.symm
                  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨Or.inr (by simp [mapE1, hv1]), heX1⟩)⟩, ?_⟩
                  dsimp only [mapE1]; rw [if_neg hv1, hu2W.2.2, hv2]; exact Sym2.mem_mk_left _ _
            · intro a _ b _ hab
              cases a with
              | inl a' =>
                cases b with
                | inl b' => exact congrArg Sum.inl (Subtype.ext hab)
                | inr u =>
                  cases u; dsimp only [mapE1] at hab; split_ifs at hab
                  · exact ((hE1i_ne a').1 hab).elim
                  · exact ((hE1i_ne a').2 hab).elim
              | inr u =>
                cases u
                cases b with
                | inl b' =>
                  dsimp only [mapE1] at hab; split_ifs at hab
                  · exact ((hE1i_ne b').1 hab.symm).elim
                  · exact ((hE1i_ne b').2 hab.symm).elim
                | inr u' => cases u'; rfl
            · intro e he
              obtain ⟨hge, hve⟩ := mem_filter.mp he
              obtain ⟨_, hcases⟩ := mem_filter.mp hge
              rcases hcases with ⟨hlr, heX1⟩ | ⟨hlrn, _⟩ | ⟨h12, hfin⟩
              · refine ⟨.inl ⟨e, hlr⟩, mem_filter.mpr ⟨heX1, ?_⟩, rfl⟩
                rw [hend, Sym2.mem_iff] at hve; rw [Sym2.mem_iff]
                exact hve.imp Subtype.ext Subtype.ext
              · rw [hend, Sym2.mem_iff] at hve
                rcases hve with rfl | rfl <;> [exact (hlrn.1 hvW).elim; exact (hlrn.2 hvW).elim]
              · rcases h12 with rfl | rfl
                · rw [hu1W.2.2, Sym2.mem_iff] at hve
                  have hvu1 : v = u1 := hve.resolve_right (fun h => (mem_compl.mp hu1W.2.1) (h ▸ hvW))
                  refine ⟨.inr (), mem_filter.mpr ⟨hfin, ?_⟩, by simp [mapE1, hvu1]⟩
                  rw [Sym2.mem_iff]; exact Or.inl (Subtype.ext hvu1)
                · rw [hu2W.2.2, Sym2.mem_iff] at hve
                  have hvu2 : v = u2 := hve.resolve_right (fun h => (mem_compl.mp hu2W.2.1) (h ▸ hvW))
                  have hvu1 : v ≠ u1 := hvu2 ▸ hu12_ne.symm
                  refine ⟨.inr (), mem_filter.mpr ⟨hfin, ?_⟩, by simp [mapE1, hvu1]⟩
                  rw [Sym2.mem_iff]; exact Or.inr (Subtype.ext hvu2)
          rw [heq]; exact hX1 ⟨v, hvW⟩
        · have hvWc : v ∈ Wᶜ := mem_compl.mpr hvW
          have heq : ((glueSet X1 X2).filter fun e => v ∈ ends e).card =
              (X2.filter fun e => (⟨v, hvWc⟩ : V2) ∈ ends2 e).card := by
            let mapE2 : E2 → E := fun e => match e with
              | .inl e' => e'.1
              | .inr () => if v = w1 then e1 else e2
            symm
            refine Finset.card_bij (fun e _ => mapE2 e) ?_ ?_ ?_
            · intro e he
              obtain ⟨heX2, hve⟩ := mem_filter.mp he
              cases e with
              | inl e' =>
                rw [Sym2.mem_iff] at hve
                refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl ⟨e'.2, heX2⟩)⟩, ?_⟩
                rw [hend, Sym2.mem_iff]
                exact hve.imp (congrArg Subtype.val) (congrArg Subtype.val)
              | inr u =>
                cases u
                rw [Sym2.mem_iff] at hve
                rcases hve with h | h
                · have hv1 : v = w1 := congrArg Subtype.val h
                  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨Or.inl (by simp [mapE2, hv1]), hagree.mpr heX2⟩)⟩, ?_⟩
                  simp only [mapE2, hv1, ↓reduceIte, hu1W.2.2]; exact Sym2.mem_mk_right _ _
                · have hv2 : v = w2 := congrArg Subtype.val h
                  have hv1 : v ≠ w1 := hv2 ▸ hw12_ne.symm
                  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨Or.inr (by simp [mapE2, hv1]), hagree.mpr heX2⟩)⟩, ?_⟩
                  dsimp only [mapE2]; rw [if_neg hv1, hu2W.2.2, hv2]; exact Sym2.mem_mk_right _ _
            · intro a _ b _ hab
              cases a with
              | inl a' =>
                cases b with
                | inl b' => exact congrArg Sum.inl (Subtype.ext hab)
                | inr u =>
                  cases u; dsimp only [mapE2] at hab; split_ifs at hab
                  · exact ((hE2i_ne a').1 hab).elim
                  · exact ((hE2i_ne a').2 hab).elim
              | inr u =>
                cases u
                cases b with
                | inl b' =>
                  dsimp only [mapE2] at hab; split_ifs at hab
                  · exact ((hE2i_ne b').1 hab.symm).elim
                  · exact ((hE2i_ne b').2 hab.symm).elim
                | inr u' => cases u'; rfl
            · intro e he
              obtain ⟨hge, hve⟩ := mem_filter.mp he
              obtain ⟨_, hcases⟩ := mem_filter.mp hge
              rcases hcases with ⟨hlr, _⟩ | ⟨hlrn, heX2⟩ | ⟨h12, hfin⟩
              · rw [hend, Sym2.mem_iff] at hve
                rcases hve with rfl | rfl <;> [exact (hvW hlr.1).elim; exact (hvW hlr.2).elim]
              · refine ⟨.inl ⟨e, hlrn⟩, mem_filter.mpr ⟨heX2, ?_⟩, rfl⟩
                rw [hend, Sym2.mem_iff] at hve; rw [Sym2.mem_iff]
                exact hve.imp Subtype.ext Subtype.ext
              · rcases h12 with rfl | rfl
                · rw [hu1W.2.2, Sym2.mem_iff] at hve
                  have hvw1 : v = w1 := hve.resolve_left (fun h => hvW (h ▸ hu1W.1))
                  refine ⟨.inr (), mem_filter.mpr ⟨hagree.mp hfin, ?_⟩, by simp [mapE2, hvw1]⟩
                  rw [Sym2.mem_iff]; exact Or.inl (Subtype.ext hvw1)
                · rw [hu2W.2.2, Sym2.mem_iff] at hve
                  have hvw2 : v = w2 := hve.resolve_left (fun h => hvW (h ▸ hu2W.1))
                  have hvw1 : v ≠ w1 := hvw2 ▸ hw12_ne.symm
                  refine ⟨.inr (), mem_filter.mpr ⟨hagree.mp hfin, ?_⟩, by simp [mapE2, hvw1]⟩
                  rw [Sym2.mem_iff]; exact Or.inr (Subtype.ext hvw2)
          rw [heq]; exact hX2 ⟨v, hvWc⟩
      -- Helper: if `X1, Y1, Z1` cover `E1` and `X2, Y2, Z2` cover `E2` and agree on `.inr ()`,
      -- then their `glueSet`s cover `E`.
      have hglue_cov : ∀ (U1 A1 B1 : Finset E1) (U2 A2 B2 : Finset E2),
          (∀ e : E1, e ∈ U1 ∨ e ∈ A1 ∨ e ∈ B1) → (∀ e : E2, e ∈ U2 ∨ e ∈ A2 ∨ e ∈ B2) →
          ∀ e : E, e ∈ glueSet U1 U2 ∨ e ∈ glueSet A1 A2 ∨ e ∈ glueSet B1 B2 := by
        intro U1 A1 B1 U2 A2 B2 hc1 hc2 e
        by_cases h1 : e = e1
        · rcases hc1 (.inr ()) with h | h | h
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨Or.inl h1, h⟩)⟩)
          · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨Or.inl h1, h⟩)⟩))
          · exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨Or.inl h1, h⟩)⟩))
        · by_cases h2 : e = e2
          · rcases hc1 (.inr ()) with h | h | h
            · exact Or.inl (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨Or.inr h2, h⟩)⟩)
            · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨Or.inr h2, h⟩)⟩))
            · exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨Or.inr h2, h⟩)⟩))
          · by_cases hlW : l e ∈ W
            · have hlr : l e ∈ W ∧ r e ∈ W := ⟨hlW, (hlr_noncut e h1 h2).mp hlW⟩
              rcases hc1 (.inl ⟨e, hlr⟩) with h | h | h
              · exact Or.inl (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨hlr, h⟩⟩)
              · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨hlr, h⟩⟩))
              · exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨hlr, h⟩⟩))
            · have hlr : l e ∉ W ∧ r e ∉ W := ⟨hlW, mt (hlr_noncut e h1 h2).mpr hlW⟩
              rcases hc2 (.inl ⟨e, hlr⟩) with h | h | h
              · exact Or.inl (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl ⟨hlr, h⟩)⟩)
              · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl ⟨hlr, h⟩)⟩))
              · exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl ⟨hlr, h⟩)⟩))
      -- Now split `C` into `C1 ⊆ E1` and `C2 ⊆ E2`!
      let C1 : Finset E1 := univ.filter fun e => match e with
        | .inl e' => e'.1 ∈ C
        | .inr () => e1 ∈ C
      let C2 : Finset E2 := univ.filter fun e => match e with
        | .inl e' => e'.1 ∈ C
        | .inr () => e1 ∈ C
      -- Note: since `C` is even, `e1 ∈ C ↔ e2 ∈ C`!
      have he12_C : e1 ∈ C ↔ e2 ∈ C := by
        have hCev : IsEven ends C := by
          rcases hC with rfl | hCc
          · exact fun _ => by simp
          · exact hCc.2.1
        have hev := even_cutEdges_inter_even ends l r hend hloop C hCev W
        rw [hcut_eq] at hev
        by_cases h1 : e1 ∈ C <;> by_cases h2 : e2 ∈ C
        · simp [h1, h2]
        · exfalso
          have : ({e1, e2} : Finset E) ∩ C = {e1} := by
            ext x; simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hx⟩; rfl; exact (h2 hx).elim
            · rintro rfl; exact ⟨Or.inl rfl, h1⟩
          rw [this, card_singleton] at hev; exact absurd hev (by decide)
        · exfalso
          have : ({e1, e2} : Finset E) ∩ C = {e2} := by
            ext x; simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hx⟩; exact (h1 hx).elim; rfl
            · rintro rfl; exact ⟨Or.inr rfl, h2⟩
          rw [this, card_singleton] at hev; exact absurd hev (by decide)
        · simp [h1, h2]
      -- Helper: if `X ⊆ E` is even in `G`, its projections `proj1 X ⊆ E1` and `proj2 X ⊆ E2` are even!
      have hproj_even : ∀ (X : Finset E), IsEven ends X →
          let X1 : Finset E1 := univ.filter fun e => match e with | .inl e' => e'.1 ∈ X | .inr () => e1 ∈ X
          let X2 : Finset E2 := univ.filter fun e => match e with | .inl e' => e'.1 ∈ X | .inr () => e1 ∈ X
          IsEven ends1 X1 ∧ IsEven ends2 X2 := by
        intro X hX X1 X2
        have h12X : e1 ∈ X ↔ e2 ∈ X := by
          have hev := even_cutEdges_inter_even ends l r hend hloop X hX W
          rw [hcut_eq] at hev
          by_cases h1 : e1 ∈ X <;> by_cases h2 : e2 ∈ X
          · simp [h1, h2]
          · exfalso
            have : ({e1, e2} : Finset E) ∩ X = {e1} := by
              ext x; simp only [mem_inter, mem_insert, mem_singleton]
              exact ⟨fun ⟨hx, h⟩ => hx.elim id (fun r => (h2 (r ▸ h)).elim), fun r => ⟨Or.inl r, r ▸ h1⟩⟩
            rw [this, card_singleton] at hev; exact absurd hev (by decide)
          · exfalso
            have : ({e1, e2} : Finset E) ∩ X = {e2} := by
              ext x; simp only [mem_inter, mem_insert, mem_singleton]
              exact ⟨fun ⟨hx, h⟩ => hx.elim (fun r => (h1 (r ▸ h)).elim) id, fun r => ⟨Or.inr r, r ▸ h2⟩⟩
            rw [this, card_singleton] at hev; exact absurd hev (by decide)
          · simp [h1, h2]
        constructor
        · intro v
          rw [show (X1.filter fun e => v ∈ ends1 e).card = (X.filter fun e => v.1 ∈ ends e).card from by
            let mapE1 : E1 → E := fun e => match e with
              | .inl e' => e'.1
              | .inr () => if v.1 = u1 then e1 else e2
            refine Finset.card_bij (fun e _ => mapE1 e) ?_ ?_ ?_
            · intro e he
              obtain ⟨heX1, hve⟩ := mem_filter.mp he
              cases e with
              | inl e' =>
                rw [Sym2.mem_iff] at hve
                refine mem_filter.mpr ⟨(mem_filter.mp heX1).2, ?_⟩
                rw [hend, Sym2.mem_iff]; exact hve.imp (congrArg Subtype.val) (congrArg Subtype.val)
              | inr u =>
                cases u; rw [Sym2.mem_iff] at hve
                have he1X : e1 ∈ X := (mem_filter.mp heX1).2
                rcases hve with h | h
                · have hv1 : v.1 = u1 := congrArg Subtype.val h
                  simp only [mapE1, hv1, ↓reduceIte, mem_filter, hu1W.2.2]
                  exact ⟨he1X, Sym2.mem_mk_left _ _⟩
                · have hv2 : v.1 = u2 := congrArg Subtype.val h
                  have hv1 : v.1 ≠ u1 := hv2 ▸ hu12_ne.symm
                  dsimp only [mapE1]; rw [if_neg hv1]
                  refine mem_filter.mpr ⟨h12X.mp he1X, ?_⟩
                  rw [hu2W.2.2, hv2]; exact Sym2.mem_mk_left _ _
            · intro a _ b _ hab
              cases a with
              | inl a' =>
                cases b with
                | inl b' => exact congrArg Sum.inl (Subtype.ext hab)
                | inr u =>
                  cases u; dsimp only [mapE1] at hab; split_ifs at hab
                  · exact ((hE1i_ne a').1 hab).elim
                  · exact ((hE1i_ne a').2 hab).elim
              | inr u =>
                cases u
                cases b with
                | inl b' =>
                  dsimp only [mapE1] at hab; split_ifs at hab
                  · exact ((hE1i_ne b').1 hab.symm).elim
                  · exact ((hE1i_ne b').2 hab.symm).elim
                | inr u' => cases u'; rfl
            · intro e he
              obtain ⟨heX, hve⟩ := mem_filter.mp he
              by_cases h1 : e = e1
              · subst h1; rw [hu1W.2.2, Sym2.mem_iff] at hve
                have hvu1 : v.1 = u1 := hve.resolve_right (fun h => (mem_compl.mp hu1W.2.1) (h ▸ v.2))
                refine ⟨.inr (), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, heX⟩, ?_⟩, by simp [mapE1, hvu1]⟩
                rw [Sym2.mem_iff]; exact Or.inl (Subtype.ext hvu1)
              · by_cases h2 : e = e2
                · subst h2; rw [hu2W.2.2, Sym2.mem_iff] at hve
                  have hvu2 : v.1 = u2 := hve.resolve_right (fun h => (mem_compl.mp hu2W.2.1) (h ▸ v.2))
                  have hvu1 : v.1 ≠ u1 := hvu2 ▸ hu12_ne.symm
                  refine ⟨.inr (), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h12X.mpr heX⟩, ?_⟩, by simp [mapE1, hvu1]⟩
                  rw [Sym2.mem_iff]; exact Or.inr (Subtype.ext hvu2)
                · rw [hend, Sym2.mem_iff] at hve
                  have hlrW : l e ∈ W ∧ r e ∈ W := by
                    rcases hve with h | h
                    · exact ⟨h ▸ v.2, (hlr_noncut e h1 h2).mp (h ▸ v.2)⟩
                    · exact ⟨(hlr_noncut e h1 h2).mpr (h ▸ v.2), h ▸ v.2⟩
                  refine ⟨.inl ⟨e, hlrW⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, heX⟩, ?_⟩, rfl⟩
                  rw [Sym2.mem_iff]; exact hve.imp Subtype.ext Subtype.ext]
          exact hX v.1
        · intro v
          rw [show (X2.filter fun e => v ∈ ends2 e).card = (X.filter fun e => v.1 ∈ ends e).card from by
            let mapE2 : E2 → E := fun e => match e with
              | .inl e' => e'.1
              | .inr () => if v.1 = w1 then e1 else e2
            refine Finset.card_bij (fun e _ => mapE2 e) ?_ ?_ ?_
            · intro e he
              obtain ⟨heX2, hve⟩ := mem_filter.mp he
              cases e with
              | inl e' =>
                rw [Sym2.mem_iff] at hve
                refine mem_filter.mpr ⟨(mem_filter.mp heX2).2, ?_⟩
                rw [hend, Sym2.mem_iff]; exact hve.imp (congrArg Subtype.val) (congrArg Subtype.val)
              | inr u =>
                cases u; rw [Sym2.mem_iff] at hve
                have he1X : e1 ∈ X := (mem_filter.mp heX2).2
                rcases hve with h | h
                · have hv1 : v.1 = w1 := congrArg Subtype.val h
                  simp only [mapE2, hv1, ↓reduceIte, mem_filter, hu1W.2.2]
                  exact ⟨he1X, Sym2.mem_mk_right _ _⟩
                · have hv2 : v.1 = w2 := congrArg Subtype.val h
                  have hv1 : v.1 ≠ w1 := hv2 ▸ hw12_ne.symm
                  dsimp only [mapE2]; rw [if_neg hv1]
                  refine mem_filter.mpr ⟨h12X.mp he1X, ?_⟩
                  rw [hu2W.2.2, hv2]; exact Sym2.mem_mk_right _ _
            · intro a _ b _ hab
              cases a with
              | inl a' =>
                cases b with
                | inl b' => exact congrArg Sum.inl (Subtype.ext hab)
                | inr u =>
                  cases u; dsimp only [mapE2] at hab; split_ifs at hab
                  · exact ((hE2i_ne a').1 hab).elim
                  · exact ((hE2i_ne a').2 hab).elim
              | inr u =>
                cases u
                cases b with
                | inl b' =>
                  dsimp only [mapE2] at hab; split_ifs at hab
                  · exact ((hE2i_ne b').1 hab.symm).elim
                  · exact ((hE2i_ne b').2 hab.symm).elim
                | inr u' => cases u'; rfl
            · intro e he
              obtain ⟨heX, hve⟩ := mem_filter.mp he
              by_cases h1 : e = e1
              · subst h1; rw [hu1W.2.2, Sym2.mem_iff] at hve
                have hvw1 : v.1 = w1 := hve.resolve_left (fun h => (mem_compl.mp v.2) (h ▸ hu1W.1))
                refine ⟨.inr (), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, heX⟩, ?_⟩, by simp [mapE2, hvw1]⟩
                rw [Sym2.mem_iff]; exact Or.inl (Subtype.ext hvw1)
              · by_cases h2 : e = e2
                · subst h2; rw [hu2W.2.2, Sym2.mem_iff] at hve
                  have hvw2 : v.1 = w2 := hve.resolve_left (fun h => (mem_compl.mp v.2) (h ▸ hu2W.1))
                  have hvw1 : v.1 ≠ w1 := hvw2 ▸ hw12_ne.symm
                  refine ⟨.inr (), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h12X.mpr heX⟩, ?_⟩, by simp [mapE2, hvw1]⟩
                  rw [Sym2.mem_iff]; exact Or.inr (Subtype.ext hvw2)
                · rw [hend, Sym2.mem_iff] at hve
                  have hlrW : l e ∉ W ∧ r e ∉ W := by
                    have hv' := mem_compl.mp v.2
                    rcases hve with h | h
                    · exact ⟨h ▸ hv', mt (hlr_noncut e h1 h2).mpr (h ▸ hv')⟩
                    · exact ⟨mt (hlr_noncut e h1 h2).mp (h ▸ hv'), h ▸ hv'⟩
                  refine ⟨.inl ⟨e, hlrW⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, heX⟩, ?_⟩, rfl⟩
                  rw [Sym2.mem_iff]; exact hve.imp Subtype.ext Subtype.ext]
          exact hX v.1
      -- Helper: `C ⊆ glueSet U1 U2` whenever `C1 ⊆ U1` and `C2 ⊆ U2`.
      have hC_sub_glue : ∀ (U1 : Finset E1) (U2 : Finset E2),
          C1 ⊆ U1 → C2 ⊆ U2 → C ⊆ glueSet U1 U2 := by
        intro U1 U2 h1 h2 e heC
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        by_cases he1 : e = e1
        · exact Or.inr (Or.inr ⟨Or.inl he1, h1 (mem_filter.mpr ⟨mem_univ _, he1 ▸ heC⟩)⟩)
        · by_cases he2 : e = e2
          · exact Or.inr (Or.inr ⟨Or.inr he2, h1 (mem_filter.mpr ⟨mem_univ _, he12_C.mpr (he2 ▸ heC)⟩)⟩)
          · by_cases hlW : l e ∈ W
            · have hlr : l e ∈ W ∧ r e ∈ W := ⟨hlW, (hlr_noncut e he1 he2).mp hlW⟩
              exact Or.inl ⟨hlr, h1 (mem_filter.mpr ⟨mem_univ _, heC⟩)⟩
            · have hlr : l e ∉ W ∧ r e ∉ W := ⟨hlW, mt (hlr_noncut e he1 he2).mpr hlW⟩
              exact Or.inr (Or.inl ⟨hlr, h2 (mem_filter.mpr ⟨mem_univ _, heC⟩)⟩)
      -- Split on whether `e1 ∈ C`:
      by_cases he1C : e1 ∈ C
      · -- `C` crosses `{e1, e2}`! Then BOTH `C1` and `C2` are circuits!
        have hCc : IsCircuit ends C := hC.resolve_left (fun h => by rw [h] at he1C; simp at he1C)
        have hC12_ev := hproj_even C hCc.2.1
        have hC1_circ : IsCircuit ends1 C1 := by
          refine ⟨⟨.inr (), mem_filter.mpr ⟨mem_univ _, he1C⟩⟩, hC12_ev.1, ?_⟩
          intro B hB hBne hBev
          by_cases hfB : (.inr () : E1) ∈ B
          · -- Glue `B` with `C2` to get an even subgraph `B' ⊆ C` with `e1 ∈ B'`, hence `B' = C`!
            have hB'ev : IsEven ends (glueSet B C2) :=
              hglue_even B C2 hBev hC12_ev.2 (by simp [C2, hfB, he1C])
            have hB'sub : glueSet B C2 ⊆ C := by
              intro e he
              rcases (mem_filter.mp he).2 with ⟨hlr, h1⟩ | ⟨hlrn, h2⟩ | ⟨h12, _⟩
              · exact (mem_filter.mp (hB h1)).2
              · exact (mem_filter.mp h2).2
              · rcases h12 with rfl | rfl; exact he1C; exact he12_C.mp he1C
            have hB'ne : (glueSet B C2).Nonempty :=
              ⟨e1, mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨Or.inl rfl, hfB⟩)⟩⟩
            have hB'eq : glueSet B C2 = C := hCc.2.2 _ hB'sub hB'ne hB'ev
            ext e; constructor
            · exact fun h => hB h
            · intro heC1
              cases e with
              | inr u => cases u; exact hfB
              | inl e' =>
                have : e'.1 ∈ glueSet B C2 := hB'eq.symm ▸ (mem_filter.mp heC1).2
                rcases (mem_filter.mp this).2 with ⟨hlr, h1⟩ | ⟨hlrn, _⟩ | ⟨h12, _⟩
                · exact h1
                · exact (hlrn.1 e'.2.1).elim
                · rcases h12 with h | h <;> [exact ((hE1i_ne e').1 h).elim; exact ((hE1i_ne e').2 h).elim]
          · -- Glue `B` with `∅` to get a nonempty even subgraph `B' ⊆ C` with `e1 ∉ B'`, impossible!
            have hB'ev : IsEven ends (glueSet B ∅) :=
              hglue_even B ∅ hBev (fun _ => by simp) (by simp [hfB])
            have hB'sub : glueSet B ∅ ⊆ C := by
              intro e he
              rcases (mem_filter.mp he).2 with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
              · exact (mem_filter.mp (hB h1)).2
              · simp at h2
              · exact (hfB h3).elim
            obtain ⟨b, hbB⟩ := hBne
            have hB'ne : (glueSet B ∅).Nonempty := by
              cases b with
              | inr u => cases u; exact (hfB hbB).elim
              | inl b' => exact ⟨b'.1, mem_filter.mpr ⟨mem_univ _, Or.inl ⟨b'.2, hbB⟩⟩⟩
            have hB'eq := hCc.2.2 _ hB'sub hB'ne hB'ev
            have he1_in : e1 ∈ glueSet B ∅ := hB'eq.symm ▸ he1C
            rcases (mem_filter.mp he1_in).2 with ⟨hlr, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
            · exact ((hE1i_ne ⟨e1, hlr⟩).1 rfl).elim
            · simp at h2
            · exact (hfB h3).elim
        have hC2_circ : IsCircuit ends2 C2 := by
          refine ⟨⟨.inr (), mem_filter.mpr ⟨mem_univ _, he1C⟩⟩, hC12_ev.2, ?_⟩
          intro B hB hBne hBev
          by_cases hfB : (.inr () : E2) ∈ B
          · have hB'ev : IsEven ends (glueSet C1 B) :=
              hglue_even C1 B hC12_ev.1 hBev (by simp [C1, hfB, he1C])
            have hB'sub : glueSet C1 B ⊆ C := by
              intro e he
              rcases (mem_filter.mp he).2 with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨h12, _⟩
              · exact (mem_filter.mp h1).2
              · exact (mem_filter.mp (hB h2)).2
              · rcases h12 with rfl | rfl; exact he1C; exact he12_C.mp he1C
            have hB'ne : (glueSet C1 B).Nonempty :=
              ⟨e1, mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨Or.inl rfl, mem_filter.mpr ⟨mem_univ _, he1C⟩⟩)⟩⟩
            have hB'eq : glueSet C1 B = C := hCc.2.2 _ hB'sub hB'ne hB'ev
            ext e; constructor
            · exact fun h => hB h
            · intro heC2
              cases e with
              | inr u => cases u; exact hfB
              | inl e' =>
                have : e'.1 ∈ glueSet C1 B := hB'eq.symm ▸ (mem_filter.mp heC2).2
                rcases (mem_filter.mp this).2 with ⟨hlr, _⟩ | ⟨hlrn, h2⟩ | ⟨h12, _⟩
                · exact (e'.2.1 hlr.1).elim
                · exact h2
                · rcases h12 with h | h <;> [exact ((hE2i_ne e').1 h).elim; exact ((hE2i_ne e').2 h).elim]
          · have hB'ev : IsEven ends (glueSet ∅ B) :=
              hglue_even ∅ B (fun _ => by simp) hBev (by simp [hfB])
            have hB'sub : glueSet ∅ B ⊆ C := by
              intro e he
              rcases (mem_filter.mp he).2 with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
              · simp at h1
              · exact (mem_filter.mp (hB h2)).2
              · simp at h3
            obtain ⟨b, hbB⟩ := hBne
            have hB'ne : (glueSet ∅ B).Nonempty := by
              cases b with
              | inr u => cases u; exact (hfB hbB).elim
              | inl b' => exact ⟨b'.1, mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl ⟨b'.2, hbB⟩)⟩⟩
            have hB'eq := hCc.2.2 _ hB'sub hB'ne hB'ev
            have he1_in : e1 ∈ glueSet ∅ B := hB'eq.symm ▸ he1C
            rcases (mem_filter.mp he1_in).2 with ⟨_, h1⟩ | ⟨hlrn, _⟩ | ⟨_, h3⟩
            · simp at h1
            · exact ((hE2i_ne ⟨e1, hlrn⟩).1 rfl).elim
            · simp at h3
        obtain ⟨U1, A1, B1, hCU1, hU1, hA1, hB1, hcov1⟩ := ih W.card hWltN V1 E1 (Fintype.card_coe W)
          ends1 l1 r1 (fun _ => rfl) hloop1 hcub1 hbr1 C1 (Or.inr hC1_circ)
        obtain ⟨U2, A2, B2, hCU2, hU2, hA2, hB2, hcov2⟩ := ih Wᶜ.card hWcltN V2 E2 (Fintype.card_coe Wᶜ)
          ends2 l2 r2 (fun _ => rfl) hloop2 hcub2 hbr2 C2 (Or.inr hC2_circ)
        have hfU1 : (.inr () : E1) ∈ U1 := hCU1 (mem_filter.mpr ⟨mem_univ _, he1C⟩)
        have hfU2 : (.inr () : E2) ∈ U2 := hCU2 (mem_filter.mpr ⟨mem_univ _, he1C⟩)
        obtain ⟨A2', B2', hA2', hB2', hcov2', hAag, hBag⟩ := align_cover_fixedU ends2 (.inr ())
          U2 A2 B2 hU2 hA2 hB2 hcov2 hfU2 (decide ((.inr () : E1) ∈ A1)) (decide ((.inr () : E1) ∈ B1))
        refine ⟨glueSet U1 U2, glueSet A1 A2', glueSet B1 B2',
          hC_sub_glue U1 U2 hCU1 hCU2,
          hglue_even U1 U2 hU1 hU2 (by simp [hfU1, hfU2]),
          hglue_even A1 A2' hA1 hA2' (by simpa [decide_eq_decide] using hAag.symm),
          hglue_even B1 B2' hB1 hB2' (by simpa [decide_eq_decide] using hBag.symm),
          hglue_cov U1 A1 B1 U2 A2' B2' hcov1 hcov2'⟩
      · -- `e1 ∉ C` (and hence `e2 ∉ C`), so at least one of `C1, C2` is empty!
        have he2C : e2 ∉ C := mt he12_C.mpr he1C
        have hC12_case : (C1 = ∅ ∨ IsCircuit ends1 C1) ∧ (C2 = ∅ ∨ IsCircuit ends2 C2) ∧
            (C1 = ∅ ∨ C2 = ∅) := by
          rcases hC with rfl | hCc
          · have hC1e : C1 = ∅ := by ext e; cases e <;> simp [C1]
            have hC2e : C2 = ∅ := by ext e; cases e <;> simp [C2]
            exact ⟨Or.inl hC1e, Or.inl hC2e, Or.inl hC1e⟩
          · have hC12_ev := hproj_even C hCc.2.1
            have hf1n : (.inr () : E1) ∉ C1 := by simp [C1, he1C]
            have hf2n : (.inr () : E2) ∉ C2 := by simp [C2, he1C]
            -- `C1` and `C2` cannot both be nonempty (else `glueSet C1 ∅ ⊂ C` is nonempty even!).
            have hnotboth : C1 = ∅ ∨ C2 = ∅ := by
              by_contra h
              push Not at h
              obtain ⟨h1ne', h2ne'⟩ := h
              have hG1ev : IsEven ends (glueSet C1 ∅) :=
                hglue_even C1 ∅ hC12_ev.1 (fun _ => by simp) (by simp [hf1n])
              have hG1sub : glueSet C1 ∅ ⊆ C := by
                intro e he
                rcases (mem_filter.mp he).2 with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
                · exact (mem_filter.mp h1).2
                · simp at h2
                · exact (hf1n h3).elim
              obtain ⟨a, ha⟩ := h1ne'
              have hG1ne : (glueSet C1 ∅).Nonempty := by
                cases a with
                | inr u => cases u; exact (hf1n ha).elim
                | inl a' => exact ⟨a'.1, mem_filter.mpr ⟨mem_univ _, Or.inl ⟨a'.2, ha⟩⟩⟩
              have heq := hCc.2.2 _ hG1sub hG1ne hG1ev
              obtain ⟨b, hb⟩ := h2ne'
              cases b with
              | inr u => cases u; exact hf2n hb
              | inl b' =>
                have : b'.1 ∈ glueSet C1 ∅ := heq.symm ▸ (mem_filter.mp hb).2
                rcases (mem_filter.mp this).2 with ⟨hlr, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
                · exact b'.2.1 hlr.1
                · simp at h2
                · exact hf1n h3
            rcases hnotboth with h1e | h2e
            · -- `C1 = ∅`, so `C2` is a circuit!
              have hC2_ne : C2.Nonempty := by
                obtain ⟨e, heC⟩ := hCc.1
                have he1 : e ≠ e1 := fun h => he1C (h ▸ heC)
                have he2 : e ≠ e2 := fun h => he2C (h ▸ heC)
                have hlnW : l e ∉ W := by
                  intro hlW
                  have hlr : l e ∈ W ∧ r e ∈ W := ⟨hlW, (hlr_noncut e he1 he2).mp hlW⟩
                  have : (.inl ⟨e, hlr⟩ : E1) ∈ C1 := mem_filter.mpr ⟨mem_univ _, heC⟩
                  rw [h1e] at this; simp at this
                have hlr : l e ∉ W ∧ r e ∉ W := ⟨hlnW, mt (hlr_noncut e he1 he2).mpr hlnW⟩
                exact ⟨.inl ⟨e, hlr⟩, mem_filter.mpr ⟨mem_univ _, heC⟩⟩
              refine ⟨Or.inl h1e, Or.inr ⟨hC2_ne, hC12_ev.2, ?_⟩, Or.inl h1e⟩
              intro B hB hBne hBev
              have hfB : (.inr () : E2) ∉ B := fun h => hf2n (hB h)
              have hB'ev := hglue_even ∅ B (fun _ => by simp) hBev (by simp [hfB])
              have hB'sub : glueSet ∅ B ⊆ C := by
                intro e he
                rcases (mem_filter.mp he).2 with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
                · simp at h1
                · exact (mem_filter.mp (hB h2)).2
                · simp at h3
              obtain ⟨b, hb⟩ := hBne
              have hB'ne : (glueSet ∅ B).Nonempty := by
                cases b with
                | inr u => cases u; exact (hfB hb).elim
                | inl b' => exact ⟨b'.1, mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl ⟨b'.2, hb⟩)⟩⟩
              have heq := hCc.2.2 _ hB'sub hB'ne hB'ev
              ext e; constructor
              · exact fun h => hB h
              · intro heC2
                cases e with
                | inr u => cases u; exact (hf2n heC2).elim
                | inl e' =>
                  have : e'.1 ∈ glueSet ∅ B := heq.symm ▸ (mem_filter.mp heC2).2
                  rcases (mem_filter.mp this).2 with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
                  · simp at h1
                  · exact h2
                  · simp at h3
            · -- `C2 = ∅`, so `C1` is a circuit!
              have hC1_ne : C1.Nonempty := by
                obtain ⟨e, heC⟩ := hCc.1
                have he1 : e ≠ e1 := fun h => he1C (h ▸ heC)
                have he2 : e ≠ e2 := fun h => he2C (h ▸ heC)
                have hlW : l e ∈ W := by
                  by_contra hlnW
                  have hlr : l e ∉ W ∧ r e ∉ W := ⟨hlnW, mt (hlr_noncut e he1 he2).mpr hlnW⟩
                  have : (.inl ⟨e, hlr⟩ : E2) ∈ C2 := mem_filter.mpr ⟨mem_univ _, heC⟩
                  rw [h2e] at this; simp at this
                have hlr : l e ∈ W ∧ r e ∈ W := ⟨hlW, (hlr_noncut e he1 he2).mp hlW⟩
                exact ⟨.inl ⟨e, hlr⟩, mem_filter.mpr ⟨mem_univ _, heC⟩⟩
              refine ⟨Or.inr ⟨hC1_ne, hC12_ev.1, ?_⟩, Or.inl h2e, Or.inr h2e⟩
              intro B hB hBne hBev
              have hfB : (.inr () : E1) ∉ B := fun h => hf1n (hB h)
              have hB'ev := hglue_even B ∅ hBev (fun _ => by simp) (by simp [hfB])
              have hB'sub : glueSet B ∅ ⊆ C := by
                intro e he
                rcases (mem_filter.mp he).2 with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
                · exact (mem_filter.mp (hB h1)).2
                · simp at h2
                · exact (hfB h3).elim
              obtain ⟨b, hb⟩ := hBne
              have hB'ne : (glueSet B ∅).Nonempty := by
                cases b with
                | inr u => cases u; exact (hfB hb).elim
                | inl b' => exact ⟨b'.1, mem_filter.mpr ⟨mem_univ _, Or.inl ⟨b'.2, hb⟩⟩⟩
              have heq := hCc.2.2 _ hB'sub hB'ne hB'ev
              ext e; constructor
              · exact fun h => hB h
              · intro heC1
                cases e with
                | inr u => cases u; exact (hf1n heC1).elim
                | inl e' =>
                  have : e'.1 ∈ glueSet B ∅ := heq.symm ▸ (mem_filter.mp heC1).2
                  rcases (mem_filter.mp this).2 with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
                  · exact h1
                  · simp at h2
                  · exact (hfB h3).elim
        obtain ⟨U1, A1, B1, hCU1, hU1, hA1, hB1, hcov1⟩ := ih W.card hWltN V1 E1 (Fintype.card_coe W)
          ends1 l1 r1 (fun _ => rfl) hloop1 hcub1 hbr1 C1 hC12_case.1
        obtain ⟨U2, A2, B2, hCU2, hU2, hA2, hB2, hcov2⟩ := ih Wᶜ.card hWcltN V2 E2 (Fintype.card_coe Wᶜ)
          ends2 l2 r2 (fun _ => rfl) hloop2 hcub2 hbr2 C2 hC12_case.2.1
        rcases hC12_case.2.2 with h1e | h2e
        · -- `C1 = ∅`: align `(U1, A1, B1)` to match `(U2, A2, B2)` at `.inr ()`!
          have hnz : decide ((.inr () : E2) ∈ U2) = true ∨ decide ((.inr () : E2) ∈ A2) = true ∨
              decide ((.inr () : E2) ∈ B2) = true := by
            rcases hcov2 (.inr ()) with h | h | h <;> simp [h]
          obtain ⟨U1', A1', B1', hU1', hA1', hB1', hcov1', mU, mA, mB⟩ :=
            align_cover_free ends1 (.inr ()) U1 A1 B1 hU1 hA1 hB1 hcov1
              (decide ((.inr () : E2) ∈ U2)) (decide ((.inr () : E2) ∈ A2))
              (decide ((.inr () : E2) ∈ B2)) hnz
          refine ⟨glueSet U1' U2, glueSet A1' A2, glueSet B1' B2,
            hC_sub_glue U1' U2 (by rw [h1e]; exact empty_subset _) hCU2,
            hglue_even U1' U2 hU1' hU2 (by simpa [decide_eq_decide] using mU),
            hglue_even A1' A2 hA1' hA2 (by simpa [decide_eq_decide] using mA),
            hglue_even B1' B2 hB1' hB2 (by simpa [decide_eq_decide] using mB),
            hglue_cov U1' A1' B1' U2 A2 B2 hcov1' hcov2⟩
        · -- `C2 = ∅`: align `(U2, A2, B2)` to match `(U1, A1, B1)` at `.inr ()`!
          have hnz : decide ((.inr () : E1) ∈ U1) = true ∨ decide ((.inr () : E1) ∈ A1) = true ∨
              decide ((.inr () : E1) ∈ B1) = true := by
            rcases hcov1 (.inr ()) with h | h | h <;> simp [h]
          obtain ⟨U2', A2', B2', hU2', hA2', hB2', hcov2', mU, mA, mB⟩ :=
            align_cover_free ends2 (.inr ()) U2 A2 B2 hU2 hA2 hB2 hcov2
              (decide ((.inr () : E1) ∈ U1)) (decide ((.inr () : E1) ∈ A1))
              (decide ((.inr () : E1) ∈ B1)) hnz
          refine ⟨glueSet U1 U2', glueSet A1 A2', glueSet B1 B2',
            hC_sub_glue U1 U2' hCU1 (by rw [h2e]; exact empty_subset _),
            hglue_even U1 U2' hU1 hU2' (by simpa [decide_eq_decide] using mU.symm),
            hglue_even A1 A2' hA1 hA2' (by simpa [decide_eq_decide] using mA.symm),
            hglue_even B1 B2' hB1 hB2' (by simpa [decide_eq_decide] using mB.symm),
            hglue_cov U1 A1 B1 U2' A2' B2' hcov1 hcov2'⟩

/-- Main 3-even-subgraph cover theorem proved by strong induction on `Fintype.card V`. -/
private theorem exists_cover_strong (N : ℕ) :
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E],
      Fintype.card V = N →
      ∀ (ends : E → Sym2 V) (l r : E → V), (∀ e, ends e = s(l e, r e)) →
      (∀ e, ¬ (ends e).IsDiag) →
      (∀ v, (univ.filter fun e => v ∈ ends e).card = 3) →
      Bridgeless ends →
      ∀ C : Finset E, (C = ∅ ∨ IsCircuit ends C) →
      ∃ U A B : Finset E, C ⊆ U ∧ IsEven ends U ∧ IsEven ends A ∧ IsEven ends B ∧
        ∀ e : E, e ∈ U ∨ e ∈ A ∨ e ∈ B := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro V E _ _ _ _ hN ends l r hend hloop hcub hbr C hC
    by_cases h3ec : ∀ W : Finset V, W.Nonempty → W ≠ univ → 3 ≤ (cutEdges l r W).card
    · exact solve_3ec_cover ends l r hend hloop hcub h3ec C hC
    push Not at h3ec
    obtain ⟨W, hWne, hWprop, hWlt⟩ := h3ec
    have hW1 : (cutEdges l r W).card ≠ 1 := cut_card_ne_one ends l r hend hbr W
    have hWltN : W.card < N := by
      rw [← hN]
      have := card_lt_card (ssubset_univ_iff.mpr hWprop)
      rwa [card_univ] at this
    have hWcltN : Wᶜ.card < N := by
      rw [← hN, card_compl]
      have := card_pos.mpr hWne
      omega
    have h02 : (cutEdges l r W).card = 0 ∨ (cutEdges l r W).card = 2 := by omega
    rcases h02 with hcut0 | hcut2
    · exact exists_cover_strong_0cut ih ends l r hend hloop hcub hbr C hC W hWltN hWcltN hcut0
    · exact exists_cover_strong_2cut ih ends l r hend hloop hcub hbr C hC W hWltN hWcltN hcut2

/-- Convert a 3-even-subgraph cover `(U, A, B)` with `C ⊆ U` into `col : E → Fin 3` avoiding
monochromatic odd cuts. -/
private lemma col_of_cover {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (l r : E → V) (hend : ∀ e, ends e = s(l e, r e))
    (hloop : ∀ e, ¬ (ends e).IsDiag)
    (C U A B : Finset E) (hCU : C ⊆ U) (hU : IsEven ends U) (hA : IsEven ends A) (hB : IsEven ends B)
    (hcov : ∀ e : E, e ∈ U ∨ e ∈ A ∨ e ∈ B) :
    ∃ col : E → Fin 3, (∀ e ∈ C, col e = 0) ∧
      ∀ i (p : V → ZMod 2), (∀ e, col e ≠ i → p (l e) = p (r e)) →
        ∑ e, (p (l e) + p (r e)) = 0 := by
  have hne : ∀ e, l e ≠ r e := fun e h => hloop e (by rw [hend, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  let col : E → Fin 3 := fun e => if e ∈ U then 0 else if e ∈ A then 1 else 2
  let F : Fin 3 → Finset E := ![U, A, B]
  have hFev : ∀ i : Fin 3, IsEven ends (F i) := fun i => by fin_cases i <;> assumption
  have hmem : ∀ (i : Fin 3) (e : E), col e = i → e ∈ F i := by
    intro i e hcol
    dsimp only [col] at hcol
    fin_cases i
    · change e ∈ U
      by_contra h
      simp only [h, ↓reduceIte] at hcol
      split_ifs at hcol <;> simp at hcol
    · change e ∈ A
      by_cases hU' : e ∈ U
      · simp [hU'] at hcol
      · by_cases hA' : e ∈ A
        · exact hA'
        · simp [hU', hA'] at hcol
    · change e ∈ B
      by_cases hU' : e ∈ U
      · simp [hU'] at hcol
      · by_cases hA' : e ∈ A
        · simp [hU', hA'] at hcol
        · exact (hcov e).resolve_left hU' |>.resolve_left hA'
  refine ⟨col, fun e heC => by simp [col, hCU heC], ?_⟩
  intro i p hp
  have hsum_F : ∑ e : E, (p (l e) + p (r e)) = ∑ e ∈ F i, (p (l e) + p (r e)) := by
    rw [← sum_subset (subset_univ (F i))]
    intro e _ heF
    have hne_i : col e ≠ i := fun h => heF (hmem i e h)
    rw [hp e hne_i]
    exact CharTwo.add_self_eq_zero _
  rw [hsum_F]
  have h1 : ∀ e : E, p (l e) + p (r e) = ∑ v : V, if v ∈ ends e then p v else 0 := by
    intro e
    have heq : (univ.filter fun v => v ∈ ends e) = {l e, r e} := by
      ext v; simp [hend, Sym2.mem_iff]
    rw [← sum_filter, heq, sum_pair (hne e)]
  calc ∑ e ∈ F i, (p (l e) + p (r e))
      = ∑ e ∈ F i, ∑ v : V, if v ∈ ends e then p v else 0 := sum_congr rfl fun e _ => h1 e
    _ = ∑ v : V, ∑ e ∈ F i, if v ∈ ends e then p v else 0 := sum_comm
    _ = ∑ v : V, (((F i).filter fun e => v ∈ ends e).card : ZMod 2) * p v := by
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ = 0 := by
        refine sum_eq_zero fun v _ => ?_
        obtain ⟨k, hk⟩ := hFev i v
        have h0 : (((F i).filter fun e => v ∈ ends e).card : ZMod 2) = 0 := by
          rw [hk, Nat.cast_add]; exact CharTwo.add_self_eq_zero _
        rw [h0, zero_mul]

end Reduction

end OMA.P_opg_strong_5_cycle_double_cover_conjecture_R3_H2_R2_H1

theorem OMA.solution : OMA.R_opg_strong_5_cycle_double_cover_conjecture_R3_H2_R2.H1 := by
  intro V E _ _ _ _ ends l r hend hloop hcub hbr C hC _
  obtain ⟨U, A, B, hCU, hU, hA, hB, hcov⟩ :=
    OMA.P_opg_strong_5_cycle_double_cover_conjecture_R3_H2_R2_H1.exists_cover_strong
      (Fintype.card V) V E rfl ends l r hend hloop hcub hbr C (Or.inr hC)
  exact OMA.P_opg_strong_5_cycle_double_cover_conjecture_R3_H2_R2_H1.col_of_cover
    ends l r hend hloop C U A B hCU hU hA hB hcov
