import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R3

-- Reduction LatinSquare.latinSquareNearTransversal.R3.H2.R1
-- Credit: @czm111111
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b75d77bf56530edca7cc88e1a20687b1d01b588d/reductions/LatinSquare.latinSquareNearTransversal.R3.lean
-- The single-path argument extends the palette method of D. E. Woolbright,
-- J. Combin. Theory A 24 (1978), 235–237.

/-!
# Repetitions and missing symbols in the unused rectangle

For a partial transversal of length k write d = n - k. The unused rows
and unused columns cut out a d by d rectangle. If the transversal is
longest, all its corner entries are matched symbols.

* At most k - d² symbols can occur more than once there. Track a single
  initially free row on each path in the palette argument.
* When d ≥ 2, on every feasible column support there is a matching with
  a matched symbol missing from the rectangle. The proof uses two
  alternative swaps in one free row and a change of column support.
* Hence d² < k for d ≥ 2. The strict inequality below does not depend on
  either remaining hypothesis.
-/

namespace OMA.R_LatinSquare_latinSquareNearTransversal_R3_H2_R1

open Finset
open scoped Classical

variable {n : ℕ} {L : LatinSquare n} {C : Finset (Fin n)} {f : Fin n → Fin n}

/-- Put a fresh value at j. This works both for a previously unused column
and for exchanging one cell of a matching. -/
private lemma inj_change (hf : Set.InjOn f C) {j x : Fin n} (hx : x ∉ C.image f)
    {g : Fin n → Fin n} (hnew : g j = x) (hsame : ∀ i, i ≠ j → g i = f i)
    {D : Finset (Fin n)} (hD : D ⊆ insert j C) : Set.InjOn g D := by
  intro a ha b hb hab
  have ha' := mem_insert.mp (hD ha)
  have hb' := mem_insert.mp (hD hb)
  by_cases aj : a = j
  · by_cases bj : b = j
    · exact aj.trans bj.symm
    rw [aj, hnew, hsame b bj] at hab
    exact (hx (mem_image.mpr ⟨_, hb'.resolve_left bj, hab.symm⟩)).elim
  rw [hsame a aj] at hab
  by_cases bj : b = j
  · rw [bj, hnew] at hab
    exact (hx (mem_image.mpr ⟨_, ha'.resolve_left aj, hab⟩)).elim
  rw [hsame b bj] at hab
  exact hf (ha'.resolve_left aj) (hb'.resolve_left bj) hab

/-- A fresh row and symbol in a fresh column enlarge the partial transversal. -/
private lemma enlarge (hf : Set.InjOn f C)
    (hs : Set.InjOn (fun j => L.mat (f j) j) C)
    {r j : Fin n} (hj : j ∉ C) (hr : r ∉ C.image f)
    (hz : L.mat r j ∉ C.image fun i => L.mat (f i) i) :
    ∃ D : Finset (Fin n), D.card = C.card + 1 ∧
      ∃ g : Fin n → Fin n, Set.InjOn g D ∧ Set.InjOn (fun i => L.mat (g i) i) D := by
  let g := Function.update f j r
  have hgj : g j = r := Function.update_self _ _ _
  have hg (i) (hi : i ≠ j) : g i = f i := Function.update_of_ne hi _ _
  refine ⟨insert j C, card_insert_of_notMem hj, g, inj_change hf hr hgj hg Subset.rfl,
    inj_change hs hz (j := j) ?_ ?_ Subset.rfl⟩
  · exact congrArg (fun a => L.mat a j) hgj
  · exact fun i hi => congrArg (fun a => L.mat a i) (hg i hi)

/-- Strengthen the parent palette lemma. Unmatched initial rows other
than one stay free and off the path. The last displaced symbol is free. -/
private lemma path
    (hf : Set.InjOn f C) (hs : Set.InjOn (fun j => L.mat (f j) j) C)
    (hmax : ∀ D : Finset (Fin n), ∀ g : Fin n → Fin n,
      Set.InjOn g D → Set.InjOn (fun j => L.mat (g j) j) D → D.card ≤ C.card)
    (S : Finset (Fin n)) (hS : Disjoint S (C.image fun j => L.mat (f j) j)) :
    ∃ A : Finset (Fin n), (n - C.card) * (S.card + 1) ≤ A.card ∧
      (C.image f)ᶜ ⊆ A ∧
      ∀ a ∈ A, ∃ g : Fin n → Fin n, Set.InjOn g C ∧
        Set.InjOn (fun j => L.mat (g j) j) C ∧
        (C.image fun j => L.mat (g j) j) ⊆ (C.image fun j => L.mat (f j) j) ∪ S ∧
        a ∉ C.image g ∧ (∀ j ∈ C, f j ∉ A → g j = f j) ∧
        (∃ x, ∀ y ∉ C.image f, y ≠ x → y ∉ C.image g ∧ y ≠ a) ∧
        ∀ j ∈ C, f j = a → L.mat (f j) j ∉ C.image fun i => L.mat (g i) i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨(C.image f)ᶜ, ?_, Subset.rfl, fun a ha =>
        ⟨f, hf, hs, subset_union_left, mem_compl.mp ha, fun _ _ _ => rfl,
          ⟨a, fun _ hy h => ⟨hy,h⟩⟩, ?_⟩⟩
      · simp [card_compl, card_image_of_injOn hf]
      · intro j hj eq
        exact (mem_compl.mp ha (mem_image.mpr ⟨j,hj,eq⟩)).elim
  | @insert z S hz ih =>
      rw [disjoint_insert_left] at hS
      obtain ⟨A, hcard, hfree, witness⟩ := ih hS.2
      -- In each exposed row take the unique column of the fresh symbol.
      have ex (a : Fin n) := (Finite.surjective_of_injective (L.row_injective a)) z
      choose q hq using ex
      have inj : Function.Injective q := by
        intro a b hab
        apply L.col_injective (q b)
        change L.mat a (q b) = L.mat b (q b)
        exact (congrArg (L.mat a) hab.symm).trans ((hq a).trans (hq b).symm)
      have fresh : z ∉ (C.image fun j => L.mat (f j) j) ∪ S :=
        fun h => (mem_union.mp h).elim hS.1 hz
      have inside : A.image q ⊆ C := by
        intro j hj
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
        obtain ⟨g, hg, ht, hsub, hmiss, _⟩ := witness a ha
        by_contra ho
        have hn : L.mat a (q a) ∉ C.image fun i => L.mat (g i) i := by
          rw [hq]
          exact fun h => fresh (hsub h)
        obtain ⟨D, hD, u, hu, hv⟩ := enlarge hg ht ho hmiss hn
        exact (Nat.not_succ_le_self _) (hD ▸ hmax D u hu hv)
      let B := (A.image q).image f
      have hB : B ⊆ C.image f := image_mono f inside
      refine ⟨A ∪ B, ?_, hfree.trans subset_union_left, ?_⟩
      · have dis : Disjoint (C.image f)ᶜ B :=
          disjoint_left.mpr fun _ hu hv => mem_compl.mp hu (hB hv)
        have sizeB : B.card = A.card := by
          rw [show B = (A.image q).image f from rfl, card_image_of_injOn
            (hf.mono (show (↑(A.image q) : Set (Fin n)) ⊆ ↑C from inside)),
            card_image_of_injective _ inj]
        have sz := card_le_card (union_subset_union hfree (Subset.refl B))
        rw [card_union_of_disjoint dis, card_compl, Fintype.card_fin,
          card_image_of_injOn hf, sizeB] at sz
        rw [card_insert_of_notMem hz, Nat.mul_succ]
        omega
      · intro a ha
        by_cases old : a ∈ A
        · obtain ⟨g, hg, ht, hsub, hmiss, fix, fewer, last⟩ := witness a old
          exact ⟨g, hg, ht, hsub.trans (union_subset_union (Subset.refl _) (subset_insert _ _)),
            hmiss, fun j hj h => fix j hj (fun h' => h (mem_union_left _ h')), fewer, last⟩
        obtain ⟨j, hj, rfl⟩ := mem_image.mp ((mem_union.mp ha).resolve_left old : a ∈ B)
        have hjC := inside hj
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hj
        obtain ⟨g, hg, ht, hsub, hmiss, fix, ⟨x, hx⟩, _⟩ := witness r hr
        have fixed := fix _ hjC old
        let u := Function.update g (q r) r
        have ux : u (q r) = r := Function.update_self _ _ _
        have same (i) (hi : i ≠ q r) : u i = g i := Function.update_of_ne hi _ _
        refine ⟨u, inj_change hg hmiss ux same (subset_insert _ _), inj_change ht
          (show z ∉ C.image (fun j => L.mat (g j) j) from fun h => fresh (hsub h))
          (j := q r) ?_ ?_ (subset_insert _ _), ?_, ?_, ?_, ⟨x, ?_⟩, ?_⟩
        · rw [ux, hq]
        · intro i hi
          rw [same i hi]
        · intro w hw
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
          by_cases he : i = q r
          · rw [he, ux, hq]
            exact mem_union_right _ (mem_insert_self _ _)
          · rw [same i he]
            exact union_subset_union (Subset.refl _) (subset_insert _ _)
              (hsub (mem_image_of_mem _ hi))
        · intro hw
          obtain ⟨i, hi, he⟩ := mem_image.mp hw
          by_cases heq : i = q r
          · rw [heq, ux] at he
            exact hmiss (mem_image.mpr ⟨_, hjC, fixed.trans he.symm⟩)
          · rw [same i heq] at he
            exact heq (hg hi hjC (he.trans fixed.symm))
        · intro i hi h
          have ne : i ≠ q r := by
            rintro rfl
            exact h (mem_union_right _ (mem_image_of_mem f hj))
          exact (same i ne).trans (fix i hi (fun h' => h (mem_union_left _ h')))
        · intro y hy hne
          obtain ⟨miss, ne⟩ := hx y hy hne
          refine ⟨?_, fun e => hy (mem_image.mpr ⟨_,hjC,e.symm⟩)⟩
          intro h
          obtain ⟨i, hi, he⟩ := mem_image.mp h
          by_cases heq : i = q r
          · rw [heq, ux] at he
            exact ne he.symm
          · exact miss (mem_image.mpr ⟨_, hi, (same i heq).symm.trans he⟩)
        · intro j hj eq hw
          have eqj : j = q r := hf hj hjC eq
          subst j
          obtain ⟨i, hi, he⟩ := mem_image.mp hw
          by_cases heq : i = q r
          · rw [heq, ux, hq] at he
            exact hS.1 (mem_image.mpr ⟨q r,hjC,he.symm⟩)
          · rw [same i heq] at he
            exact heq (ht hi hjC (he.trans (congrArg (fun y => L.mat y (q r)) fixed.symm)))

/-- A free row and a free column must meet in a used symbol. -/
private lemma covered (hf : Set.InjOn f C) (hs : Set.InjOn (fun j => L.mat (f j) j) C)
    (hmax : ∀ D : Finset (Fin n), ∀ g : Fin n → Fin n,
      Set.InjOn g D → Set.InjOn (fun j => L.mat (g j) j) D → D.card ≤ C.card)
    {r j : Fin n} (hr : r ∉ C.image f) (hj : j ∉ C) :
    L.mat r j ∈ C.image fun i => L.mat (f i) i := by
  by_contra hz
  obtain ⟨D, hD, u, hu, hv⟩ := enlarge hf hs hj hr hz
  have := hmax D u hu hv
  omega

/-- Outside a small set of exceptional symbols the entire unused
rectangle is rainbow. The bound counts symbols, not cells. -/
theorem repetitions (hf : Set.InjOn f C) (hs : Set.InjOn (fun j => L.mat (f j) j) C)
    (hmax : ∀ D : Finset (Fin n), ∀ g : Fin n → Fin n,
      Set.InjOn g D → Set.InjOn (fun j => L.mat (g j) j) D → D.card ≤ C.card) :
    let d := n - C.card
    let R := (C.image f)ᶜ
    let b := fun p : Fin n × Fin n => L.mat p.1 p.2
    ∃ B : Finset (Fin n), B.card + d*d ≤ C.card ∧
      Set.InjOn b (↑((R ×ˢ Cᶜ).filter fun p => b p ∉ B) : Set (Fin n × Fin n)) := by
  intro d R b
  let s := fun j => L.mat (f j) j
  obtain ⟨A, size, _, witness⟩ := path hf hs hmax (C.image s)ᶜ disjoint_compl_left
  rw [card_compl, Fintype.card_fin, card_image_of_injOn hs, Nat.mul_succ] at size
  let D := C.filter fun j => f j ∉ A
  let B := D.image s
  refine ⟨B, ?_, ?_⟩
  · have sub : D.image f ⊆ Aᶜ := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      exact mem_compl.mpr (mem_filter.mp hj).2
    have bound := card_le_card sub
    rw [card_image_of_injOn (hf.mono (show (↑D : Set (Fin n)) ⊆ ↑C from
      filter_subset _ _)), card_compl, Fintype.card_fin] at bound
    have hB : B.card ≤ D.card := card_image_le
    have hn := card_le_univ A
    rw [Fintype.card_fin] at hn
    unfold d
    omega
  · rintro ⟨r,i⟩ hp ⟨t,j⟩ hq eq
    obtain ⟨hp,light⟩ := mem_filter.mp hp
    obtain ⟨hq,_⟩ := mem_filter.mp hq
    obtain ⟨hr,hi⟩ := mem_product.mp hp
    obtain ⟨ht,hj⟩ := mem_product.mp hq
    change L.mat r i = L.mat t j at eq
    obtain ⟨c,hc,he⟩ := mem_image.mp (covered hf hs hmax (mem_compl.mp hr) (mem_compl.mp hi))
    change s c = L.mat r i at he
    have reach : f c ∈ A := by
      by_contra h
      exact light (mem_image.mpr ⟨c,mem_filter.mpr ⟨hc,h⟩,he⟩)
    obtain ⟨g, hg, hu, _, _, _, ⟨x, free⟩, last⟩ := witness _ reach
    have missing := last c hc rfl
    have rx : r = x := by
      by_contra h
      apply missing
      rw [show L.mat (f c) c = L.mat r i from he]
      exact covered hg hu hmax (free _ (mem_compl.mp hr) h).1 (mem_compl.mp hi)
    have tx : t = x := by
      by_contra h
      apply missing
      rw [show L.mat (f c) c = L.mat t j from he.trans eq]
      exact covered hg hu hmax (free _ (mem_compl.mp ht) h).1 (mem_compl.mp hj)
    have rt := rx.trans tx.symm
    rw [← rt] at eq ⊢
    exact Prod.ext rfl (L.row_injective r eq)

/-- Place a missing symbol z in the unused column c of the row
matched at i. Any corner occurrence of the displaced symbol must
be in column c itself, or the new matching extends immediately. -/
private lemma force_column
    (hf : Set.InjOn f C) (hs : Set.InjOn (fun j => L.mat (f j) j) C)
    (hmax : ∀ D : Finset (Fin n), ∀ g : Fin n → Fin n,
      Set.InjOn g D → Set.InjOn (fun j => L.mat (g j) j) D → D.card ≤ C.card)
    {i c r j : Fin n} (hi : i ∈ C) (hc : c ∉ C)
    (hz : L.mat (f i) c ∉ C.image fun a => L.mat (f a) a)
    (hr : r ∉ C.image f) (hj : j ∉ C) (eq : L.mat r j = L.mat (f i) i) : j = c := by
  by_contra ne
  let D := insert c (C.erase i)
  let g := Function.update f c (f i)
  have gc : g c = f i := Function.update_self _ _ _
  have same (a) (ha : a ≠ c) : g a = f a := Function.update_of_ne ha _ _
  have sub : (↑(C.erase i) : Set (Fin n)) ⊆ ↑C := erase_subset _ _
  have fresh : f i ∉ (C.erase i).image f := by
    intro h
    obtain ⟨a,ha,he⟩ := mem_image.mp h
    exact (mem_erase.mp ha).1 (hf (sub ha) hi he)
  have hg : Set.InjOn g D := inj_change (hf.mono sub) fresh gc same Subset.rfl
  have ht : Set.InjOn (fun a => L.mat (g a) a) D := by
    have hu : L.mat (f i) c ∉ (C.erase i).image fun a => L.mat (f a) a :=
      fun h => hz (image_mono _ (erase_subset _ _) h)
    exact inj_change (hs.mono sub) hu (j := c) (g := fun x => L.mat (g x) x)
      (congrArg (fun x => L.mat x c) gc)
      (fun a ha => congrArg (fun x => L.mat x a) (same a ha)) Subset.rfl
  have size : D.card = C.card := by
    have h : c ∉ C.erase i := fun hc' => hc (sub hc')
    rw [show D = insert c (C.erase i) from rfl, card_insert_of_notMem h, card_erase_add_one hi]
  have emptyR : r ∉ D.image g := by
    intro h
    obtain ⟨a,ha,he⟩ := mem_image.mp h
    apply hr
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_image.mpr ⟨_,hi,gc.symm.trans he⟩
    · have na : a ≠ c := fun e => hc (e ▸ sub ha)
      exact mem_image.mpr ⟨_,sub ha,(same a na).symm.trans he⟩
  have emptyC : j ∉ D := fun h =>
    (mem_insert.mp h).elim ne (fun h' => hj (sub h'))
  have conflict := covered hg ht (by rw [size]; exact hmax) emptyR emptyC
  obtain ⟨a,ha,he⟩ := mem_image.mp conflict
  rw [eq] at he
  rcases mem_insert.mp ha with rfl | ha
  · rw [gc] at he
    exact hz (mem_image.mpr ⟨_,hi,he.symm⟩)
  · have na : a ≠ c := fun e => hc (e ▸ sub ha)
    rw [same a na] at he
    exact (mem_erase.mp ha).1 (hs (sub ha) hi he)

/-- Replace the matched cell at i by a free row with a fresh symbol. -/
private lemma switch (hf : Set.InjOn f C) (hs : Set.InjOn (fun j => L.mat (f j) j) C)
    {i r : Fin n} (hi : i ∈ C) (hr : r ∉ C.image f)
    (hz : L.mat r i ∉ C.image fun a => L.mat (f a) a) :
    ∃ g : Fin n → Fin n, Set.InjOn g C ∧ Set.InjOn (fun a => L.mat (g a) a) C ∧
      g i = r ∧ (∀ j, j ≠ i → g j = f j) ∧
      (∀ t, t ≠ r → t ∉ C.image f → t ∉ C.image g) ∧
      L.mat (f i) i ∉ C.image fun a => L.mat (g a) a := by
  let g := Function.update f i r
  have gi : g i = r := Function.update_self _ _ _
  have same (a) (ha : a ≠ i) : g a = f a := Function.update_of_ne ha _ _
  refine ⟨g, inj_change hf hr gi same (subset_insert _ _), inj_change hs hz (j := i)
    (g := fun x => L.mat (g x) x)
    (congrArg (fun x => L.mat x i) gi)
    (fun j hj => congrArg (fun x => L.mat x j) (same j hj))
    (subset_insert _ _), gi, same, ?_, ?_⟩
  · intro t hne ht h
    obtain ⟨a,ha,he⟩ := mem_image.mp h
    by_cases eq : a = i
    · rw [eq, gi] at he
      exact hne he.symm
    · exact ht (mem_image.mpr ⟨_,ha,(same a eq).symm.trans he⟩)
  · intro h
    obtain ⟨a,ha,he⟩ := mem_image.mp h
    by_cases eq : a = i
    · rw [eq, gi] at he
      exact hz (mem_image.mpr ⟨_,hi,he.symm⟩)
    · rw [same a eq] at he
      exact eq (hs ha hi he)

/-- On every maximum support one can miss a matched symbol in the
unused rectangle. Two distinct fresh symbols are needed here. -/
theorem hole
    (hf : Set.InjOn f C) (hs : Set.InjOn (fun j => L.mat (f j) j) C)
    (hmax : ∀ D : Finset (Fin n), ∀ g : Fin n → Fin n,
      Set.InjOn g D → Set.InjOn (fun j => L.mat (g j) j) D → D.card ≤ C.card)
    (hd : 2 ≤ n - C.card) :
    ∃ g : Fin n → Fin n, Set.InjOn g C ∧ Set.InjOn (fun j => L.mat (g j) j) C ∧
      ∃ i ∈ C, ∀ t ∉ C.image g, ∀ j ∉ C, L.mat t j ≠ L.mat (g i) i := by
  by_contra! full
  have hR : 0 < (C.image f)ᶜ.card := by
    rw [card_compl, Fintype.card_fin, card_image_of_injOn hf]
    omega
  obtain ⟨r,hr⟩ := card_pos.mp hR
  have free := mem_compl.mp hr
  have hZ : 1 < (C.image fun j => L.mat (f j) j)ᶜ.card := by
    rw [card_compl, Fintype.card_fin, card_image_of_injOn hs]
    omega
  obtain ⟨z,hz,w,hw,ne⟩ := one_lt_card.mp hZ
  obtain ⟨i,rfl⟩ := (Finite.surjective_of_injective (L.row_injective r)) z
  obtain ⟨a,rfl⟩ := (Finite.surjective_of_injective (L.row_injective r)) w
  have hi : i ∈ C := by
    by_contra h
    exact (mem_compl.mp hz) (covered hf hs hmax free h)
  have ha : a ∈ C := by
    by_contra h
    exact (mem_compl.mp hw) (covered hf hs hmax free h)
  have nia : i ≠ a := fun e => ne (congrArg (L.mat r) e)
  -- In the original matching the symbol displaced at i has to occur
  -- in row r. Otherwise it survives in a free row after the switch.
  obtain ⟨g,hg,ht,gi,same,keep,lost⟩ := switch hf hs hi free (mem_compl.mp hz)
  obtain ⟨b,hb,c,hc,eb⟩ := full f hf hs i hi
  have br : b = r := by
    by_contra h
    apply lost
    rw [← eb]
    exact covered hg ht hmax (keep b h hb) hc
  subst b
  -- The incoming symbol can only be in the newly freed row f i.
  obtain ⟨u,hu,v,hv,eu⟩ := full g hg ht i hi
  rw [gi] at eu
  have ui : u = f i := by
    have old : u ∈ C.image f := by
      by_contra h
      apply mem_compl.mp hz
      rw [← eu]
      exact covered hf hs hmax h hv
    obtain ⟨j,hj,eq⟩ := mem_image.mp old
    by_cases e : j = i
    · exact eq.symm.trans (congrArg f e)
    · exact (hu (mem_image.mpr ⟨j,hj,(same j e).trans eq⟩)).elim
  subst u
  have vacant : L.mat (f i) v ∉ C.image fun j => L.mat (f j) j := by
    rw [eu]
    exact mem_compl.mp hz
  have cv := force_column hf hs hmax hi hv vacant free hc eb
  -- Switch at a instead. The same missing symbol still occurs in
  -- column v at row f i, forcing the same corner occurrence as before.
  obtain ⟨p,hp,hq,pa,other,_,_⟩ := switch hf hs ha free (mem_compl.mp hw)
  have still : L.mat (p i) v ∉ C.image fun j => L.mat (p j) j := by
    rw [other i nia, eu]
    intro h
    obtain ⟨j,hj,eq⟩ := mem_image.mp h
    by_cases e : j = a
    · rw [e, pa] at eq
      exact ne eq.symm
    · rw [other j e] at eq
      exact mem_compl.mp hz (mem_image.mpr ⟨j,hj,eq⟩)
  obtain ⟨t,ht',j,hj,eq⟩ := full p hp hq i hi
  have jv := force_column hp hq hmax hi hv still ht' hj eq
  rw [other i nia, ← eb, cv, jv] at eq
  have tr : t = r := L.col_injective v eq
  exact ht' (mem_image.mpr ⟨a,ha,pa.trans tr.symm⟩)

/-- The quadratic boundary cannot be attained for deficit at least two. -/
theorem strict_square
    (hf : Set.InjOn f C) (hs : Set.InjOn (fun j => L.mat (f j) j) C)
    (hmax : ∀ D : Finset (Fin n), ∀ g : Fin n → Fin n,
      Set.InjOn g D → Set.InjOn (fun j => L.mat (g j) j) D → D.card ≤ C.card)
    (hd : 2 ≤ n - C.card) : (n - C.card) * (n - C.card) < C.card := by
  obtain ⟨g,hg,hu,i,hi,miss⟩ := hole hf hs hmax hd
  obtain ⟨B,hB,inj⟩ := repetitions hg hu hmax
  by_contra! le
  have empty : B = ∅ := card_eq_zero.mp (by omega)
  let S := C.image fun j => L.mat (g j) j
  let P := (C.image g)ᶜ ×ˢ Cᶜ
  let b := fun p : Fin n × Fin n => L.mat p.1 p.2
  have all : Set.InjOn b P := by simpa [empty, b, P] using inj
  have sub : P.image b ⊆ S.erase (L.mat (g i) i) := by
    intro y hy
    obtain ⟨⟨r,j⟩,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨hr,hj⟩ := mem_product.mp hp
    exact mem_erase.mpr ⟨miss r (mem_compl.mp hr) j (mem_compl.mp hj),
      covered hg hu hmax (mem_compl.mp hr) (mem_compl.mp hj)⟩
  have small := (card_le_card sub).trans_lt (card_erase_lt_of_mem
    (show L.mat (g i) i ∈ S from mem_image_of_mem _ hi))
  rw [card_image_of_injOn all, show S.card = C.card from card_image_of_injOn hu] at small
  dsimp [P] at small
  rw [card_product, card_compl, card_compl, Fintype.card_fin, card_image_of_injOn hg] at small
  exact le.not_gt small

/-- A counting lemma for a rectangular array in which collisions
are confined to B. Each row is injective. -/
def H1 : Prop :=
  ∀ (m : ℕ) (R J B : Finset (Fin m)) (b : Fin m × Fin m → Fin m),
    (∀ r ∈ R, Set.InjOn (fun j => b (r,j)) J) →
    Set.InjOn b (↑((R ×ˢ J).filter fun p => b p ∉ B) : Set (Fin m × Fin m)) →
    R.card * J.card ≤ ((R ×ˢ J).image b).card + (R.card - 1) * B.card

/-- The remaining augmentation problem. On every support and with every
choice of matching the unused rectangle contains many distinct symbols
and is injective outside a specified small set of symbols. -/
def H2 : Prop :=
  ∀ (n k d : ℕ), k + d = n → 2 ≤ d → d*d < k → ∀ L : LatinSquare n,
    let good := fun (C : Finset (Fin n)) (g : Fin n → Fin n) =>
      Set.InjOn g C ∧ Set.InjOn (fun j => L.mat (g j) j) C
    let exposed := fun (C W : Finset (Fin n)) =>
      {r : Fin n | ∃ g : Fin n → Fin n, good C g ∧
        (C.image fun j => L.mat (g j) j) ⊆ W ∧ r ∉ C.image g}
    let b := fun p : Fin n × Fin n => L.mat p.1 p.2
    ∀ F : Finset (Finset (Fin n)),
      (∀ C, C ∈ F ↔ C.card = k ∧ ∃ g, good C g) →
      Nat.choose (2*d) d ≤ F.card →
      (∀ C ∈ F, ∀ W : Finset (Fin n), (∃ g, good C g ∧
        (C.image fun j => L.mat (g j) j) ⊆ W) →
        d * (W.card - k + 1) ≤ (exposed C W).ncard) →
      (∀ C ∈ F, ∀ g, good C g →
        let P := (C.image g)ᶜ ×ˢ Cᶜ
        d*d ≤ (P.image b).card + (d - 1) * (k - d*d) ∧
        ∃ B : Finset (Fin n), B.card + d*d ≤ k ∧
          Set.InjOn b (↑(P.filter fun p => b p ∉ B) : Set (Fin n × Fin n))) →
      ∃ D : Finset (Fin n), k < D.card ∧ ∃ g, good D g

theorem main : H1 → H2 → OMA.R_LatinSquare_latinSquareNearTransversal_R3.H2 := by
  intro count augment n k d nk hd _ L good exposed F spec many hpal
  by_contra none
  -- A larger matching gives the requested witness by restricting to
  -- any k of its columns and keeping one of the leftover cells.
  have maximal (D : Finset (Fin n)) (g : Fin n → Fin n)
      (hg : Set.InjOn g D) (hs : Set.InjOn (fun j => L.mat (g j) j) D) :
      D.card ≤ k := by
    by_contra! h
    obtain ⟨C,sub,sz⟩ := exists_subset_card_eq h.le
    obtain ⟨j,hj,miss⟩ := exists_mem_notMem_of_card_lt_card (show C.card < D.card by omega)
    have goodC : good C g := ⟨hg.mono sub,hs.mono sub⟩
    apply none
    refine ⟨C,(spec C).mpr ⟨sz,g,goodC⟩,C.image (fun i => L.mat (g i) i),
      g j, ⟨g,goodC,Subset.rfl,?_⟩,j,miss,?_⟩
    · intro e
      obtain ⟨i,hi,eq⟩ := mem_image.mp e
      exact miss (hg (sub hi) hj eq ▸ hi)
    · intro e
      obtain ⟨i,hi,eq⟩ := mem_image.mp e
      exact miss (hs (sub hi) hj eq ▸ hi)
  have strict : d*d < k := by
    obtain ⟨C,hC⟩ := card_pos.mp ((Nat.choose_pos (show d ≤ 2*d by omega)).trans_le many)
    obtain ⟨sz,f,hf,hs⟩ := (spec C).mp hC
    have dd : n - C.card = d := by omega
    have bound := strict_square hf hs (by rw [sz]; exact maximal) (by omega)
    rwa [dd,sz] at bound
  have rect (C : Finset (Fin n)) (hC : C ∈ F) (g : Fin n → Fin n) (hg : good C g) :
      let P := (C.image g)ᶜ ×ˢ Cᶜ
      let b := fun p : Fin n × Fin n => L.mat p.1 p.2
      d*d ≤ (P.image b).card + (d - 1) * (k - d*d) ∧
      ∃ B : Finset (Fin n), B.card + d*d ≤ k ∧
        Set.InjOn b (↑(P.filter fun p => b p ∉ B) : Set (Fin n × Fin n)) := by
    intro P b
    have sz := ((spec C).mp hC).1
    have dd : n - C.card = d := by omega
    obtain ⟨B,hB,inj⟩ := repetitions hg.1 hg.2 (by rw [sz]; exact maximal)
    rw [dd,sz] at hB
    refine ⟨?_,B,hB,inj⟩
    have lower := count n (C.image g)ᶜ Cᶜ B b
      (fun r _ => (L.row_injective r).injOn) inj
    rw [card_compl, card_compl, Fintype.card_fin, card_image_of_injOn hg.1, dd] at lower
    exact lower.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  obtain ⟨D,lt,g,hg,hs⟩ := augment n k d nk hd strict L F spec many hpal rect
  exact lt.not_ge (maximal D g hg hs)

end OMA.R_LatinSquare_latinSquareNearTransversal_R3_H2_R1
