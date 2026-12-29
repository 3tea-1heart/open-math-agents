import OMAReductions.R_opg_black_and_white_cycle_conjecture_R1_H2_R1

-- Step opg-black-and-white-cycle-conjecture.R1.H2.R1.H1: hypothesis H1 of reduction opg-black-and-white-cycle-conjecture.R1.H2.R1
-- Credit: @gaogentleman-beep
-- Original question by Arthur Hoffmann-Ostenhof, Open Problem Garden,
-- Black and White Cycle Conjecture. This file proves its bipartite white
-- cycle step in the cut formulation of the upstream reductions.
-- Thanks to @kkvirani for the earlier parity discussion on this step.
-- For related background on single-edge removability and two-edge cuts
-- see D. Mattiolo, On removable edge subsets in graphs with a nowhere-zero
-- 4-flow, arXiv 2511.01556, discussion preceding Corollary 1.7.
--
-- Here we work directly with cut parity. In the simple case a failure of
-- Hall after removing the two open neighbourhoods would exhibit a small
-- cut through the edge. A minimal small-cut side supplies enough safe
-- edges for a parity collision. Two parallel edges are handled separately
-- by extending each one to a perfect matching.


namespace WhiteCycle
open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private def cnt (f : E → V) (D : Finset E) (v : V) := (D.filter fun i => f i = v).card
private def hits (f : E → V) (D : Finset E) (S : Finset V) := D.filter fun i => f i ∈ S

private structure G (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] where
  l : E → V
  r : E → V
  L : Finset V
  R : Finset V
  lm : ∀ e, l e ∈ L
  rm : ∀ e, r e ∈ R
  side : ∀ v, v ∈ L ↔ v ∉ R
  cl : ∀ v ∈ L, cnt l univ v = 3
  cr : ∀ v ∈ R, cnt r univ v = 3

variable (g : G V E)

private def G.deg (D : Finset E) (v : V) := cnt g.l D v + cnt g.r D v
private def G.cut (D : Finset E) (S : Finset V) := D.filter fun i => decide (g.l i ∈ S) != decide (g.r i ∈ S)
private def G.ins (S : Finset V) := univ.filter fun i => g.l i ∈ S ∧ g.r i ∈ S
private def G.N (U : Finset V) := (hits g.l univ U).image g.r
private def G.NL (y : V) := (univ.filter fun i => g.r i = y).image g.l
private def G.NR (x : V) := (univ.filter fun i => g.l i = x).image g.r
private def G.Matches (X Y : Finset V) (M : Finset E) :=
  (∀ v, cnt g.l M v = if v ∈ X then 1 else 0) ∧
  (∀ v, cnt g.r M v = if v ∈ Y then 1 else 0)
private def G.Simple : Prop := ∀ i j, g.l i = g.l j → g.r i = g.r j → i = j
private def G.Safe (e : E) : Prop := ∀ S, e ∈ g.cut univ S → 3 ≤ (g.cut univ S).card
private def G.Cert (e : E) : Prop :=
  ∃ A ⊆ univ.erase e, (∀ v, Even (g.deg A v)) ∧
    ∀ S : Finset V, (∀ i ∈ A, g.l i ∈ S ↔ g.r i ∈ S) → Even (g.cut (univ.erase e) S).card

private lemma zeroL (A : Finset E) (v : V) (hv : v ∉ g.L) :
    cnt g.l A v = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro i _ hi
  exact hv (hi ▸ g.lm i)

private lemma zeroR (A : Finset E) (v : V) (hv : v ∉ g.R) :
    cnt g.r A v = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro i _ hi
  exact hv (hi ▸ g.rm i)

-- Count edges by their endpoint, retaining multiplicities.
private lemma hitL (A : Finset E) (S : Finset V) :
    (hits g.l A S).card = ∑ v ∈ S ∩ g.L, cnt g.l A v := by
  unfold hits cnt
  rw [sum_card_fiberwise_eq_card_filter A (S ∩ g.L) g.l]
  simp only [mem_inter, g.lm, and_true]

private lemma hitR (A : Finset E) (S : Finset V) :
    (hits g.r A S).card = ∑ v ∈ S ∩ g.R, cnt g.r A v := by
  unfold hits cnt
  rw [sum_card_fiberwise_eq_card_filter A (S ∩ g.R) g.r]
  simp only [mem_inter, g.rm, and_true]

private lemma fullL (S : Finset V) :
    (hits g.l univ S).card = 3 * (S ∩ g.L).card := by
  rw [hitL, Nat.mul_comm]
  exact sum_const_nat fun v hv => g.cl v (mem_inter.mp hv).2

private lemma fullR (S : Finset V) :
    (hits g.r univ S).card = 3 * (S ∩ g.R).card := by
  rw [hitR, Nat.mul_comm]
  exact sum_const_nat fun v hv => g.cr v (mem_inter.mp hv).2

private lemma leftCount (U : Finset V) (h : U ⊆ g.L) :
    (hits g.l univ U).card = 3 * U.card := by
  rw [fullL, inter_eq_left.mpr h]

private lemma rightCount (U : Finset V) (h : U ⊆ g.R) :
    (hits g.r univ U).card = 3 * U.card := by
  rw [fullR, inter_eq_left.mpr h]

private lemma balance : g.L.card = g.R.card := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
  rw [← leftCount g g.L (fun _ h => h), ← rightCount g g.R (fun _ h => h)]
  simp [hits, g.lm, g.rm]

private lemma totDeg (D : Finset E) : ∑ v, g.deg D v = 2 * D.card := by
  unfold G.deg cnt
  rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter D univ g.l,
    sum_card_fiberwise_eq_card_filter D univ g.r, two_mul]
  simp

-- An edge in the union contributes once to the cut or twice to the
-- endpoint count, according as one or both of its ends lie in S.
private lemma cutHits (D : Finset E) (S : Finset V) :
    (g.cut D S).card + 2 * (hits g.l D S ∩ hits g.r D S).card =
      (hits g.l D S).card + (hits g.r D S).card := by
  have he : g.cut D S =
      (hits g.l D S ∪ hits g.r D S) \ (hits g.l D S ∩ hits g.r D S) := by
    ext i
    by_cases hd : i ∈ D <;> by_cases hl : g.l i ∈ S <;> by_cases hr : g.r i ∈ S <;>
      simp [G.cut, hits, hd, hl, hr]
  have hs : hits g.l D S ∩ hits g.r D S ⊆ hits g.l D S ∪ hits g.r D S :=
    fun _ hi => mem_union.mpr (.inl (mem_inter.mp hi).1)
  rw [he, two_mul, ← Nat.add_assoc, card_sdiff_add_card_eq_card hs,
    card_union_add_card_inter]

-- Each side has a multiple of three incidences. One crossing would
-- force these two multiples to differ by exactly one.
private lemma noOne (S : Finset V) : (g.cut univ S).card ≠ 1 := by
  intro hone
  have hf := cutHits g univ S
  have hl : (hits g.l univ S ∩ hits g.r univ S).card ≤ (hits g.l univ S).card :=
    card_le_card fun _ hi => (mem_inter.mp hi).1
  have hr : (hits g.l univ S ∩ hits g.r univ S).card ≤ (hits g.r univ S).card :=
    card_le_card fun _ hi => (mem_inter.mp hi).2
  rw [fullL g S, fullR g S] at hf
  rw [fullL g S] at hl
  rw [fullR g S] at hr
  omega

private lemma cutCount (S : Finset V) :
    2 * (g.ins S).card + (g.cut univ S).card = 3 * S.card := by
  have he : g.ins S = hits g.l univ S ∩ hits g.r univ S := by
    ext i
    simp [G.ins, hits]
  have hr : S ∩ g.R = S \ g.L := by
    ext v
    simp [g.side v]
  rw [he, Nat.add_comm, cutHits g univ S, fullL g S, fullR g S, hr,
    ← Nat.mul_add, card_inter_add_card_sdiff]

private lemma memN (U : Finset V) (v : V) :
    v ∈ g.N U ↔ ∃ i, g.l i ∈ U ∧ g.r i = v := by
  simp [G.N, hits]

private lemma nrBound (x : V) : (g.NR x).card ≤ 3 := by
  apply card_image_le.trans
  change cnt g.l univ x ≤ 3
  by_cases h : x ∈ g.L
  · exact (g.cl x h).le
  · rw [zeroL g univ x h]
    decide

-- On either side, the image of the selected edges hits precisely the range
-- of the injective endpoint map, with multiplicity one there.
private lemma matchedCount {V E : Type} [DecidableEq V] [DecidableEq E]
    {I : Type} (S : Finset I) (p : I → E) (f : E → V)
    (d : I → V) (hd : Function.Injective d) (hp : ∀ i, f (p i) = d i)
    (Z : Finset V) (cover : S.image d = Z) (v : V) :
    cnt f (S.image p) v = if v ∈ Z then 1 else 0 := by
  unfold cnt
  rw [← cover]
  by_cases hv : v ∈ S.image d
  · rw [if_pos hv]
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    refine card_eq_one.mpr ⟨p i, ?_⟩
    ext e
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨he, h⟩
      obtain ⟨j, _, rfl⟩ := mem_image.mp he
      exact congrArg p (hd ((hp j).symm.trans h))
    · rintro rfl
      exact ⟨mem_image.mpr ⟨i, hi, rfl⟩, hp i⟩
  · rw [if_neg hv]
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro e he h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    exact hv (mem_image.mpr ⟨i, hi, (hp i).symm.trans h⟩)

private lemma hallMatch (X Y : Finset V) (eq : X.card = Y.card)
    (hall : ∀ U ⊆ X, U.card ≤ (g.N U ∩ Y).card) :
    ∃ M, g.Matches X Y M := by
  let t : X → Finset V := fun x => g.NR x.val ∩ Y
  have cond (S : Finset X) : S.card ≤ (S.biUnion t).card := by
    let U := S.image (fun x : X => x.val)
    have hU : U ⊆ X := by
      intro v hv
      obtain ⟨x, _, rfl⟩ := mem_image.mp hv
      exact x.property
    have hcard : U.card = S.card := card_image_of_injective S Subtype.val_injective
    rw [← hcard]
    refine (hall U hU).trans (card_le_card ?_)
    intro y hy
    obtain ⟨hn, hY⟩ := mem_inter.mp hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    obtain ⟨x, hx, hl⟩ := mem_image.mp (mem_filter.mp hi).2
    refine mem_biUnion.mpr ⟨x, hx, mem_inter.mpr ⟨?_, hY⟩⟩
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hl.symm⟩, rfl⟩
  obtain ⟨d, hd, ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp cond
  have hex (x : X) : ∃ i, g.l i = x.val ∧ g.r i = d x := by
    obtain ⟨i, hi, hr⟩ := mem_image.mp (mem_inter.mp (ht x)).1
    exact ⟨i, (mem_filter.mp hi).2, hr⟩
  let p (x : X) := Classical.choose (hex x)
  have hp (x : X) : g.l (p x) = x.val ∧ g.r (p x) = d x :=
    Classical.choose_spec (hex x)
  have leftCover : X.attach.image (fun x : X => x.val) = X := by
    ext v
    constructor
    · intro hv
      obtain ⟨x, _, rfl⟩ := mem_image.mp hv
      exact x.property
    · intro hv
      exact mem_image.mpr ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩
  have rightCover : X.attach.image d = Y := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨x, _, rfl⟩ := mem_image.mp hv
      exact (mem_inter.mp (ht x)).2
    · rw [card_image_of_injective _ hd, card_attach, eq]
  exact ⟨X.attach.image p,
    matchedCount X.attach p g.l (fun x => x.val) Subtype.val_injective
      (fun x => (hp x).1) X leftCover,
    matchedCount X.attach p g.r d hd (fun x => (hp x).2) Y rightCover⟩

private lemma memNR (x v : V) :
    v ∈ g.NR x ↔ ∃ i, g.l i = x ∧ g.r i = v := by
  simp [G.NR]

private lemma memNL (y v : V) :
    v ∈ g.NL y ↔ ∃ i, g.r i = y ∧ g.l i = v := by
  simp [G.NL]

-- Away from x exactly one incident edge is lost. A neighbour of y loses
-- its unique edge to y, and every other vertex loses its matching edge.
private lemma simpleFibre {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    (f h : E → V) (x y : V) (X N : Finset V)
    (A M : Finset E)
    (hs : ∀ i j, f i = f j → h i = h j → i = j)
    (hn : ∀ v, v ∈ N ↔ ∃ i, h i = y ∧ f i = v)
    (hm : ∀ v, cnt f M v = if v ∈ X \ N then 1 else 0)
    (hA : ∀ i, i ∈ A ↔ i ∉ M ∧ f i ≠ x ∧ h i ≠ y)
    (v : V) (hv : v ∈ X) (hc : cnt f univ v = 3) :
    cnt f A v = if v = x then 0 else 2 := by
  by_cases hx : v = x
  · rw [if_pos hx, cnt, Finset.card_eq_zero]
    exact Finset.filter_eq_empty_iff.mpr fun ⦃i⦄ hi hfi =>
      ((hA i).mp hi).2.1 (hfi.trans hx)
  rw [if_neg hx]
  have lost : ∃ j, f j = v ∧ ∀ i, f i = v → (i ∈ M ∨ h i = y ↔ i = j) := by
    by_cases hN : v ∈ N
    · obtain ⟨j, hj, hfj⟩ := (hn v).mp hN
      have hzero : (M.filter fun i => f i = v) = ∅ :=
        Finset.card_eq_zero.mp (by simpa [cnt, hN] using hm v)
      refine ⟨j, hfj, fun i hi => ⟨?_, ?_⟩⟩
      · rintro (him | hiy)
        · exact (Finset.filter_eq_empty_iff.mp hzero him hi).elim
        · exact hs i j (hi.trans hfj.symm) (hiy.trans hj.symm)
      · rintro rfl
        exact Or.inr hj
    · have hone : (M.filter fun i => f i = v).card = 1 := by
        simpa [cnt, hv, hN] using hm v
      obtain ⟨j, hj, hu⟩ := Finset.card_eq_one_iff_existsUnique.mp hone
      obtain ⟨hjm, hfj⟩ := Finset.mem_filter.mp hj
      refine ⟨j, hfj, fun i hi => ⟨?_, ?_⟩⟩
      · rintro (him | hiy)
        · exact hu i (Finset.mem_filter.mpr ⟨him, hi⟩)
        · exact (hN ((hn v).mpr ⟨i, hiy, hi⟩)).elim
      · rintro rfl
        exact Or.inl hjm
  obtain ⟨j, hj, hiff⟩ := lost
  have heq : (A.filter fun i => f i = v) =
      (univ.filter fun i => f i = v).erase j := by
    ext i
    rw [Finset.mem_filter, hA, Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨⟨him, _, hiy⟩, hi⟩
      exact ⟨fun he => ((hiff i hi).mpr he).elim him hiy, Finset.mem_univ _, hi⟩
    · rintro ⟨hne, _, hi⟩
      exact ⟨⟨fun him => hne ((hiff i hi).mp (Or.inl him)),
        fun he => hx (hi.symm.trans he), fun hiy => hne ((hiff i hi).mp (Or.inr hiy))⟩, hi⟩
  have hjmem : j ∈ univ.filter (fun i => f i = v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  unfold cnt at hc ⊢
  rw [heq, Finset.card_erase_of_mem hjmem, hc]

private lemma simpleA (e : E) (hs : g.Simple) (M : Finset E)
    (hm : g.Matches (g.L \ g.NL (g.r e)) (g.R \ g.NR (g.l e)) M) :
    ∃ A ⊆ univ.erase e,
      (∀ v ∈ g.L, cnt g.l A v = if v = g.l e then 0 else 2) ∧
      (∀ v ∈ g.R, cnt g.r A v = if v = g.r e then 0 else 2) := by
  let A : Finset E := univ.filter fun i => i ∉ M ∧ g.l i ≠ g.l e ∧ g.r i ≠ g.r e
  have ha : ∀ i, i ∈ A ↔ i ∉ M ∧ g.l i ≠ g.l e ∧ g.r i ≠ g.r e := by
    intro i
    simp [A]
  refine ⟨A, ?_, ?_, ?_⟩
  · intro i hi
    exact Finset.mem_erase.mpr ⟨fun h => ((ha i).mp hi).2.1 (congrArg g.l h),
      Finset.mem_univ _⟩
  · intro v hv
    exact simpleFibre g.l g.r (g.l e) (g.r e) g.L (g.NL (g.r e)) A M hs
      (memNL g (g.r e)) hm.1 ha v hv (g.cl v hv)
  · intro v hv
    refine simpleFibre g.r g.l (g.r e) (g.l e) g.R (g.NR (g.l e)) A M
      (fun i j hr hl => hs i j hl hr) (memNR g (g.l e)) hm.2 ?_ v hv (g.cr v hv)
    intro i
    rw [ha]
    exact and_congr_right (fun _ => and_comm)

-- After deleting both open neighborhoods, any Hall deficit would cut off
-- U, its full neighborhood and the left endpoint by at most two edges.
set_option maxHeartbeats 1000000 in
private lemma hallStar (e : E) (safe : g.Safe e) (U : Finset V)
    (hu : U ⊆ g.L \ g.NL (g.r e)) :
    U.card ≤ (g.N U ∩ (g.R \ g.NR (g.l e))).card := by
  have hUL : U ⊆ g.L := fun _ h => (mem_sdiff.mp (hu h)).1
  have hx : g.l e ∉ U := fun h =>
    (mem_sdiff.mp (hu h)).2 ((memNL g _ _).mpr ⟨e, rfl, rfl⟩)
  have hy : g.r e ∉ g.N U := by
    intro h
    obtain ⟨i,hi,hr⟩ := (memN g _ _).mp h
    exact (mem_sdiff.mp (hu hi)).2 ((memNL g _ _).mpr ⟨i, hr, rfl⟩)
  let S := insert (g.l e) (U ∪ g.N U)
  have hcut : 3 ≤ (g.cut univ S).card := by
    have h₁ : g.l e ∈ S := mem_insert_self _ _
    have h₂ : g.r e ∉ S := by
      intro h
      rcases mem_insert.mp h with he | h
      · exact ((g.side _).mp (g.lm e)) (he ▸ g.rm e)
      rcases mem_union.mp h with hu' | hn
      · exact ((g.side _).mp (hUL hu')) (g.rm e)
      · exact hy hn
    apply safe
    simp [G.cut, h₁, h₂]
  have hs : S.card ≤ U.card + (g.N U).card + 1 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (card_union_le _ _))
  let C := g.N U ∩ g.NR (g.l e)
  have hc : C.card ≤ 2 := by
    have hsub : insert (g.r e) C ⊆ g.NR (g.l e) := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv'
      · exact (memNR g _ _).mpr ⟨e, rfl, rfl⟩
      · exact (mem_inter.mp hv').2
    have hm : g.r e ∉ C := fun h => hy (mem_inter.mp h).1
    have hle := (card_le_card hsub).trans (nrBound g (g.l e))
    rw [card_insert_of_notMem hm] at hle
    omega
  have hn : (g.N U).card ≤ C.card + (g.N U ∩ (g.R \ g.NR (g.l e))).card := by
    have sub : g.N U \ g.NR (g.l e) ⊆ g.N U ∩ (g.R \ g.NR (g.l e)) := by
      intro v hv
      obtain ⟨hv',hnr⟩ := mem_sdiff.mp hv
      obtain ⟨i,_,hr⟩ := (memN g _ _).mp hv'
      exact mem_inter.mpr ⟨hv', mem_sdiff.mpr ⟨hr ▸ g.rm i, hnr⟩⟩
    exact (card_inter_add_card_sdiff (g.N U) (g.NR (g.l e))).symm.le.trans
      (Nat.add_le_add_left (card_le_card sub) _)
  -- Count all edges from U and at least one from the left endpoint
  -- to each common neighbor. Parallel edges need no special treatment.
  let F := univ.filter fun i => g.l i = g.l e ∧ g.r i ∈ g.N U
  have hcf : C.card ≤ F.card := by
    have sub : C ⊆ F.image g.r := by
      intro v hv
      obtain ⟨hn',hr⟩ := mem_inter.mp hv
      obtain ⟨i,hi,rfl⟩ := (memNR g _ _).mp hr
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,hi,hn'⟩, rfl⟩
    exact (card_le_card sub).trans card_image_le
  have hf : 3 * U.card + F.card ≤ (g.ins S).card := by
    have hd : Disjoint (hits g.l univ U) F := by
      refine disjoint_left.mpr ?_
      intro i hi hj
      have he := (mem_filter.mp hj).2.1
      exact hx (he ▸ (mem_filter.mp hi).2)
    rw [← leftCount g U hUL, ← card_union_of_disjoint hd]
    apply card_le_card
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hi with h | h
    · have hu' := (mem_filter.mp h).2
      have hn' := (memN g U (g.r i)).mpr ⟨i,hu',rfl⟩
      exact ⟨mem_insert.mpr (.inr (mem_union.mpr (.inl hu'))),
        mem_insert.mpr (.inr (mem_union.mpr (.inr hn')))⟩
    · obtain ⟨he,hn'⟩ := (mem_filter.mp h).2
      exact ⟨mem_insert.mpr (.inl he),
        mem_insert.mpr (.inr (mem_union.mpr (.inr hn')))⟩
  have htot := cutCount g S
  omega

private lemma oddCntAdd {V E : Type} [DecidableEq V] [DecidableEq E]
    (f : E → V) (A B : Finset E) (h : Disjoint A B) (v : V) :
    cnt f (A ∪ B) v = cnt f A v + cnt f B v := by
  unfold cnt
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma oddDegAdd (A B : Finset E) (h : Disjoint A B) (v : V) :
    g.deg (A ∪ B) v = g.deg A v + g.deg B v := by
  unfold G.deg
  rw [oddCntAdd g.l A B h v, oddCntAdd g.r A B h v]
  exact add_add_add_comm _ _ _ _

private lemma oddDegCancel (A B : Finset E) (v : V)
    (h : Even (g.deg A v) ↔ Even (g.deg B v)) :
    Even (g.deg ((A \ B) ∪ (B \ A)) v) := by
  have hd : Disjoint (A \ B) (B \ A) := by
    exact Finset.disjoint_left.mpr fun i ha hb =>
      (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  have hsplit (D F : Finset E) :
      g.deg D v = g.deg (D \ F) v + g.deg (D ∩ F) v := by
    rw [← oddDegAdd g _ _ (Finset.disjoint_sdiff_inter D F), Finset.sdiff_union_inter]
  rw [oddDegAdd g _ _ hd, Nat.even_add]
  rw [hsplit A B, hsplit B A, Finset.inter_comm B A, Nat.even_add, Nat.even_add] at h
  by_cases hi : Even (g.deg (A ∩ B) v)
  · simpa only [hi, iff_true] using h
  · simpa only [hi, iff_false, not_iff_not] using h

private lemma oddExterior (S : Finset V) (W : Finset E) (hW : W ⊆ g.ins S)
    (v : V) (hv : v ∉ S) : g.deg W v = 0 := by
  have l : W.filter (fun e => g.l e = v) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr ?_
    intro e he eq
    exact hv (eq ▸ (Finset.mem_filter.mp (hW he)).2.1)
  have r : W.filter (fun e => g.r e = v) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr ?_
    intro e he eq
    exact hv (eq ▸ (Finset.mem_filter.mp (hW he)).2.2)
  simp only [G.deg, cnt, l, r, Finset.card_empty, Nat.add_zero]

private lemma oddAggregate {V : Type} [DecidableEq V]
    (T : Finset V) (f : V → ℕ) :
    (∀ v ∈ T, Even (f v)) → Even (∑ v ∈ T, f v) := by
  induction T using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.sum_empty]
    exact ⟨0, rfl⟩
  | @insert a T ha ih =>
    intro h
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun v hv => h v (Finset.mem_insert_of_mem hv))

-- With one vertex omitted, there are fewer degree-parity patterns than edge subsets.
private lemma evenSet (S : Finset V) (hn : S.Nonempty) (hc : S.card ≤ (g.ins S).card) :
    ∃ W ⊆ g.ins S, W.Nonempty ∧ ∀ v, Even (g.deg W v) := by
  obtain ⟨s, hs⟩ := hn
  let mark : Finset E → Finset V :=
    fun D => (S.erase s).filter (fun v => ¬ Even (g.deg D v))
  have hcard : (S.erase s).powerset.card < (g.ins S).powerset.card := by
    rw [Finset.card_powerset, Finset.card_powerset]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2)
      (lt_of_lt_of_le (Finset.card_erase_lt_of_mem hs) hc)
  obtain ⟨A, ha, B, hb, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := mark)
      (fun D _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  let W := (A \ B) ∪ (B \ A)
  have hsub : W ⊆ g.ins S := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact (Finset.mem_powerset.mp ha) (Finset.mem_sdiff.mp he).1
    · exact (Finset.mem_powerset.mp hb) (Finset.mem_sdiff.mp he).1
  have hnon : W.Nonempty := by
    by_contra hempty
    apply hne
    ext e
    constructor
    · intro he
      by_contra hnot
      exact hempty ⟨e, Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨he, hnot⟩))⟩
    · intro he
      by_contra hnot
      exact hempty ⟨e, Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨he, hnot⟩))⟩
  have heven (v : V) (hv : v ≠ s) : Even (g.deg W v) := by
    by_cases hin : v ∈ S
    · have hv' := Finset.mem_erase.mpr ⟨hv, hin⟩
      have hh : v ∈ mark A ↔ v ∈ mark B := by rw [heq]
      apply oddDegCancel g A B v
      simpa only [mark, Finset.mem_filter, hv', true_and, not_iff_not] using hh
    · rw [oddExterior g S W hsub v hin]
      exact ⟨0, rfl⟩
  refine ⟨W, hsub, hnon, ?_⟩
  intro v
  by_cases hv : v = s
  · subst v
    have ht : Even (∑ u, g.deg W u) := by
      rw [totDeg g W, two_mul]
      exact ⟨W.card, rfl⟩
    rw [← Finset.add_sum_erase Finset.univ (g.deg W) (Finset.mem_univ s), Nat.even_add] at ht
    exact ht.mpr (oddAggregate _ _ fun u hu => heven u (Finset.mem_erase.mp hu).1)
  · exact heven v hv

-- Submodularity, counting once for crossing at least one of the cuts
-- and a second time for crossing both.
set_option maxHeartbeats 1000000 in
private lemma cutSubmod (S T : Finset V) :
    (g.cut univ (S ∩ T)).card + (g.cut univ (S ∪ T)).card ≤
    (g.cut univ S).card + (g.cut univ T).card := by
  rw [← card_union_add_card_inter, ← card_union_add_card_inter (g.cut univ S)]
  apply Nat.add_le_add
  · apply card_le_card
    intro e
    by_cases a : g.l e ∈ S <;> by_cases b : g.r e ∈ S <;>
      by_cases c : g.l e ∈ T <;> by_cases d : g.r e ∈ T <;>
      simp [G.cut, a, b, c, d]
  · apply card_le_card
    intro e
    by_cases a : g.l e ∈ S <;> by_cases b : g.r e ∈ S <;>
      by_cases c : g.l e ∈ T <;> by_cases d : g.r e ∈ T <;>
      simp [G.cut, a, b, c, d]

private lemma minSmallCut (A : Finset V) (ha : A.Nonempty)
    (hb : (g.cut univ A).card ≤ 2) :
    ∃ S : Finset V, S.Nonempty ∧ (g.cut univ S).card ≤ 2 ∧
      ∀ T : Finset V, T ⊂ S → T.Nonempty → 3 ≤ (g.cut univ T).card := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∀ T : Finset V, T ⊂ A → T.Nonempty → 3 ≤ (g.cut univ T).card
    · exact ⟨A, ha, hb, h⟩
    push Not at h
    obtain ⟨T, ht, ht', hlt⟩ := h
    exact ih T ht ht' (by omega)

set_option maxHeartbeats 1000000 in
private lemma minSide (hne : Nonempty V) :
    ∃ S : Finset V, S.Nonempty ∧ S.card ≤ (g.ins S).card ∧ ∀ e ∈ g.ins S, g.Safe e := by
  classical
  obtain ⟨v⟩ := hne
  obtain ⟨S, hS, h2, hmin⟩ := minSmallCut g univ ⟨v, mem_univ _⟩ (by simp [G.cut])
  refine ⟨S, hS, ?_, ?_⟩
  · have hc := cutCount g S
    have hpos := card_pos.mpr hS
    obtain ⟨e, he⟩ := card_pos.mp (show 0 < (g.ins S).card by omega)
    have he' := (mem_filter.mp he).2
    have hne' : ¬ S.card ≤ 1 := by
      intro h
      have heq := card_le_one.mp h _ he'.1 _ he'.2
      apply (g.side _).mp (g.lm e)
      rw [heq]
      exact g.rm e
    omega
  intro e he T ht
  by_contra! h
  have hi := (mem_filter.mp he).2
  have hcross : ∃ x ∈ S, ∃ y ∈ S, x ∈ T ∧ y ∉ T := by
    by_cases a : g.l e ∈ T <;> by_cases b : g.r e ∈ T
    · simp [G.cut, a, b] at ht
    · exact ⟨_, hi.1, _, hi.2, a, b⟩
    · exact ⟨_, hi.2, _, hi.1, b, a⟩
    · simp [G.cut, a, b] at ht
  obtain ⟨x, hx, y, hy, hxt, hyt⟩ := hcross
  let U := univ \ T
  have hxu : x ∉ U := by simp [U, hxt]
  have hyu : y ∈ U := by simp [U, hyt]
  have hc : g.cut univ U = g.cut univ T := by
    ext i
    by_cases a : g.l i ∈ T <;> by_cases b : g.r i ∈ T <;> simp [G.cut, U, a, b]
  have h1 := hmin (S ∩ T)
    ⟨inter_subset_left, fun hs => hyt (mem_inter.mp (hs hy)).2⟩ ⟨x, mem_inter.mpr ⟨hx, hxt⟩⟩
  have h3 := hmin (S ∩ U)
    ⟨inter_subset_left, fun hs => hxu (mem_inter.mp (hs hx)).2⟩ ⟨y, mem_inter.mpr ⟨hy, hyu⟩⟩
  have h4 := cutSubmod g S T
  have h5 := cutSubmod g S U
  rw [hc] at h5
  have h6 := noOne g (S ∪ T)
  have h7 := noOne g (S ∪ U)
  have h8 := cutSubmod g (S ∪ T) (S ∪ U)
  have heq : (S ∪ T) ∩ (S ∪ U) = S := by
    ext i
    by_cases a : i ∈ T <;> simp [U, a]
  rw [heq] at h8
  omega

-- Restoring e gives a perfect matching. Removing it leaves two edges
-- at every vertex, including the other edge d parallel to e.
private lemma parA (e d : E) (hd : d ≠ e) (hl : g.l d = g.l e) (_hr : g.r d = g.r e)
    (M : Finset E) (hm : g.Matches (g.L.erase (g.l e)) (g.R.erase (g.r e)) M) :
    ∃ A ⊆ univ.erase e, d ∈ A ∧ (∀ v ∈ g.L, cnt g.l A v = 2) ∧
      (∀ v ∈ g.R, cnt g.r A v = 2) := by
  have avoid : ∀ i ∈ M, g.l i ≠ g.l e ∧ g.r i ≠ g.r e := by
    intro i hi
    constructor
    · intro h
      have hp : 0 < cnt g.l M (g.l e) := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, h⟩⟩
      rw [hm.1, if_neg (notMem_erase _ _)] at hp
      exact Nat.lt_irrefl 0 hp
    · intro h
      have hp : 0 < cnt g.r M (g.r e) := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, h⟩⟩
      rw [hm.2, if_neg (notMem_erase _ _)] at hp
      exact Nat.lt_irrefl 0 hp
  have he : e ∉ M := fun h => (avoid e h).1 rfl
  have hn : d ∉ M := fun h => (avoid d h).1 hl
  have sideCount (f : E → V) (X : Finset V)
      (full : ∀ v ∈ X, cnt f univ v = 3)
      (matched : ∀ v, cnt f M v = if v ∈ X.erase (f e) then 1 else 0) :
      ∀ v ∈ X, cnt f (univ \ insert e M) v = 2 := by
    intro v hv
    have one : cnt f (insert e M) v = 1 := by
      have h := matched v
      unfold cnt at h ⊢
      rw [filter_insert]
      by_cases hv' : f e = v
      · subst v
        rw [if_neg (notMem_erase _ _)] at h
        have hn' : e ∉ M.filter (fun i => f i = f e) :=
          fun hi => he (mem_filter.mp hi).1
        rw [if_pos rfl, card_insert_of_notMem hn', h]
      · rw [if_neg hv']
        exact h.trans (if_pos (mem_erase.mpr ⟨Ne.symm hv', hv⟩))
    have eq : (univ \ insert e M).filter (fun i => f i = v) =
        (univ.filter fun i => f i = v) \ ((insert e M).filter fun i => f i = v) := by
      ext i
      by_cases h : f i = v <;> simp [h]
    have sub : ((insert e M).filter fun i => f i = v) ⊆
        univ.filter (fun i => f i = v) := fun i hi =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
    have three := full v hv
    unfold cnt at three one ⊢
    rw [eq, card_sdiff_of_subset sub, three, one]
  refine ⟨univ \ insert e M, ?_, ?_, sideCount g.l g.L g.cl hm.1,
    sideCount g.r g.R g.cr hm.2⟩
  · intro i hi
    exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hi).2 (mem_insert.mpr (Or.inl h)),
      mem_univ _⟩
  · exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_insert.mp h).elim hd hn⟩

-- Count e in addition to the three edges per vertex of U. Reinstating
-- its right endpoint increases the right-hand capacity by exactly three.
private lemma hallErase (e : E) (U : Finset V) (hu : U ⊆ g.L.erase (g.l e)) :
    U.card ≤ (g.N U ∩ g.R.erase (g.r e)).card := by
  let Y := g.N U ∩ g.R.erase (g.r e)
  have hUL : U ⊆ g.L := fun _ h => (mem_erase.mp (hu h)).2
  have he : e ∉ hits g.l univ U := by
    intro h
    exact (mem_erase.mp (hu (mem_filter.mp h).2)).1 rfl
  have hy : g.r e ∉ Y := by
    intro h
    exact (mem_erase.mp (mem_inter.mp h).2).1 rfl
  have hYR : insert (g.r e) Y ⊆ g.R := by
    intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact g.rm e
    · exact (mem_erase.mp (mem_inter.mp h).2).2
  have sub : insert e (hits g.l univ U) ⊆ hits g.r univ (insert (g.r e) Y) := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp hi with rfl | h
    · exact mem_insert_self _ _
    · by_cases hr : g.r i = g.r e
      · exact mem_insert.mpr (Or.inl hr)
      · exact mem_insert.mpr (Or.inr (mem_inter.mpr
          ⟨mem_image.mpr ⟨i, h, rfl⟩, mem_erase.mpr ⟨hr, g.rm i⟩⟩))
  have hc := card_le_card sub
  rw [card_insert_of_notMem he, leftCount g U hUL,
    rightCount g _ hYR, card_insert_of_notMem hy] at hc
  change U.card ≤ Y.card
  omega

private lemma erasedHits {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    (f : E → V) (e : E) (S : Finset V) :
    (hits f (univ.erase e) S).card + (if f e ∈ S then 1 else 0) =
      (hits f univ S).card := by
  have he : hits f (univ.erase e) S = (hits f univ S).erase e := by
    ext i
    simp [hits]
  rw [he]
  by_cases h : f e ∈ S
  · rw [if_pos h]
    exact card_erase_add_one (by simp [hits, h])
  · rw [if_neg h, erase_eq_of_notMem (by simp [hits, h]), Nat.add_zero]

-- All vertices have degree two in the chosen edge set except possibly
-- the endpoint x. Record its contribution separately if it lies in S.
private lemma endpointSum {V : Type} [DecidableEq V]
    (T S : Finset V) (x : V) (hx : x ∈ T)
    (f : V → ℕ) (b : ℕ) (hf : ∀ v ∈ T, f v = if v = x then b else 2) :
    (∑ v ∈ S ∩ T, f v) + (if x ∈ S then 2 else 0) =
      2 * (S ∩ T).card + (if x ∈ S then b else 0) := by
  by_cases h : x ∈ S
  · have hm := mem_inter.mpr ⟨h, hx⟩
    have ht : ∑ v ∈ (S ∩ T).erase x, f v = ((S ∩ T).erase x).card * 2 := by
      apply sum_const_nat
      intro v hv
      obtain ⟨hne, hst⟩ := mem_erase.mp hv
      rw [hf v (mem_inter.mp hst).2, if_neg hne]
    rw [if_pos h, if_pos h, ← sum_erase_add _ f hm, ht, hf x hx, if_pos rfl]
    have := card_erase_add_one hm
    omega
  · have ht : ∑ v ∈ S ∩ T, f v = (S ∩ T).card * 2 := by
      apply sum_const_nat
      intro v hv
      obtain ⟨hs, ht⟩ := mem_inter.mp hv
      rw [hf v ht, if_neg (show v ≠ x from fun he => h (he ▸ hs))]
    rw [if_neg h, if_neg h, ht, Nat.mul_comm]

set_option maxHeartbeats 800000 in
private lemma certFrom (e : E) (A : Finset E) (ha : A ⊆ univ.erase e) (b : ℕ)
    (hb : b = 0 ∨ b = 2)
    (hl : ∀ v ∈ g.L, cnt g.l A v = if v = g.l e then b else 2)
    (hr : ∀ v ∈ g.R, cnt g.r A v = if v = g.r e then b else 2)
    (link : b = 2 → ∀ S : Finset V, (∀ i ∈ A, g.l i ∈ S ↔ g.r i ∈ S) →
      (g.l e ∈ S ↔ g.r e ∈ S)) : g.Cert e := by
  refine ⟨A, ha, ?_, ?_⟩
  · intro v
    rw [G.deg, Nat.even_iff]
    by_cases hv : v ∈ g.L
    · rw [hl v hv, zeroR g A v ((g.side v).mp hv)]
      split <;> omega
    · have hvr : v ∈ g.R := by
        by_contra hn
        exact hv ((g.side v).mpr hn)
      rw [hr v hvr, zeroL g A v hv]
      split <;> omega
  · intro S hS
    have he : hits g.l A S = hits g.r A S := by
      ext i
      simp only [hits, mem_filter]
      exact and_congr_right (fun hi => hS i hi)
    have hL := endpointSum g.L S (g.l e) (g.lm e) (cnt g.l A) b hl
    have hR := endpointSum g.R S (g.r e) (g.rm e) (cnt g.r A) b hr
    rw [← hitL g A S, he] at hL
    rw [← hitR g A S] at hR
    have dL := erasedHits g.l e S
    have dR := erasedHits g.r e S
    rw [fullL] at dL
    rw [fullR] at dR
    have hc := cutHits g (univ.erase e) S
    have hlink : b = 2 → (g.l e ∈ S ↔ g.r e ∈ S) := fun h => link h S hS
    rw [Nat.even_iff]
    by_cases hx : g.l e ∈ S <;> by_cases hy : g.r e ∈ S <;>
      simp [hx, hy] at hL hR dL dR hlink <;> omega

-- A neighbourhood in the simple case has the full size of its fibre.
private lemma simpleCert (hs : g.Simple) (e : E) (he : g.Safe e) : g.Cert e := by
  have hx : g.NL (g.r e) ⊆ g.L := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := (memNL g _ _).mp hv
    exact g.lm i
  have hy : g.NR (g.l e) ⊆ g.R := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := (memNR g _ _).mp hv
    exact g.rm i
  have hxl : (g.NL (g.r e)).card = 3 := by
    unfold G.NL
    rw [card_image_of_injOn]
    · exact g.cr _ (g.rm e)
    · intro i hi j hj hl
      exact hs i j hl ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have hyr : (g.NR (g.l e)).card = 3 := by
    unfold G.NR
    rw [card_image_of_injOn]
    · exact g.cl _ (g.lm e)
    · intro i hi j hj hr
      exact hs i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) hr
  have eq : (g.L \ g.NL (g.r e)).card = (g.R \ g.NR (g.l e)).card := by
    rw [card_sdiff_of_subset hx, card_sdiff_of_subset hy, hxl, hyr, balance g]
  obtain ⟨M, hm⟩ := hallMatch g _ _ eq (hallStar g e he)
  obtain ⟨A, ha, hl, hr⟩ := simpleA g e hs M hm
  exact certFrom g e A ha 0 (.inl rfl) hl hr (by intro h; contradiction)

private lemma parallelCert (e d : E) (hd : d ≠ e) (hl : g.l d = g.l e)
    (hr : g.r d = g.r e) : g.Cert e := by
  have eq : (g.L.erase (g.l e)).card = (g.R.erase (g.r e)).card := by
    rw [card_erase_of_mem (g.lm e), card_erase_of_mem (g.rm e), balance g]
  obtain ⟨M, hm⟩ := hallMatch g _ _ eq (hallErase g e)
  obtain ⟨A, ha, hdA, hL, hR⟩ := parA g e d hd hl hr M hm
  refine certFrom g e A ha 2 (.inr rfl) ?_ ?_ ?_
  · simpa using hL
  · simpa using hR
  · intro _ S hS
    simpa only [hl, hr] using hS d hdA

private lemma findWhite (hne : Nonempty V) :
    ∃ W : Finset E, W.Nonempty ∧ (∀ v, Even (g.deg W v)) ∧ ∀ e ∈ W, g.Cert e := by
  by_cases hs : g.Simple
  · obtain ⟨S, hn, hc, hi⟩ := minSide g hne
    obtain ⟨W, hw, hnw, he⟩ := evenSet g S hn hc
    exact ⟨W, hnw, he, fun e h => simpleCert g hs e (hi e (hw h))⟩
  unfold G.Simple at hs
  push Not at hs
  obtain ⟨e, d, hl, hr, hd⟩ := hs
  refine ⟨{e,d}, ⟨e, by simp⟩, ?_, ?_⟩
  · intro v
    by_cases a : g.l d = v <;> by_cases b : g.r d = v <;>
      simp [G.deg, cnt, filter_insert, filter_singleton, hl, hr, a, b, hd, Nat.even_iff]
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact parallelCert g _ _ hd.symm hl.symm hr.symm
    · exact parallelCert g _ _ hd hl hr

open OMA.S_opg_black_and_white_cycle_conjecture

-- Changing the order of the ends of individual edges preserves degrees.
private lemma orientDeg {V E : Type} [DecidableEq V] [DecidableEq E]
    (src tgt l r : E → V)
    (order : ∀ i, (l i = src i ∧ r i = tgt i) ∨ (l i = tgt i ∧ r i = src i))
    (D : Finset E) (v : V) : degIn src tgt D v = cnt l D v + cnt r D v := by
  simp only [degIn, cnt, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases order i with h | h
  · rw [h.1, h.2]
  · rw [h.1, h.2, Nat.add_comm]

end WhiteCycle

open WhiteCycle Finset OMA.S_opg_black_and_white_cycle_conjecture

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.H1 := by
  intro V E _ _ _ _ src tgt hne cubic _ bip P spec _
  obtain ⟨χ, hχ⟩ := bip
  let L := univ.filter fun v => χ v = false
  let R := univ.filter fun v => χ v = true
  let l := fun e => if χ (src e) = false then src e else tgt e
  let r := fun e => if χ (src e) = false then tgt e else src e
  have part : ∀ v, v ∈ L ↔ v ∉ R := by
    intro v
    simp [L, R]
  have ends : ∀ e, l e ∈ L ∧ r e ∈ R := by
    intro e
    have h := hχ e
    cases a : χ (src e) <;> cases b : χ (tgt e) <;>
      simp [L, R, l, r, a, b] at h ⊢
  have ord : ∀ i, (l i = src i ∧ r i = tgt i) ∨ (l i = tgt i ∧ r i = src i) := by
    intro i
    by_cases hi : χ (src i) = false <;> simp [l, r, hi]
  have hd := orientDeg src tgt l r ord
  have cl : ∀ v ∈ L, cnt l univ v = 3 := by
    intro v hv
    have z : cnt r univ v = 0 := by
      apply card_eq_zero.mpr
      exact filter_eq_empty_iff.mpr fun i _ hi => (part v).mp hv (hi ▸ (ends i).2)
    simpa only [hd, z, Nat.add_zero] using cubic v
  have cr : ∀ v ∈ R, cnt r univ v = 3 := by
    intro v hv
    have z : cnt l univ v = 0 := by
      apply card_eq_zero.mpr
      exact filter_eq_empty_iff.mpr fun i _ hi => (part v).mp (hi ▸ (ends i).1) hv
    simpa only [hd, z, Nat.zero_add] using cubic v
  let g : G V E := ⟨l, r, L, R, fun i => (ends i).1, fun i => (ends i).2, part, cl, cr⟩
  obtain ⟨W, hw, he, white⟩ := findWhite g hne
  refine ⟨W, hw, fun v => ?_, fun e h => (spec _).mpr ?_⟩
  · rw [hd]
    exact he v
  obtain ⟨A, ha, hev, hc⟩ := white e h
  refine ⟨A, ha, fun v => ?_, fun S hs => ?_⟩
  · rw [hd]
    exact hev v
  have comp : ∀ i ∈ A, g.l i ∈ S ↔ g.r i ∈ S := by
    intro i hi
    change l i ∈ S ↔ r i ∈ S
    rcases ord i with a | a
    · rw [a.1, a.2]
      exact hs i hi
    · rw [a.1, a.2]
      exact (hs i hi).symm
  have cutEq : ((univ.erase e).filter fun i => decide (src i ∈ S) != decide (tgt i ∈ S)) =
      g.cut (univ.erase e) S := by
    ext i
    by_cases z : χ (src i) = false <;> by_cases x : src i ∈ S <;>
      by_cases y : tgt i ∈ S <;> simp [G.cut, g, l, r, z, x, y]
  rw [cutEq]
  exact hc S comp
