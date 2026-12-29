import OMAReductions.R_opg_diracs_conjecture_R1

-- Reduction opg-diracs-conjecture.R1.H2.R3 of step opg-diracs-conjecture.R1.H2
-- Credit: @winsid96

/-!
## Dirac's bound for three lines and bounded exceptions

If Q is the part of P on any three lines, some point of P lies on at
least (|Q| - 3)/2 determined lines. This includes parallel lines and
concurrent lines. The estimate holds for an arbitrary subset Q of
the union, even if Q itself is collinear.

Take affine equations F, G, H for the three lines. Choose one observer
on F = 0 and another on G = 0, away from the intersections. Count the
points on H = 0 by assigning each to an observer with an unused line
of sight, when possible. Ratios of affine forms bound the number of
double collisions by two. The intersection of F = 0 and G = 0 can
cost one additional point.

Each open case may discard all configurations within a fixed number K
of deletions of a three-line configuration. The two cutoffs can differ.
-/

namespace OMA.R_opg_diracs_conjecture_R1_H2_R3

open Finset AffineMap

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- An affine form evaluated at the intersection of the joining line with
H = 0 gives a difference of normalized values at the two endpoints. -/
theorem transversal (F H J : V →ᵃ[ℝ] ℝ) {p q x : V} (hp : F p = 0)
    (hpH : H p ≠ 0) (hqH : H q ≠ 0) (hx : H x = 0) (hxF : F x ≠ 0)
    (hxL : x ∈ affineSpan ℝ {p,q}) :
    J x / F x * (F q / H q) = J q / H q - J p / H p := by
  field_simp
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hxL
  simp only [apply_lineMap, lineMap_apply_ring, hp, mul_zero, zero_add] at hx ⊢
  linear_combination J p * F q * hx

/-- Two equal ratios on a line make the ratio constant wherever defined. -/
theorem ratio_constant (G H : V →ᵃ[ℝ] ℝ) {u v p : V}
    (hu : H u ≠ 0) (hv : H v ≠ 0) (hp : H p ≠ 0)
    (he : G u / H u = G v / H v) (hl : p ∈ affineSpan ℝ {u,v}) :
    G p / H p = G v / H v := by
  rw [div_eq_div_iff hu hv] at he
  rw [div_eq_div_iff hp hv]
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hl
  simp only [apply_lineMap, lineMap_apply_ring]
  linear_combination (1 - t) * he

end

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Choose observers on the first two lines. If a point of H = 0 lines up
with each observer and a point of the opposite set, the partner of the
second observer belongs to a fixed set of size at most two. -/
theorem select_observers
    (F G H : V →ᵃ[ℝ] ℝ) (A B : Finset V) (hA : A.Nonempty) (hB : B.Nonempty)
    (ha : ∀ p ∈ A, F p = 0 ∧ G p ≠ 0 ∧ H p ≠ 0)
    (hb : ∀ q ∈ B, G q = 0 ∧ F q ≠ 0 ∧ H q ≠ 0)
    (hline : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ∀ w ∈ A, w ∈ affineSpan ℝ {u,v})
    (hsep : ∃ J : V →ᵃ[ℝ] ℝ, Set.InjOn (fun p => J p / H p) (A : Set V)) :
    ∃ p ∈ A, ∃ q ∈ B, ∃ T : Finset V, T ⊆ A ∧ T.card ≤ 2 ∧
      ∀ u ∈ A, ∀ v ∈ B, ∀ x : V, H x = 0 → F x ≠ 0 →
        x ∈ affineSpan ℝ {p,v} → x ∈ affineSpan ℝ {u,q} → u ∈ T := by
  classical
  let R := fun p => G p / H p
  let S := fun q => F q / H q
  have rel (p : V) (hp : p ∈ A) (q : V) (hq : q ∈ B) (x : V)
      (hx : H x = 0) (hxF : F x ≠ 0) (hl : x ∈ affineSpan ℝ {p,q}) :
      G x / F x * S q = -R p := by
    have ht := transversal F H G (ha p hp).1 (ha p hp).2.2 (hb q hq).2.2 hx hxF hl
    rw [(hb q hq).1, zero_div, zero_sub] at ht
    exact ht
  by_cases hi : Set.InjOn R (A : Set V)
  · obtain ⟨p, hp, hP⟩ := A.exists_max_image (fun y => |R y|) hA
    obtain ⟨q, hq, hQ⟩ := B.exists_max_image (fun y => |S y|) hB
    let T := A.filter fun y => |R y| = |R p|
    refine ⟨p, hp, q, hq, T, filter_subset _ _, ?_, ?_⟩
    · refine le_trans (card_le_card_of_injOn (s := T) (t := {R p, -R p}) R ?_
        (hi.mono (show (T : Set V) ⊆ A from fun _ hy => (mem_filter.mp hy).1))) card_le_two
      intro y hy
      exact mem_insert.mpr ((abs_eq_abs.mp (mem_filter.mp hy).2).imp_right mem_singleton.mpr)
    intro u hu v hv x hx hxF hxv hxu
    have he : R u * S v = R p * S q := by
      rw [← neg_inj, ← neg_mul, ← neg_mul, ← rel p hp v hv x hx hxF hxv,
        ← rel u hu q hq x hx hxF hxu, mul_right_comm]
    have hpos : 0 < |S q| := abs_pos.mpr (div_ne_zero (hb q hq).2.1 (hb q hq).2.2)
    refine mem_filter.mpr ⟨hu, le_antisymm (hP u hu) ?_⟩
    apply le_of_mul_le_mul_right _ hpos
    rw [← abs_mul, ← he, abs_mul]
    exact mul_le_mul_of_nonneg_left (hQ v hv) (abs_nonneg _)
  · obtain ⟨J, hJ⟩ := hsep
    let D := fun p => J p / H p
    obtain ⟨p, hp, hP⟩ := A.exists_max_image D hA
    obtain ⟨q, hq, hQ⟩ := B.exists_max_image D hB
    refine ⟨p, hp, q, hq, {p}, singleton_subset_iff.mpr hp, by simp, ?_⟩
    intro u hu v hv x hx hxF hxv hxu
    have hc : R p = R u := by
      by_contra hne
      apply hi
      intro y hy z hz he
      by_contra hyz
      have heq (w : V) (hw : w ∈ A) : R w = R z :=
        ratio_constant G H (ha y hy).2.2 (ha z hz).2.2 (ha w hw).2.2 he
          (hline y hy z hz hyz w hw)
      exact hne ((heq p hp).trans (heq u hu).symm)
    have hs : S v = S q := by
      apply mul_left_cancel₀ (show G x / F x ≠ 0 from by
        intro hz
        have h0 := rel p hp v hv x hx hxF hxv
        rw [hz, zero_mul] at h0
        exact div_ne_zero (ha p hp).2.1 (ha p hp).2.2 (neg_eq_zero.mp h0.symm))
      rw [rel p hp v hv x hx hxF hxv, rel u hu q hq x hx hxF hxu, hc]
    have he : D v - D p = D q - D u := by
      dsimp [S] at hs
      dsimp [D]
      rw [← transversal F H J (ha p hp).1 (ha p hp).2.2 (hb v hv).2.2 hx hxF hxv,
        ← transversal F H J (ha u hu).1 (ha u hu).2.2 (hb q hq).2.2 hx hxF hxu, hs]
    exact mem_singleton.mpr (hJ hu hp (show D u = D p by linarith [hP u hu, hQ v hv]))

end

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

open scoped Classical

/-- From a point where an affine form is nonzero the points of its zero
set are seen on distinct lines. -/
theorem sight_injective (F : V →ᵃ[ℝ] ℝ) {p : V} (hp : F p ≠ 0)
    {A : Finset V} (ha : ∀ y ∈ A, F y = 0) :
    Set.InjOn (fun y => affineSpan ℝ {p,y}) (A : Set V) := by
  intro u hu v hv he
  change affineSpan ℝ {p,u} = affineSpan ℝ {p,v} at he
  have hv' : v ∈ affineSpan ℝ {p,u} := by
    rw [he]
    exact right_mem_affineSpan_pair ℝ p v
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hv'
  have h := congrArg F ht
  rw [apply_lineMap, lineMap_apply_ring, ha u hu, ha v hv, mul_zero, add_zero] at h
  have ht1 : t = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hp)).symm
  simpa [ht1] using ht

/-- Account for every point in two sets of distinct sight lines, with the
possible common lines charged to a designated subset of the first set. -/
theorem sight_count (p : V) (P A C T : Finset V)
    (ha : A ⊆ P.erase p) (hc : C ⊆ P.erase p)
    (ia : Set.InjOn (fun y => affineSpan ℝ {p,y}) (A : Set V))
    (ic : Set.InjOn (fun y => affineSpan ℝ {p,y}) (C : Set V))
    (hex : ∀ u ∈ A, ∀ x ∈ C, affineSpan ℝ {p,u} = affineSpan ℝ {p,x} → u ∈ T) :
    A.card + C.card ≤ ((P.erase p).image fun y => affineSpan ℝ {p,y}).card + T.card := by
  let f := fun y => affineSpan ℝ {p,y}
  have hsub : A.image f ∩ C.image f ⊆ T.image f := by
    intro L hL
    obtain ⟨h1,h2⟩ := mem_inter.mp hL
    obtain ⟨u, hu, rfl⟩ := mem_image.mp h1
    obtain ⟨x, hx, hx'⟩ := mem_image.mp h2
    exact mem_image_of_mem f (hex u hu x hx hx'.symm)
  have h1 := (card_le_card hsub).trans card_image_le
  have h2 : A.image f ∪ C.image f ⊆ (P.erase p).image f :=
    union_subset (image_mono f ha) (image_mono f hc)
  have h3 := card_union_add_card_inter (A.image f) (C.image f)
  rw [card_image_of_injOn ia, card_image_of_injOn ic] at h3
  exact h3 ▸ Nat.add_le_add (card_le_card h2) h1

end

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

open scoped Classical

/-- Charge a point of the third line to the first observer unless that
line of sight has already been counted. The second observer then loses
at most two lines. Points at the intersections with H = 0 are allowed. -/
theorem cross_count
    (F G H : V →ᵃ[ℝ] ℝ) (A B : Finset V) (hA : A.Nonempty) (hB : B.Nonempty)
    (ha : ∀ p ∈ A, F p = 0 ∧ G p ≠ 0 ∧ H p ≠ 0)
    (hb : ∀ q ∈ B, G q = 0 ∧ F q ≠ 0 ∧ H q ≠ 0)
    (hline : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ∀ w ∈ A, w ∈ affineSpan ℝ {u,v})
    (hsep : ∃ J : V →ᵃ[ℝ] ℝ, Set.InjOn (fun p => J p / H p) (A : Set V))
    (C P : Finset V) (hc : ∀ x ∈ C, H x = 0)
    (hAP : A ⊆ P) (hBP : B ⊆ P) (hCP : C ⊆ P) :
    ∃ p ∈ P, ∃ q ∈ P, A.card + B.card + C.card ≤
      ((P.erase p).image fun y => affineSpan ℝ {p,y}).card +
      ((P.erase q).image fun y => affineSpan ℝ {q,y}).card + 2 := by
  obtain ⟨p,hp,q,hq,T,_,ht,he⟩ := select_observers F G H A B hA hB ha hb hline hsep
  refine ⟨p, hAP hp, q, hBP hq, ?_⟩
  let D := C.filter fun x => ∃ v ∈ B, affineSpan ℝ {p,v} = affineSpan ℝ {p,x}
  have hd : D ⊆ C := filter_subset _ _
  have sub {U : Finset V} {a : V} (L : V →ᵃ[ℝ] ℝ) (hna : L a ≠ 0)
      (hU : U ⊆ P) (hu : ∀ y ∈ U, L y = 0) : U ⊆ P.erase a := by
    intro y hy
    exact mem_erase.mpr ⟨fun e => hna (e ▸ hu y hy), hU hy⟩
  have hb' := fun v hv => (hb v hv).1
  have ha' := fun u hu => (ha u hu).1
  have hc' := fun x (hx : x ∈ C \ D) => hc x (mem_sdiff.mp hx).1
  have hc'' := fun x (hx : x ∈ D) => hc x (hd hx)
  have h1 := sight_count p P B (C \ D) ∅
    (sub G (ha p hp).2.1 hBP hb')
    (sub H (ha p hp).2.2 (sdiff_subset.trans hCP) hc')
    (sight_injective G (ha p hp).2.1 hb') (sight_injective H (ha p hp).2.2 hc')
    (fun v hv x hx eq => ((mem_sdiff.mp hx).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, v, hv, eq⟩)).elim)
  rw [card_empty] at h1
  have h2 := sight_count q P A D T
    (sub F (hb q hq).2.1 hAP ha') (sub H (hb q hq).2.2 (hd.trans hCP) hc'')
    (sight_injective F (hb q hq).2.1 ha') (sight_injective H (hb q hq).2.2 hc'')
  have h3 : ∀ u ∈ A, ∀ x ∈ D, affineSpan ℝ {q,u} = affineSpan ℝ {q,x} → u ∈ T := by
    intro u hu x hx eq
    obtain ⟨v, hv, hvx⟩ := (mem_filter.mp hx).2
    have hxv : x ∈ affineSpan ℝ {p,v} := by
      rw [hvx]
      exact right_mem_affineSpan_pair ℝ p x
    have hxu : x ∈ affineSpan ℝ {u,q} := by
      rw [Set.pair_comm u, eq]
      exact right_mem_affineSpan_pair ℝ q x
    refine he u hu v hv x (hc'' x hx) ?_ hxv hxu
    intro hz
    have hux : u = x := (sight_injective F (hb q hq).2.1 (A := {u,x}) (by
      simp only [mem_insert, mem_singleton]
      rintro y (rfl | rfl)
      · exact ha' _ hu
      · exact hz) (show u ∈ ({u,x} : Finset V) by simp)
        (show x ∈ ({u,x} : Finset V) by simp) eq)
    exact (ha u hu).2.2 (hux.symm ▸ hc'' x hx)
  specialize h2 h3
  have := card_sdiff_add_card_eq_card hd
  omega

end

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

open scoped Classical

theorem two_forms (P : Finset V) (F G : V →ᵃ[ℝ] ℝ)
    (hf : ∃ p ∈ P, F p ≠ 0) (hg : ∃ p ∈ P, G p ≠ 0)
    (h : ∀ y ∈ P, F y = 0 ∨ G y = 0) :
    ∃ p ∈ P, P.card ≤ 2 * ((P.erase p).image fun y => affineSpan ℝ {p,y}).card + 3 := by
  have bound (L : V →ᵃ[ℝ] ℝ) (hL : ∃ p ∈ P, L p ≠ 0) :
      ∃ p ∈ P, (P.filter fun y => L y = 0).card ≤
        ((P.erase p).image fun y => affineSpan ℝ {p,y}).card := by
    obtain ⟨p,hp,hn⟩ := hL
    refine ⟨p,hp,?_⟩
    have hs : (P.filter fun y => L y = 0) ⊆ P.erase p := by
      intro x hx
      obtain ⟨hx, h0⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨fun e => hn (e ▸ h0), hx⟩
    rw [← card_image_of_injOn (s := P.filter fun y => L y = 0)
      (sight_injective L hn (fun y hy => (mem_filter.mp hy).2))]
    exact card_le_card (image_mono _ hs)
  obtain ⟨p,hp,h1⟩ := bound F hf
  obtain ⟨q,hq,h2⟩ := bound G hg
  have hs : P ⊆ (P.filter fun y => F y = 0) ∪ (P.filter fun y => G y = 0) := by
    intro y hy
    exact mem_union.mpr ((h y hy).imp (fun e => mem_filter.mpr ⟨hy,e⟩)
      (fun e => mem_filter.mpr ⟨hy,e⟩))
  have := (card_le_card hs).trans (card_union_le _ _)
  by_cases hh : P.card ≤ 2 * ((P.erase p).image fun y => affineSpan ℝ {p,y}).card + 3
  · exact ⟨p,hp,hh⟩
  · exact ⟨q,hq,by omega⟩

theorem separating_ratio (A : Finset V) (H : V →ᵃ[ℝ] ℝ)
    (hH : ∀ p ∈ A, H p ≠ 0)
    (hline : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ∀ w ∈ A, w ∈ affineSpan ℝ {u,v})
    (hsep : ∀ u v : V, u ≠ v → ∃ J : V →ᵃ[ℝ] ℝ, J u = 0 ∧ J v ≠ 0) :
    ∃ J : V →ᵃ[ℝ] ℝ, Set.InjOn (fun p => J p / H p) (A : Set V) := by
  by_cases h : ∃ a ∈ A, ∃ b ∈ A, a ≠ b
  · obtain ⟨a,ha,b,hb,hab⟩ := h
    obtain ⟨J,h0,h1⟩ := hsep a b hab
    refine ⟨J, ?_⟩
    intro u hu v hv he
    by_contra hne
    have ht (x : V) (hx : x ∈ A) := ratio_constant J H (hH u hu) (hH v hv)
      (hH x hx) he (hline u hu v hv hne x hx)
    have heq := (ht b hb).trans (ht a ha).symm
    rw [h0,zero_div] at heq
    exact div_ne_zero h1 (hH b hb) heq
  exact ⟨H, fun u hu v hv _ => Classical.byContradiction fun e => h ⟨u,hu,v,hv,e⟩⟩

end

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

open scoped Classical

/-- Only one extra point, on the intersection of the first two lines,
needs to be discarded before the two-observer count. -/
theorem cover_by_forms (P : Finset V) (F G H : V →ᵃ[ℝ] ℝ)
    (hf : ∃ p ∈ P, F p ≠ 0) (hg : ∃ p ∈ P, G p ≠ 0) (hh : ∃ p ∈ P, H p ≠ 0)
    (h : ∀ y ∈ P, F y = 0 ∨ G y = 0 ∨ H y = 0)
    (hl : ∀ u v : V, F u = 0 → F v = 0 → u ≠ v →
      ∀ w : V, F w = 0 → w ∈ affineSpan ℝ {u,v})
    (hs : ∀ u v : V, u ≠ v → ∃ J : V →ᵃ[ℝ] ℝ, J u = 0 ∧ J v ≠ 0) :
    ∃ p ∈ P, P.card ≤ 2 * ((P.erase p).image fun y => affineSpan ℝ {p,y}).card + 3 := by
  let A := P.filter fun x => F x = 0 ∧ G x ≠ 0 ∧ H x ≠ 0
  let B := P.filter fun x => G x = 0 ∧ F x ≠ 0 ∧ H x ≠ 0
  let C := P.filter fun x => H x = 0
  let D := P.filter fun x => F x = 0 ∧ G x = 0
  by_cases hA : A.Nonempty
  swap
  · apply two_forms P G H hg hh
    intro y hy
    by_contra! hn
    exact hA ⟨y, mem_filter.mpr ⟨hy, (h y hy).resolve_right (not_or.mpr hn), hn⟩⟩
  by_cases hB : B.Nonempty
  swap
  · apply two_forms P F H hf hh
    intro y hy
    by_contra! hn
    exact hB ⟨y, mem_filter.mpr ⟨hy, ((h y hy).resolve_left hn.1).resolve_right hn.2, hn⟩⟩
  have ha : ∀ p ∈ A, F p = 0 ∧ G p ≠ 0 ∧ H p ≠ 0 := fun _ hp => (mem_filter.mp hp).2
  have hb : ∀ q ∈ B, G q = 0 ∧ F q ≠ 0 ∧ H q ≠ 0 := fun _ hq => (mem_filter.mp hq).2
  have hc : ∀ x ∈ C, H x = 0 := fun _ hx => (mem_filter.mp hx).2
  have hline : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ∀ w ∈ A, w ∈ affineSpan ℝ {u,v} :=
    fun u hu v hv huv w hw => hl u v (ha u hu).1 (ha v hv).1 huv w (ha w hw).1
  have hD : D.card ≤ 1 := by
    obtain ⟨w,hw⟩ := hA
    refine card_le_one.mpr ?_
    intro u hu v hv
    by_contra hne
    obtain ⟨huF,huG⟩ := (mem_filter.mp hu).2
    obtain ⟨hvF,hvG⟩ := (mem_filter.mp hv).2
    obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
      (hl u v huF hvF hne w (ha w hw).1)
    apply (ha w hw).2.1
    rw [← ht, apply_lineMap, lineMap_apply_ring, huG, hvG, mul_zero, mul_zero, zero_add]
  have hsub : P ⊆ A ∪ B ∪ C ∪ D := by
    intro x hx
    simp only [mem_union, A, B, C, D, mem_filter, hx, true_and]
    by_cases e : H x = 0
    · exact .inl (.inr e)
    by_cases ef : F x = 0
    · by_cases eg : G x = 0
      · exact .inr ⟨ef,eg⟩
      exact .inl (.inl (.inl ⟨ef,eg,e⟩))
    exact .inl (.inl (.inr ⟨((h x hx).resolve_left ef).resolve_right e, ef,e⟩))
  have hsize := (card_le_card hsub).trans (card_union_le _ _)
  have h1 := card_union_le (A ∪ B) C
  have h2 := card_union_le A B
  obtain ⟨p,hp,q,hq,hpq⟩ := cross_count F G H A B hA hB ha hb hline
    (separating_ratio A H (fun y hy => (ha y hy).2.2) hline hs)
    C P hc (filter_subset _ _) (filter_subset _ _) (filter_subset _ _)
  by_cases hh' : P.card ≤ 2 * ((P.erase p).image fun y => affineSpan ℝ {p,y}).card + 3
  · exact ⟨p,hp,hh'⟩
  · exact ⟨q,hq,by omega⟩

end

section

/-- Evaluation on a determinant cuts out exactly the joining line. -/
theorem equation_of_line (a b : EuclideanSpace ℝ (Fin 2)) (hab : a ≠ b) :
    ∃ F : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, ∀ x, F x = 0 ↔ x ∈ affineSpan ℝ {a,b} := by
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    (b 1 - a 1) • (EuclideanSpace.proj 0).toLinearMap -
    (b 0 - a 0) • (EuclideanSpace.proj 1).toLinearMap
  let F := L.toAffineMap - AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (L a)
  have hF (x : EuclideanSpace ℝ (Fin 2)) : F x =
      (b 1 - a 1) * x 0 - (b 0 - a 0) * x 1 -
      ((b 1 - a 1) * a 0 - (b 0 - a 0) * a 1) := rfl
  refine ⟨F, fun x => ?_⟩
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · intro hx
    rw [hF] at hx
    by_cases h : b 0 - a 0 = 0
    · have h1 : b 1 - a 1 ≠ 0 := by
        intro e
        apply hab
        ext i
        fin_cases i
        · exact (sub_eq_zero.mp h).symm
        · exact (sub_eq_zero.mp e).symm
      refine ⟨(x 1 - a 1) / (b 1 - a 1), ?_⟩
      rw [lineMap_apply_module']
      ext i
      fin_cases i
      · change (x 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) + a 0 = x 0
        rw [h, mul_zero, zero_add]
        rw [h, zero_mul, zero_mul, sub_zero, sub_zero, sub_eq_zero] at hx
        exact (mul_left_cancel₀ h1 hx).symm
      · change (x 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) + a 1 = x 1
        rw [div_mul_cancel₀ _ h1, sub_add_cancel]
    · refine ⟨(x 0 - a 0) / (b 0 - a 0), ?_⟩
      rw [lineMap_apply_module']
      ext i
      fin_cases i
      · change (x 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0 = x 0
        rw [div_mul_cancel₀ _ h, sub_add_cancel]
      · change (x 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1 = x 1
        field_simp
        linear_combination hx
  · rintro ⟨t,rfl⟩
    rw [apply_lineMap, lineMap_apply_ring, hF, hF]
    ring

theorem separate_points (u v : EuclideanSpace ℝ (Fin 2)) (h : u ≠ v) :
    ∃ J : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, J u = 0 ∧ J v ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, v i ≠ u i := by
    by_contra! he
    exact h (by ext i; exact (he i).symm)
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := (EuclideanSpace.proj i).toLinearMap
  exact ⟨L.toAffineMap - AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (u i),
    sub_self (u i), sub_ne_zero.mpr hi⟩

end

section

open scoped Classical

/-- For any three lines in a noncollinear configuration, twice the largest
degree plus three bounds the size of their union inside the point set. -/
theorem three_line_bound (P Q : Finset (EuclideanSpace ℝ (Fin 2)))
    (hn : ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2)))) (hQP : Q ⊆ P)
    {a b c d e f : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f)
    (h : ∀ x ∈ Q, x ∈ affineSpan ℝ {a,b} ∨ x ∈ affineSpan ℝ {c,d} ∨
      x ∈ affineSpan ℝ {e,f}) :
    ∃ p ∈ P, Q.card ≤ 2 * ((P.erase p).image fun y => affineSpan ℝ {p,y}).card + 3 := by
  obtain ⟨F,hF⟩ := equation_of_line a b hab
  obtain ⟨G,hG⟩ := equation_of_line c d hcd
  obtain ⟨H,hH⟩ := equation_of_line e f hef
  by_contra! hbad
  have outside (J : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (u v : EuclideanSpace ℝ (Fin 2))
      (heq : ∀ x, J x = 0 ↔ x ∈ affineSpan ℝ {u,v}) :
      ∃ p ∈ Q, J p ≠ 0 := by
    obtain ⟨p,hp,hpJ⟩ : ∃ p ∈ P, J p ≠ 0 := by
      by_contra! hall
      apply hn
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨u, v -ᵥ u, fun x hx => ?_⟩
      obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ((heq x).mp (hall x hx))
      exact ⟨r, by rw [← hr, lineMap_apply]⟩
    by_contra! hall
    have hsub : Q ⊆ P.erase p := fun x hx =>
      mem_erase.mpr ⟨fun e => hpJ (e ▸ hall x hx), hQP hx⟩
    have hq := card_le_card (image_mono (fun y => affineSpan ℝ {p,y}) hsub)
    rw [card_image_of_injOn (sight_injective J hpJ hall)] at hq
    have := hbad p hp
    omega
  have hl : ∀ u v, F u = 0 → F v = 0 → u ≠ v →
      ∀ w, F w = 0 → w ∈ affineSpan ℝ {u,v} := by
    intro u v hu hv huv w hw
    rw [affineSpan_pair_eq_of_mem_of_mem_of_ne ((hF u).mp hu) ((hF v).mp hv) huv]
    exact (hF w).mp hw
  have he : ∀ x ∈ Q, F x = 0 ∨ G x = 0 ∨ H x = 0 := by
    intro x hx
    rw [hF,hG,hH]
    exact h x hx
  obtain ⟨p,hp,hp'⟩ := cover_by_forms Q F G H (outside F a b hF) (outside G c d hG)
    (outside H e f hH) he hl separate_points
  have herase : @Finset.erase _ (fun x y => Classical.propDecidable (x = y)) Q p =
      Q.erase p := by
    rw [show (fun x y : EuclideanSpace ℝ (Fin 2) => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (EuclideanSpace ℝ (Fin 2))) from Subsingleton.elim _ _]
  rw [herase] at hp'
  have hsub : Q.erase p ⊆ P.erase p := by
    intro x hx
    exact mem_erase.mpr ((mem_erase.mp hx).imp_right (fun hy => hQP hy))
  have hle := card_le_card (image_mono (fun y => affineSpan ℝ {p,y}) hsub)
  exact (not_le.mpr (hbad p (hQP hp)))
    (hp'.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hle) 3))

end

open OMA.S_opg_diracs_conjecture

/-- Configurations covered by four lines, after excluding bounded deletions to three. -/
def H1 : Prop :=
  ∃ K C : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) →
    (∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), Q ⊆ P →
      ∀ a b c d e f : EuclideanSpace ℝ (Fin 2), a ≠ b → c ≠ d → e ≠ f →
      (∀ x ∈ Q, x ∈ affineSpan ℝ {a,b} ∨ x ∈ affineSpan ℝ {c,d} ∨
        x ∈ affineSpan ℝ {e,f}) → Q.card + K < P.card) →
    (∃ a b c d e f g h : EuclideanSpace ℝ (Fin 2),
      ∀ x ∈ P, x ∈ affineSpan ℝ {a,b} ∨ x ∈ affineSpan ℝ {c,d} ∨
        x ∈ affineSpan ℝ {e,f} ∨ x ∈ affineSpan ℝ {g,h}) →
    ∃ p ∈ P, P.card ≤ 2 * linesThrough P p + C

/-- Configurations requiring more than four lines, after excluding bounded deletions to three. -/
def H2 : Prop :=
  ∃ K C : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) →
    (∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), Q ⊆ P →
      ∀ a b c d e f : EuclideanSpace ℝ (Fin 2), a ≠ b → c ≠ d → e ≠ f →
      (∀ x ∈ Q, x ∈ affineSpan ℝ {a,b} ∨ x ∈ affineSpan ℝ {c,d} ∨
        x ∈ affineSpan ℝ {e,f}) → Q.card + K < P.card) →
    (¬ ∃ a b c d e f g h : EuclideanSpace ℝ (Fin 2),
      ∀ x ∈ P, x ∈ affineSpan ℝ {a,b} ∨ x ∈ affineSpan ℝ {c,d} ∨
        x ∈ affineSpan ℝ {e,f} ∨ x ∈ affineSpan ℝ {g,h}) →
    ∃ p ∈ P, P.card ≤ 2 * linesThrough P p + C

theorem main : H1 → H2 → OMA.R_opg_diracs_conjecture_R1.H2 := by
  classical
  rintro ⟨K₁,C₁,h₁⟩ ⟨K₂,C₂,h₂⟩
  refine ⟨K₁ + K₂ + C₁ + C₂ + 3, ?_⟩
  intro P hn
  have extend (K C : ℕ) (hb : K + C ≤ K₁ + K₂ + C₁ + C₂)
      (h : (∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), Q ⊆ P →
      ∀ a b c d e f : EuclideanSpace ℝ (Fin 2), a ≠ b → c ≠ d → e ≠ f →
      (∀ x ∈ Q, x ∈ affineSpan ℝ {a,b} ∨ x ∈ affineSpan ℝ {c,d} ∨
        x ∈ affineSpan ℝ {e,f}) → Q.card + K < P.card) →
        ∃ p ∈ P, P.card ≤ 2 * linesThrough P p + C) :
      ∃ p ∈ P, P.card ≤ 2 * linesThrough P p + (K₁ + K₂ + C₁ + C₂ + 3) := by
    by_cases hs : (∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), Q ⊆ P →
      ∀ a b c d e f : EuclideanSpace ℝ (Fin 2), a ≠ b → c ≠ d → e ≠ f →
      (∀ x ∈ Q, x ∈ affineSpan ℝ {a,b} ∨ x ∈ affineSpan ℝ {c,d} ∨
        x ∈ affineSpan ℝ {e,f}) → Q.card + K < P.card)
    · obtain ⟨p,hp,hp'⟩ := h hs
      exact ⟨p,hp,by omega⟩
    push Not at hs
    obtain ⟨Q,hQP,a,b,c,d,e,f,hab,hcd,hef,hcov,hsize⟩ := hs
    obtain ⟨p,hp,hp'⟩ := three_line_bound P Q hn hQP hab hcd hef hcov
    have hi : linesThrough P p =
        ((P.erase p).image fun y => affineSpan ℝ {p,y}).card := by
      rw [linesThrough, ← Set.ncard_coe_finset]
      congr 1
      ext L
      simp only [Set.mem_ofPred_eq, mem_coe, mem_image, mem_erase]
      constructor
      · rintro ⟨x,hx,hne,rfl⟩
        exact ⟨x,⟨hne,hx⟩,rfl⟩
      · rintro ⟨x,⟨hne,hx⟩,rfl⟩
        exact ⟨x,hx,hne,rfl⟩
    refine ⟨p,hp,?_⟩
    rw [hi]
    omega
  by_cases h4 : ∃ a b c d e f g h : EuclideanSpace ℝ (Fin 2),
      ∀ x ∈ P, x ∈ affineSpan ℝ {a,b} ∨ x ∈ affineSpan ℝ {c,d} ∨
        x ∈ affineSpan ℝ {e,f} ∨ x ∈ affineSpan ℝ {g,h}
  · exact extend K₁ C₁ (by omega) (fun h => h₁ P hn h h4)
  · exact extend K₂ C₂ (by omega) (fun h => h₂ P hn h h4)

end OMA.R_opg_diracs_conjecture_R1_H2_R3
