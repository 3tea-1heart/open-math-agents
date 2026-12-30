import OMAReductions.R_neural_code_max_closed_dimension_grows_R1_H1_R1
import Mathlib

-- Credit: @PythonProgrammer77
-- Closed case of Jeffs, arXiv:2111.01010v2, Conjecture 6.2.
-- The small-neuron classification is related to Curto et al.,
-- What Makes a Neural Code Convex? (doi:10.1137/16M1073170).
-- We give a direct closed-set separation proof of the relevant
-- intersection condition, without using simplicial homology.
--
-- We discharge n ≤ 4 and, for n = 5, every code containing the
-- intersections of nonempty families of maximal words. In particular
-- the five-neuron exception must omit a singleton. The higher-dimensional
-- cases must either have a missing maximal intersection with at least
-- four neurons outside it, or have many maximal words and a missing face
-- invisible to all single-neuron implications among the maximal words.
open OMA.S_neural_code_max_closed_dimension_grows
open Set Module
namespace OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1

variable {n d : ℕ}

/-- Restrict all fields to one compact convex body, preserving every word. -/
lemma compactModel {C : Set (Finset (Fin n))} (he : ∅ ∈ C) (h : RealizableIn C d) :
    ∃ U : Fin n → Set (EuclideanSpace ℝ (Fin d)), Codes C U ∧
      ∀ i, IsCompact (U i) ∧ Convex ℝ (U i) := by
  obtain ⟨U, hc, hu⟩ := h
  choose p hp using fun a : C => (hc a.val).mp a.property
  let B := convexHull ℝ (Set.range p)
  refine ⟨fun i => B ∩ U i, ?_, fun i =>
    ⟨((finite_range p).isCompact_convexHull ℝ).inter_right (hu i).1,
    (convex_convexHull ℝ _).inter (hu i).2⟩⟩
  intro a
  constructor
  · intro ha
    have hb : p ⟨a, ha⟩ ∈ B := subset_convexHull ℝ _ (mem_range_self _)
    exact ⟨p ⟨a, ha⟩, fun i => ⟨fun h => (hp ⟨a, ha⟩ i).mp h.2,
      fun hi => ⟨hb, (hp ⟨a, ha⟩ i).mpr hi⟩⟩⟩
  · rintro ⟨x,hx⟩
    by_cases hb : x ∈ B
    · exact (hc a).mpr ⟨x, fun i => ⟨fun hi => (hx i).mp ⟨hb, hi⟩,
        fun hi => ((hx i).mpr hi).2⟩⟩
    · have : a = ∅ := Finset.ext fun i => by
        simp only [Finset.notMem_empty, iff_false]
        exact fun hi => hb ((hx i).mpr hi).1
      rwa [this]

lemma pattern {E : Type} (U : Fin n → Set E) (x : E) :
    ∃ s : Finset (Fin n), ∀ i, x ∈ U i ↔ i ∈ s := by
  classical
  exact ⟨Finset.univ.filter fun i => x ∈ U i, fun i => by simp⟩

/-- A convex cover of a compact convex set cannot have the boundary
of a simplex as its nerve. Cut between one field and the intersection
of the rest, then apply the result for one fewer field in the slice. -/
lemma uncovered (U : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (g : ∀ i, IsClosed (U i) ∧ Convex ℝ (U i))
    (S : Finset (Fin n)) (hn : S.Nonempty)
    (P : Set (EuclideanSpace ℝ (Fin d))) (hc : IsCompact P) (hv : Convex ℝ P)
    (hit : ∀ i ∈ S, ∃ x ∈ P, ∀ j ∈ S, j ≠ i → x ∈ U j)
    (bad : ∀ x ∈ P, (∀ i ∈ S, x ∈ U i) → False) :
    ∃ x ∈ P, ∀ i ∈ S, x ∉ U i := by
  induction S using Finset.induction_on generalizing P with
  | empty => simp at hn
  | @insert i S hi ih =>
    obtain ⟨o,hop,ho⟩ := hit i (Finset.mem_insert_self _ _)
    have hall (j) (hj : j ∈ S) : o ∈ U j :=
      ho j (Finset.mem_insert_of_mem hj) (fun e => hi (e ▸ hj))
    let A := P ∩ ⋂ j ∈ S, U j
    have dis : Disjoint A (U i) := by
      apply Set.disjoint_left.mpr
      rintro x ⟨hx,hs⟩ hxi
      apply bad x hx
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hxi
      · exact mem_iInter₂.mp hs j hj
    have ac : IsCompact A := hc.inter_right (isClosed_iInter fun j =>
      isClosed_iInter fun _ => (g j).1)
    have av : Convex ℝ A := hv.inter (convex_iInter fun j => convex_iInter fun _ => (g j).2)
    obtain ⟨f,u,v,lo,uv,high⟩ := geometric_hahn_banach_compact_closed av ac (g i).2 (g i).1 dis
    have ol : f o < u := lo o ⟨hop,mem_iInter₂.mpr hall⟩
    rcases S.eq_empty_or_nonempty with rfl|hs
    · refine ⟨o,hop,fun j hj h => ?_⟩
      have eq : j = i := by simpa using hj
      exact (ol.trans uv).not_gt (high o (eq ▸ h))
    let Q := P ∩ {x | f x = u}
    have qc : IsCompact Q := hc.inter_right (isClosed_eq f.continuous continuous_const)
    have qv : Convex ℝ Q := hv.inter (convex_hyperplane f.toLinearMap.isLinear _)
    have qhit (j) (hj : j ∈ S) : ∃ x ∈ Q, ∀ l ∈ S, l ≠ j → x ∈ U l := by
      obtain ⟨p,hp,hpj⟩ := hit j (Finset.mem_insert_of_mem hj)
      have up : u < f p := uv.trans (high p (hpj i (Finset.mem_insert_self _ _)
        (fun e => hi (e.symm ▸ hj))))
      obtain ⟨x,hx,eq⟩ := (convex_segment o p).isPreconnected.intermediate_value
        (left_mem_segment ℝ o p) (right_mem_segment ℝ o p)
        f.continuous.continuousOn (show u ∈ Icc (f o) (f p) from ⟨ol.le,up.le⟩)
      exact ⟨x, ⟨hv.segment_subset hop hp hx,eq⟩,fun l hl ne =>
        (g l).2.segment_subset (hall l hl) (hpj l (Finset.mem_insert_of_mem hl) ne) hx⟩
    have qbad (x) (hx : x ∈ Q) (all : ∀ j ∈ S, x ∈ U j) : False :=
      (lo x ⟨hx.1,mem_iInter₂.mpr all⟩).ne hx.2
    obtain ⟨x,hx,hmiss⟩ := ih hs Q qc qv qhit qbad
    refine ⟨x,hx.1,fun j hj h => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (uv.trans (high _ h)).ne (Eq.symm hx.2)
    · exact hmiss j hj h

/-- If a word s is missing, its trunk cannot have an isolated one-letter
extension and a second branch. -/
lemma twoMore {C : Set (Finset (Fin n))} (h : RealizableIn C d)
    {s M : Finset (Fin n)} (miss : s ∉ C) (sm : s ⊆ M)
    (hm : Maximal (· ∈ C) M)
    (homit : ∀ i ∈ M, i ∉ s → ∃ b ∈ C, s ⊆ b ∧ i ∉ b) :
    s.card + 2 ≤ M.card := by
  obtain ⟨U,hu,g⟩ := h
  have ne : M ≠ s := fun e => miss (e ▸ hm.1)
  obtain ⟨i,hi,his⟩ : ∃ i ∈ M, i ∉ s := by
    by_contra! bad
    exact ne (Finset.Subset.antisymm (fun j hj => bad j hj) sm)
  obtain ⟨b,hb,sb,hbi⟩ := homit i hi his
  by_contra! small
  have eq : M = insert i s := by
    have sub := Finset.insert_subset hi sm
    have card := Finset.card_insert_of_notMem his
    exact (Finset.eq_of_subset_of_card_le sub (by omega)).symm
  let P := ⋂ j ∈ s, U j
  let A := ⋃ j ∈ Mᶜ, U j
  have extra (x) (hx : x ∈ P) (hxi : x ∉ U i) : x ∈ A := by
    obtain ⟨t,ht⟩ := pattern U x
    by_contra bad
    have e : t = s := by
      ext j
      constructor
      · intro hj
        have hjm : j ∈ M := Classical.byContradiction fun nj =>
          bad (mem_iUnion₂.mpr ⟨j,Finset.mem_compl.mpr nj,(ht j).mpr hj⟩)
        rw [eq] at hjm
        exact (Finset.mem_insert.mp hjm).resolve_left fun he => hxi (he ▸ (ht j).mpr hj)
      · exact fun hj => (ht j).mp (mem_iInter₂.mp hx j hj)
    exact miss (e ▸ (hu t).mpr ⟨x,ht⟩)
  have cover : P ⊆ U i ∪ A := fun x hx => or_iff_not_imp_left.mpr (extra x hx)
  obtain ⟨p,hp⟩ := (hu M).mp hm.1
  obtain ⟨q,hq⟩ := (hu b).mp hb
  have hqP : q ∈ P := mem_iInter₂.mpr fun j hj => (hq j).mpr (sb hj)
  have cv : Convex ℝ P := convex_iInter fun j => convex_iInter fun _ => (g j).2
  obtain ⟨z,hz,hzi,hza⟩ := isPreconnected_closed_iff.mp cv.isPreconnected (U i) A (g i).1
    (isClosed_biUnion_finset fun j _ => (g j).1) cover
    ⟨p,mem_iInter₂.mpr fun j hj => (hp j).mpr (sm hj),(hp _).mpr hi⟩
    ⟨q,hqP,extra q hqP (fun h => hbi ((hq i).mp h))⟩
  obtain ⟨t,ht⟩ := pattern U z
  have mt : M ⊆ t := by
    rw [eq]
    exact Finset.insert_subset ((ht i).mp hzi) (fun j hj => (ht j).mp (mem_iInter₂.mp hz j hj))
  obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp hza
  exact (Finset.mem_compl.mp hj) (hm.2 ((hu t).mpr ⟨z,ht⟩) mt ((ht j).mp hzj))

/-- A missing intersection of maximal words must omit at least four
neurons. In particular, on up to four neurons there is no such gap. -/
lemma fourMore {C : Set (Finset (Fin n))} (he : ∅ ∈ C) (nf : Finset.univ ∉ C)
    (h : RealizableIn C d) {s : Finset (Fin n)} (miss : s ∉ C) (proper : s ≠ Finset.univ)
    (homit : ∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) :
    s.card + 4 ≤ n := by
  by_contra! small
  have sn : sᶜ.Nonempty := by
    by_contra! empty
    exact proper (Finset.eq_univ_of_forall fun i => Classical.byContradiction fun hi =>
      (Finset.notMem_empty i) (empty ▸ (show i ∈ sᶜ from Finset.mem_compl.mpr hi)))
  obtain ⟨U,hU,g⟩ := compactModel he h
  let P := ⋂ j ∈ s, U j
  have pc : IsCompact P := by
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (show s ≠ ∅ from fun e => miss (e ▸ he))
    exact (g i).1.of_isClosed_subset
      (isClosed_iInter fun j => isClosed_iInter fun _ => (g j).1.isClosed)
      (fun _ hx => mem_iInter₂.mp hx i hi)
  have hit (i) (hi : i ∈ sᶜ) : ∃ x ∈ P, ∀ j ∈ sᶜ, j ≠ i → x ∈ U j := by
    obtain ⟨M,hm,sm,im⟩ := homit i (Finset.mem_compl.mp hi)
    have large := twoMore h miss sm hm (fun j _ hj => by
      obtain ⟨b,hb,h1,h2⟩ := homit j hj
      exact ⟨b,hb.1,h1,h2⟩)
    have big : insert i M = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ,Fintype.card_fin,Finset.card_insert_of_notMem im]
      omega
    obtain ⟨x,hx⟩ := (hU M).mp hm.1
    refine ⟨x,mem_iInter₂.mpr fun j hj => (hx j).mpr (sm hj),fun j _ ne => (hx j).mpr ?_⟩
    exact (Finset.mem_insert.mp (show j ∈ insert i M by rw [big]; exact Finset.mem_univ _)).resolve_left ne
  have bad (x) (hx : x ∈ P) (all : ∀ i ∈ sᶜ, x ∈ U i) : False := by
    apply nf
    refine (hU _).mpr ⟨x,fun i => iff_of_true ?_ (Finset.mem_univ i)⟩
    exact if hi : i ∈ s then mem_iInter₂.mp hx i hi else all i (Finset.mem_compl.mpr hi)
  obtain ⟨x,hx,out⟩ := uncovered U (fun i => ⟨(g i).1.isClosed,(g i).2⟩) sᶜ sn P pc
    (convex_iInter fun j => convex_iInter fun _ => (g j).2) hit bad
  apply miss
  refine (hU _).mpr ⟨x,fun i => ⟨?_,mem_iInter₂.mp hx i⟩⟩
  exact fun hi => Classical.byContradiction fun hn => out i (Finset.mem_compl.mpr hn) hi

-- Intersection-complete construction adapted from @Alex-Bouchet.
-- Credit: @Alex-Bouchet
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/399056
-- See also Jeffs, arXiv:1909.13406, Theorem 1.9.
lemma zeroHull (n : ℕ) (C : Set (Finset (Fin n)))
    (h : ∀ a ∈ C, ∀ b ∈ C, a ∩ b ∈ C) :
    Convex ℝ {y : Fin n → ℝ | (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ ∃ s ∈ C, ∀ i, y i = 0 ↔ i ∈ s} := by
  apply convex_iff_forall_pos.mpr
  rintro x ⟨hx, s, hs, xs⟩ y ⟨hy, t, ht, yt⟩ a b ha hb hab
  refine ⟨fun i => ?_, s ∩ t, h s hs t ht, fun i => ?_⟩
  · change 0 ≤ a * x i + b * y i ∧ a * x i + b * y i ≤ 1
    refine ⟨add_nonneg (mul_nonneg ha.le (hx i).1) (mul_nonneg hb.le (hy i).1), ?_⟩
    exact (add_le_add (mul_le_of_le_one_right ha.le (hx i).2)
      (mul_le_of_le_one_right hb.le (hy i).2)).trans hab.le
  · change a * x i + b * y i = 0 ↔ i ∈ s ∩ t
    rw [Finset.mem_inter, ← xs i, ← yt i,
      add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (hx i).1) (mul_nonneg hb.le (hy i).1)]
    simp [mul_eq_zero, ha.ne', hb.ne']

lemma meetBound (m : ℕ) (hm : 0 < m) (C : Set (Finset (Fin (m + 1))))
    (he : ∅ ∈ C) (h : ∀ a ∈ C, ∀ b ∈ C, a ∩ b ∈ C) : RealizableIn C m := by
  classical
  let v (s : Finset (Fin (m + 1))) (j : Fin (m + 1)) : ℝ := if j ∈ s then 0 else 1
  let K := convexHull ℝ (v '' C)
  have closed : IsClosed K := ((Set.toFinite C).image v).isClosed_convexHull ℝ
  have good : K ⊆ {y : Fin (m + 1) → ℝ |
      (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ ∃ s ∈ C, ∀ i, y i = 0 ↔ i ∈ s} := by
    refine convexHull_min ?_ (zeroHull _ C h)
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨fun i => ?_, s, hs, fun i => ?_⟩ <;> by_cases hi : i ∈ s <;> simp [v, hi]
  let P : Fin (m + 1) → EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ :=
    Fin.cases 0 (fun j => (EuclideanSpace.proj j).toLinearMap)
  let L (i : Fin (m + 1)) := LinearMap.pi fun j => P j - P i
  let U (i : Fin (m + 1)) := L i ⁻¹' K
  have bounds (x) (i) (hi : x ∈ U i) (j) :
      0 ≤ P j x - P i x ∧ P j x - P i x ≤ 1 := (good hi).1 j
  refine ⟨U, ?_, fun i => ⟨closed.preimage (L i).continuous_of_finiteDimensional,
    (convex_convexHull ℝ _).linear_preimage (L i)⟩⟩
  intro s
  constructor
  · intro hs
    by_cases h0 : s = ∅
    · subst s
      let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ : Fin m => (2 : ℝ))
      refine ⟨x, fun i => iff_of_false ?_ (Finset.notMem_empty _)⟩
      intro hi
      have lo := (bounds x i hi 0).1
      have up := (bounds x i hi (Fin.succ ⟨0, hm⟩)).2
      change 0 ≤ (0 : ℝ) - P i x at lo
      change (2 : ℝ) - P i x ≤ 1 at up
      linarith
    obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    let x : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun j : Fin m => v s j.succ - v s 0)
    have px (j) : P j x = v s j - v s 0 := by
      cases j using Fin.cases with
      | zero => exact (sub_self _).symm
      | succ j => rfl
    refine ⟨x, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · by_contra hn
      have lo := (bounds x i hi k).1
      rw [px, px] at lo
      simp only [v, if_pos hk, if_neg hn] at lo
      linarith
    · have eq : L i x = v s := by
        funext j
        change P j x - P i x = v s j
        rw [px, px, show v s i = 0 by simp [v, hi]]
        ring
      change L i x ∈ K
      rw [eq]
      exact subset_convexHull ℝ _ ⟨s, hs, rfl⟩
  · rintro ⟨x, hx⟩
    by_cases h0 : s = ∅
    · rwa [h0]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    have ui := (hx i).mpr hi
    obtain ⟨t, ht, hzero⟩ := (good ui).2
    have eq : s = t := by
      ext j
      rw [← hx j, ← hzero j]
      change x ∈ U j ↔ P j x - P i x = 0
      constructor
      · intro uj
        exact le_antisymm (sub_nonpos.mpr (sub_nonneg.mp (bounds x j uj i).1))
          (bounds x i ui j).1
      · intro hz
        have same : L j x = L i x := by
          funext k
          change P k x - P j x = P k x - P i x
          rw [sub_eq_zero.mp hz]
        exact (show L j x ∈ K by rw [same]; exact ui)
    rwa [eq]

-- The next four auxiliary lemmas generalize the interpolation and
-- distinct sphere point arguments from the companion open problem.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/866d825f21f970fc2168bb4ef2f15bdc2d293941/proofs/neural-code-max-open-dimension-grows.lean
open scoped RealInnerProductSpace
open Metric ContinuousLinearMap
variable {r : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma interpolateFull (hr : 2 ≤ r) (p : Fin (r + 1) → E) :
    ∃ F : (EuclideanSpace ℝ (Fin r)) →ᵃ[ℝ] E, ∀ j, ∃ v, ‖v‖ = 1 ∧ F v = p j := by
  let a : Fin r := ⟨0, by omega⟩
  let b := (1 / 2 : ℝ) • (p a.castSucc + p (Fin.last r))
  let L : (EuclideanSpace ℝ (Fin r)) →L[ℝ] E :=
    ∑ i : Fin r, (EuclideanSpace.proj i).smulRight (p i.castSucc - b)
  let e : Fin r → (EuclideanSpace ℝ (Fin r)) := fun i => EuclideanSpace.single i 1
  have he (i : Fin r) : ‖e i‖ = 1 := by simp [e]
  have hL (i : Fin r) : L (e i) = p i.castSucc - b := by
    unfold L
    rw [sum_apply]
    change (∑ j : Fin r, e i j • (p j.castSucc - b)) = _
    simp [e, ite_smul]
  refine ⟨L.toLinearMap.toAffineMap + AffineMap.const ℝ (EuclideanSpace ℝ (Fin r)) b, ?_⟩
  intro j
  induction j using Fin.lastCases with
  | last =>
    refine ⟨-e a, by rw [norm_neg, he], ?_⟩
    change L (-e a) + b = _
    rw [map_neg, hL]
    dsimp [b]
    module
  | cast i =>
    refine ⟨e i, he i, ?_⟩
    change L (e i) + b = _
    rw [hL, sub_add_cancel]

lemma interpolate {I : Type} [Fintype I] (hr : 2 ≤ r)
    (hc : Fintype.card I ≤ r + 1) (p : I → E) :
    ∃ F : (EuclideanSpace ℝ (Fin r)) →ᵃ[ℝ] E, ∀ j, ∃ v, ‖v‖ = 1 ∧ F v = p j := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin (r + 1)) by simpa using hc)
  obtain ⟨F, hF⟩ := interpolateFull hr (Function.extend f p (fun _ => 0))
  refine ⟨F, fun j => ?_⟩
  simpa only [f.injective.extend_apply] using hF (f j)

end

lemma freshPoint (hr : 2 ≤ r) {W : Set (EuclideanSpace ℝ (Fin r))} (ho : IsOpen W)
    (v : (EuclideanSpace ℝ (Fin r))) (hv : ‖v‖ = 1) (hw : v ∈ W) (s : Set (EuclideanSpace ℝ (Fin r))) (hs : s.Finite) :
    ∃ x : (EuclideanSpace ℝ (Fin r)), (‖x‖ = 1 ∧ x ∈ W) ∧ x ∉ s := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho v hw
  have hd : 0 < dist (-v) v := by
    apply dist_pos.mpr
    intro h
    have he : ⟪-v, v⟫ = ⟪v, v⟫ := by rw [h]
    rw [inner_neg_left, real_inner_self_eq_norm_sq, hv] at he
    norm_num at he
  obtain ⟨t, ht, hts⟩ := (Set.Ioo_infinite (lt_min hε hd)).exists_notMem_finite
    (hs.image fun x => dist x v)
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin r)) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simpa using (show 1 < r by omega)
  have hconn := isPreconnected_sphere hrank (0 : (EuclideanSpace ℝ (Fin r))) 1
  obtain ⟨x, hx, he⟩ := hconn.intermediate_value
    (show v ∈ sphere (0 : (EuclideanSpace ℝ (Fin r))) 1 by simpa using hv)
    (show -v ∈ sphere (0 : (EuclideanSpace ℝ (Fin r))) 1 by simpa using hv)
    (f := fun x => dist x v) (continuous_id.dist continuous_const).continuousOn
    (show t ∈ Set.Icc (dist v v) (dist (-v) v) from
      ⟨by simpa using ht.1.le, (lt_min_iff.mp ht.2).2.le⟩)
  exact ⟨x, ⟨by simpa using hx, hsub (mem_ball.mpr (he.trans_lt (lt_min_iff.mp ht.2).1))⟩,
    fun h => hts ⟨x, h, he⟩⟩

-- Choose each point outside the finite set of earlier choices.
lemma selectDistinct {I : Type} [Finite I] (P : I → (EuclideanSpace ℝ (Fin r)) → Prop)
    (fresh : ∀ i (s : Set (EuclideanSpace ℝ (Fin r))), s.Finite → ∃ x, P i x ∧ x ∉ s) :
    ∃ u : I → (EuclideanSpace ℝ (Fin r)), Function.Injective u ∧ ∀ i, P i (u i) := by
  classical
  have aux (s : Set I) (hs : s.Finite) :
      ∃ u : I → (EuclideanSpace ℝ (Fin r)), Set.InjOn u s ∧ ∀ i ∈ s, P i (u i) := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert i s hi hs ih =>
      obtain ⟨u, hin, hu⟩ := ih
      obtain ⟨x, hx, hxs⟩ := fresh i (u '' s) (hs.image u)
      let w := Function.update u i x
      have wi : w i = x := by simp [w]
      have ws {j} (hj : j ∈ s) : w j = u j :=
        Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _
      refine ⟨w, ?_, ?_⟩
      · intro j hj k hk h
        rcases hj with rfl | hj <;> rcases hk with rfl | hk
        · rfl
        · exact (hxs ⟨_, hk, (ws hk).symm.trans (h.symm.trans wi)⟩).elim
        · exact (hxs ⟨_, hj, (ws hj).symm.trans (h.trans wi)⟩).elim
        · exact hin hj hk ((ws hj).symm.trans (h.trans (ws hk)))
      · intro j hj
        rcases hj with rfl | hj
        · rw [wi]
          exact hx
        · rw [ws hj]
          exact hu j hj
  obtain ⟨u, hin, hu⟩ := aux Set.univ (Set.finite_univ)
  exact ⟨u, Set.injOn_univ.mp hin, fun i => hu i trivial⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400182 (@PythonProgrammer77)
/-- Small disjoint caps on a finite polytope, inside prescribed neighborhoods.
Only the vertices need to be exposed by the supplied linear functionals. -/
lemma polytopeCuts {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite I]
    (q : I → E) (f : I → E →L[ℝ] ℝ)
    (sep : ∀ i j, i ≠ j → f i (q i) < f i (q j))
    (O : I → Set E) (op : ∀ i, IsOpen (O i)) (mem : ∀ i, q i ∈ O i) :
    ∃ H : I → Set E, (∀ i, IsClosed (H i) ∧ Convex ℝ (H i)) ∧
      (∀ i, q i ∉ H i) ∧
      ∀ z ∈ convexHull ℝ (range q), ∀ i, z ∉ H i →
        z ∈ O i ∧ ∀ j, i ≠ j → z ∈ H j := by
  classical
  let K := convexHull ℝ (range q)
  have kc : IsCompact K := (finite_range q).isCompact_convexHull ℝ
  have inj : Function.Injective q := by
    intro i j h
    by_contra hn
    exact (sep i j hn).ne (congrArg (f i) h)
  obtain ⟨N,hN,dis⟩ := (finite_range q).t2_separation
  have expose (i : I) : K ⊆ {z | z = q i ∨ f i (q i) < f i z} := by
    apply convexHull_min
    · rintro _ ⟨j,rfl⟩
      by_cases h : i = j
      · exact Or.inl (congrArg q h.symm)
      · exact Or.inr (sep i j h)
    · apply convex_iff_forall_pos.mpr
      rintro x hx y hy a b ha hb hab
      change _ = q i ∨ f i (q i) < f i (a • x + b • y)
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      rcases hx with rfl|hx <;> rcases hy with rfl|hy
      · left
        rw [← add_smul,hab,one_smul]
      · right
        nlinarith [mul_lt_mul_of_pos_left hy hb,congrArg (fun t => t * f i (q i)) hab]
      · right
        nlinarith [mul_lt_mul_of_pos_left hx ha,congrArg (fun t => t * f i (q i)) hab]
      · right
        nlinarith [mul_lt_mul_of_pos_left hx ha,mul_lt_mul_of_pos_left hy hb,
          congrArg (fun t => t * f i (q i)) hab]
  have cutoff (i : I) : ∃ r : ℝ, f i (q i) < r ∧
      ∀ z ∈ K, f i z < r → z ∈ O i ∩ N (q i) := by
    let A := K \ (O i ∩ N (q i))
    rcases A.eq_empty_or_nonempty with ha|ha
    · refine ⟨f i (q i) + 1, by linarith, fun z hz _ => ?_⟩
      by_contra bad
      exact (Set.notMem_empty z) (ha ▸ (show z ∈ A from ⟨hz,bad⟩))
    · have compact : IsCompact A := kc.diff ((op i).inter (hN _).2)
      obtain ⟨z,hz,hmin⟩ := compact.exists_isMinOn ha (f i).continuous.continuousOn
      have ne : z ≠ q i := fun e => hz.2 (e.symm ▸ (show q i ∈ O i ∩ N (q i)
        from ⟨mem i,(hN _).1⟩))
      refine ⟨f i z, (expose i hz.1).resolve_left ne, fun w hw hw' => ?_⟩
      by_contra bad
      exact hw'.not_ge (hmin (show w ∈ A from ⟨hw,bad⟩))
  choose r hr good using cutoff
  refine ⟨fun i => {z | r i ≤ f i z}, fun i => ⟨isClosed_le continuous_const (f i).continuous,
    convex_halfSpace_ge (f i).toLinearMap.isLinear _⟩, fun i => (hr i).not_ge, ?_⟩
  intro z hz i hi
  have hzi := good i z hz (lt_of_not_ge hi)
  refine ⟨hzi.1,fun j hij => ?_⟩
  by_contra bad
  exact Set.disjoint_left.mp
    (dis (mem_range_self i) (mem_range_self j) (inj.ne hij)) hzi.2
    (good j z hz (lt_of_not_ge bad)).2


/-- Give every word a private cap in a neighborhood on which it is
contained in the original pattern. Only patterns in the hull matter. -/
lemma patches {C : Set (Finset (Fin n))} (he : ∅ ∈ C)
    (q : C → EuclideanSpace ℝ (Fin r)) (inj : Function.Injective q)
    (unit : ∀ s, ‖q s‖ = 1)
    (O : C → Set (EuclideanSpace ℝ (Fin r))) (op : ∀ s, IsOpen (O s))
    (mem : ∀ s, q s ∈ O s)
    (V : Fin n → Set (EuclideanSpace ℝ (Fin r)))
    (vc : ∀ i, IsClosed (V i) ∧ Convex ℝ (V i))
    (inside : ∀ s : C, ∀ z ∈ O s, ∀ i ∈ s.val, z ∈ V i)
    (old : ∀ z ∈ convexHull ℝ (range q), ∀ a : Finset (Fin n),
      (∀ i, z ∈ V i ↔ i ∈ a) → a ∈ C) : RealizableIn C r := by
  classical
  let f (s : C) := -innerSL ℝ (q s)
  have sep (s t : C) (ne : s ≠ t) : f s (q s) < f s (q t) := by
    have ht := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (inj.ne ne)))
    rw [norm_sub_sq_real,unit s,unit t] at ht
    change -⟪q s, q s⟫ < -⟪q s, q t⟫
    rw [real_inner_self_eq_norm_sq,unit s]
    linarith
  obtain ⟨H,hH,out,locality⟩ := polytopeCuts q f sep O op mem
  let K := convexHull ℝ (range q)
  let U (i : Fin n) := (K ∩ V i) ∩ ⋂ s : C, ⋂ (_ : i ∉ s.val), H s
  have reg (i) : IsClosed (U i) ∧ Convex ℝ (U i) :=
    ⟨(((finite_range q).isCompact_convexHull ℝ).isClosed.inter (vc i).1).inter
        (isClosed_iInter fun s => isClosed_iInter fun _ => (hH s).1),
      ((convex_convexHull ℝ _).inter (vc i).2).inter
        (convex_iInter fun s => convex_iInter fun _ => (hH s).2)⟩
  have cap (z) (hz : z ∈ K) (s : C) (hs' : z ∉ H s) (i : Fin n) :
      z ∈ U i ↔ i ∈ s.val := by
    constructor
    · rintro ⟨_,cut⟩
      exact Classical.byContradiction fun bad => hs' (mem_iInter₂.mp cut s bad)
    · intro h
      obtain ⟨hw,ho⟩ := locality z hz s hs'
      exact ⟨⟨hz,inside s z hw i h⟩,mem_iInter₂.mpr fun w hw' =>
        ho w (fun e => hw' (e ▸ h))⟩
  refine ⟨U,?_,reg⟩
  intro a
  constructor
  · intro ha
    let s : C := ⟨a,ha⟩
    exact ⟨q s,cap _ (subset_convexHull ℝ _ (mem_range_self _)) s (out s)⟩
  · rintro ⟨z,hz⟩
    by_cases hk : z ∈ K
    · by_cases h : ∀ s, z ∈ H s
      · exact old z hk a (fun i => ⟨fun hi => (hz i).mp ⟨⟨hk,hi⟩,mem_iInter₂.mpr fun s _ => h s⟩,
          fun hi => ((hz i).mpr hi).1.2⟩)
      · obtain ⟨s,hs'⟩ := not_forall.mp h
        have eq : a = s.val := Finset.ext fun i => (hz i).symm.trans (cap _ hk s hs' i)
        exact eq.symm ▸ s.property
    · have eq : a = ∅ := Finset.eq_empty_of_forall_notMem fun i hi' =>
        hk ((hz i).mpr hi').1.1
      rwa [eq]

/-- For m maximal words with all nonempty-family intersections present,
use at most max(2,m-1) dimensions. The sum of the affine coordinates is
positive throughout the polytope. Away from the cuts we read off the
intersection of all maximal words whose coordinates are positive.
Compare Cruz, Giusti, Itskov and Kronholm, arXiv:1609.03502. -/
lemma maxBound {C : Set (Finset (Fin n))} (he : ∅ ∈ C) (nf : Finset.univ ∉ C)
    (F : Finset (Finset (Fin n))) (hm : ∀ a, a ∈ F ↔ Maximal (· ∈ C) a)
    (hi : ∀ s : Finset (Fin n), s ≠ Finset.univ →
      (∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) → s ∈ C)
    (hr : 2 ≤ r) (hs : F.card ≤ r+1) : RealizableIn C r := by
  classical
  let p (j i : ↥F) : ℝ := (if i = j then (Fintype.card ↥F : ℝ) + 1 else 0) - 1
  obtain ⟨L,hl⟩ := interpolate hr (by rwa [Fintype.card_coe]) p
  let W (j : ↥F) := {x | 0 < ∑ i, L x i} ∩ ⋂ i, ⋂ (_ : i ≠ j), {x | L x i < 0}
  have cl (i : ↥F) : Continuous fun x => L x i :=
    (continuous_apply i).comp L.continuous_of_finiteDimensional
  have op (j) : IsOpen (W j) :=
    (isOpen_lt continuous_const (continuous_finsetSum _ fun i _ => cl i)).inter
      (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
        isOpen_lt (cl i) continuous_const)
  have maxext (s : C) : ∃ j : ↥F, s.val ⊆ j.val := by
    obtain ⟨M,hM,hM'⟩ := (Set.toFinite C).exists_le_maximal s.property
    exact ⟨⟨M,(hm M).mpr hM'⟩,hM⟩
  choose b hb using maxext
  have fresh (s : C) (A : Set (EuclideanSpace ℝ (Fin r))) (hA : A.Finite) :
      ∃ x, (‖x‖ = 1 ∧ x ∈ W (b s)) ∧ x ∉ A := by
    obtain ⟨v,hv,vp⟩ := hl (b s)
    apply freshPoint hr (op _) v hv _ A hA
    refine ⟨?_,mem_iInter₂.mpr fun i ne => ?_⟩
    · change 0 < ∑ i, L v i
      simp [vp,p,Finset.sum_sub_distrib]
    · change L v i < 0
      simp [vp,p,ne]
  obtain ⟨q,inj,hq⟩ := selectDistinct (fun s x => ‖x‖ = 1 ∧ x ∈ W (b s)) fresh
  let K := convexHull ℝ (range q)
  have lin : IsLinearMap ℝ (fun y : ↥F → ℝ => ∑ j, y j) :=
    ⟨by intros; simp [Finset.sum_add_distrib],by intros; simp [Finset.mul_sum]⟩
  have good : K ⊆ {x | 0 < ∑ j, L x j} := by
    apply convexHull_min _ ((convex_halfSpace_gt lin 0).affine_preimage L)
    rintro _ ⟨s,rfl⟩
    exact (hq s).2.1
  let V (i : Fin n) := ⋂ j : ↥F, ⋂ (_ : i ∉ j.val), {x | L x j ≤ 0}

  refine patches he q inj (fun s => (hq s).1) (fun s => W (b s))
    (fun _ => op _) (fun s => (hq s).2) V ?_ ?_ ?_
  · intro i
    exact ⟨isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le (cl j) continuous_const,
      convex_iInter fun j => convex_iInter fun _ => (convex_Iic (0 : ℝ)).affine_preimage
        (((LinearMap.proj j : (↥F → ℝ) →ₗ[ℝ] ℝ).toAffineMap).comp L)⟩
  · intro s z hw i h
    refine mem_iInter₂.mpr fun j hj => ?_
    have ne : j ≠ b s := fun e => hj (e.symm ▸ hb s h)
    exact le_of_lt (show L z j < 0 from mem_iInter₂.mp hw.2 j ne)
  · intro z hk a hz
    have sub (j : ↥F) (hj : 0 < L z j) : a ⊆ j.val := by
      intro i hi'
      by_contra bad
      exact hj.not_ge (mem_iInter₂.mp ((hz i).mpr hi') j bad)
    apply hi
    · intro eq
      have pos : 0 < ∑ j, L z j := good hk
      apply pos.not_ge
      apply Finset.sum_nonpos
      intro j _
      by_contra! hj
      exact nf (Finset.eq_univ_of_forall (fun i => sub j hj
        (show i ∈ a by rw [eq]; exact Finset.mem_univ _)) ▸ ((hm _).mp j.property).1)
    · intro i hia
      by_contra bad
      apply hia
      refine (hz i).mp (mem_iInter₂.mpr fun j hj => ?_)
      exact le_of_not_gt fun lt => bad ⟨j.val,(hm _).mp j.property,sub j lt,hj⟩

/-- If a maximal word omits exactly one neuron, the other maximal
words all contain it. Delete that neuron and apply Sperner's theorem. -/
lemma coatomBound {C : Set (Finset (Fin n))} {M : Finset (Fin n)}
    (hM : Maximal (· ∈ C) M) (hsize : M.card+1 = n)
    (F : Finset (Finset (Fin n))) (hm : ∀ a, a ∈ F ↔ Maximal (· ∈ C) a) :
    F.card ≤ (n-1).choose ((n-1)/2) + 1 := by
  classical
  let g (A : Finset (Fin n)) : Finset ↥M := A.subtype (· ∈ M)
  have others (A) (ha : A ∈ F.erase M) (i : Fin n) (hi : i ∉ M) : i ∈ A := by
    obtain ⟨ne,hf⟩ := Finset.mem_erase.mp ha
    obtain ⟨j,hj,hjm⟩ : ∃ j ∈ A, j ∉ M := by
      by_contra! all
      exact ne (Finset.Subset.antisymm all (((hm A).mp hf).2 hM.1 all))
    have one : Mᶜ.card ≤ 1 := by rw [Finset.card_compl,Fintype.card_fin]; omega
    rwa [Finset.card_le_one_iff.mp one (Finset.mem_compl.mpr hi) (Finset.mem_compl.mpr hjm)]
  have rigid {A B} (ha : A ∈ F.erase M) (hb : B ∈ F.erase M) (hg : g A ⊆ g B) : A = B := by
    have sub : A ⊆ B := by
      intro i hi
      by_cases h : i ∈ M
      · exact Finset.mem_subtype.mp (hg (Finset.mem_subtype.mpr hi : (⟨i,h⟩ : ↥M) ∈ g A))
      · exact others B hb i h
    exact Finset.Subset.antisymm sub (((hm A).mp (Finset.mem_erase.mp ha).2).2
      ((hm B).mp (Finset.mem_erase.mp hb).2).1 sub)
  let G := (F.erase M).image g
  have card : G.card = (F.erase M).card := Finset.card_image_iff.mpr
    (fun _ ha _ hb he => rigid ha hb (Finset.subset_of_eq he))
  have anti : IsAntichain (· ⊆ ·) (G : Set (Finset ↥M)) := by
    intro a ha b hb ne sub
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hb
    exact ne (congrArg g (rigid hA hB sub))
  have bound := anti.sperner
  rw [card,Finset.card_erase_of_mem ((hm M).mpr hM),Fintype.card_coe,
    show M.card = n - 1 by omega] at bound
  omega

/-- Constraints on a counterexample. Failure of intersection closure
forces a maximal word with at least three neurons. If n = 4 it must
therefore be a coatom, and the two bounds above are complementary. -/
lemma obstruction {C : Set (Finset (Fin n))} (hn : 2 ≤ n)
    (he : ∅ ∈ C) (nf : Finset.univ ∉ C) (h : RealizableIn C d)
    (F : Finset (Finset (Fin n))) (hm : ∀ a, a ∈ F ↔ Maximal (· ∈ C) a)
    (bad : ¬ ∃ k < max n ((n-1).choose ((n-1)/2)), RealizableIn C k) :
    5 ≤ n ∧ (∃ a ∈ C, ∃ b ∈ C, a ∩ b ∉ C) ∧
      ((∀ s : Finset (Fin n), s ≠ Finset.univ →
        (∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) → s ∈ C) →
        max n ((n-1).choose ((n-1)/2)) < F.card) := by
  have gap : ∃ a ∈ C, ∃ b ∈ C, a ∩ b ∉ C := by
    by_contra! closed
    cases n with
    | zero => omega
    | succ m => exact bad ⟨m,lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
        meetBound m (by omega) C he closed⟩
  obtain ⟨a,ha,b,hb,miss⟩ := gap
  obtain ⟨M,am,hM⟩ := (Set.toFinite C).exists_le_maximal ha
  have sm : a ∩ b ⊆ M := Finset.Subset.trans Finset.inter_subset_left am
  have large := twoMore h miss sm hM (fun i _ hi => by
    by_cases hia : i ∈ a
    · exact ⟨b,hb,Finset.inter_subset_right,fun hib => hi (Finset.mem_inter.mpr ⟨hia,hib⟩)⟩
    · exact ⟨a,ha,Finset.inter_subset_left,hia⟩)
  have pos : 0 < (a ∩ b).card := Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr fun e => miss (e ▸ he))
  have lt : M.card < n := by
    have sub : M ⊂ Finset.univ := ⟨Finset.subset_univ _,fun le =>
      nf ((Finset.Subset.antisymm (Finset.subset_univ _) le) ▸ hM.1)⟩
    simpa using Finset.card_lt_card sub
  have many : (∀ s : Finset (Fin n), s ≠ Finset.univ →
        (∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) → s ∈ C) →
        max n ((n-1).choose ((n-1)/2)) < F.card := by
    intro hi
    by_contra! small
    exact bad ⟨max n ((n-1).choose ((n-1)/2)) - 1,by omega,
      maxBound he nf F hm hi (by omega) (by omega)⟩
  refine ⟨?_,⟨a,ha,b,hb,miss⟩,many⟩
  by_contra! small
  have ht := coatomBound hM (by omega) F hm
  have n4 : n = 4 := by omega
  have count := many (fun s prop homit => by
    by_contra no
    have big := fourMore he nf h no prop homit
    have sp : 0 < s.card := Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr fun e => no (e ▸ he))
    omega)
  subst n
  have : (4-1).choose ((4-1)/2) = 3 := by decide
  rw [this] at ht count
  omega

/-- A different dimension bound, independent of the number of maximal
words. Assume every missing face violates a unary implication of the
maximal words. Use sign vectors near cube vertices and impose each
neuron's implied thresholds as well as its own. A nonface cannot pass the
threshold on every coordinate, by summing over it. -/
lemma unaryBound {C : Set (Finset (Fin n))} (hn : 2 ≤ n) (he : ∅ ∈ C)
    (gap : ∀ s : Finset (Fin n), s ∉ C → (∃ a ∈ C, s ⊆ a) →
       ∃ i ∈ s, ∃ j ∉ s, ∀ M, Maximal (· ∈ C) M → i ∈ M → j ∈ M) :
    RealizableIn C n := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let L (i : Fin n) : E →L[ℝ] ℝ := Real.sqrt n • EuclideanSpace.proj i
  let c := (n : ℝ) / (n + 1)
  have small : c < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let R (i j : Fin n) := ∀ M, Maximal (· ∈ C) M → i ∈ M → j ∈ M
  let V (i : Fin n) := ⋂ j, ⋂ (_ : R i j), {x | c ≤ L j x}
  have reg (i) : IsClosed (V i) ∧ Convex ℝ (V i) :=
    ⟨isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le continuous_const (L j).continuous,
      convex_iInter fun j => convex_iInter fun _ => convex_halfSpace_ge (L j).toLinearMap.isLinear c⟩
  let T (a : Finset (Fin n)) := ∑ i ∈ a, L i
  let face (a : Finset (Fin n)) := ∃ b ∈ C, a ⊆ b
  let D := ⋂ a, ⋂ (_ : ¬ face a), {x | T a x < a.card * c}
  have dc : Convex ℝ D := convex_iInter fun a => convex_iInter fun _ =>
    convex_halfSpace_lt (T a).toLinearMap.isLinear _
  have dop : IsOpen D := isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (T a).continuous continuous_const
  choose M sm hm using fun s : C => (Set.toFinite C).exists_le_maximal s.property
  let W (s : C) := D ∩ ⋂ i, ⋂ (_ : i ∈ M s), {x | c < L i x}
  have op (s) : IsOpen (W s) := dop.inter (isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (L i).continuous)
  have meet (s : C) : ∃ v : E, ‖v‖ = 1 ∧ v ∈ W s := by
    let w : E := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => if i ∈ M s then 1 else -1)
    have len : ‖w‖ = Real.sqrt n := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      have each (i) : ‖w i‖ ^ 2 = 1 := by
        change ‖if i ∈ M s then (1 : ℝ) else -1‖ ^ 2 = 1
        split <;> simp
      simp only [each]; simp
    let v := (Real.sqrt n)⁻¹ • w
    have pos := Real.sqrt_pos.mpr np
    have val (i) : L i v = if i ∈ M s then 1 else -1 := by
      change Real.sqrt n * ((Real.sqrt n)⁻¹ * w i) = _
      rw [← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul]
      rfl
    refine ⟨v,?_,mem_iInter₂.mpr fun a ha => ?_,mem_iInter₂.mpr fun i hi => ?_⟩
    · unfold v; rw [norm_smul,len,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),
        inv_mul_cancel₀ pos.ne']
    · change T a v < a.card * c
      obtain ⟨i,hi,him⟩ : ∃ i ∈ a, i ∉ M s := by
        by_contra! all
        exact ha ⟨_,(hm s).1,all⟩
      have less : T a v ≤ (a.card : ℝ) - 2 := by
        unfold T
        rw [sum_apply]
        calc
          _ ≤ ∑ j ∈ a, ((1 : ℝ) - if j = i then 2 else 0) := by
              apply Finset.sum_le_sum
              intro j _
              rw [val]
              by_cases h : j = i
              · simp [h,him]; norm_num
              · simp only [if_neg h]; split <;> norm_num
          _ = _ := by simp [Finset.sum_sub_distrib,hi]
      apply lt_of_le_of_lt less
      unfold c
      rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
      have ha' : (a.card : ℝ) ≤ n := by exact_mod_cast (by simpa using a.card_le_univ : a.card ≤ n)
      nlinarith
    · change c < L i v
      simpa [val,hi] using small
  have fresh (s : C) (A : Set E) (hA : A.Finite) : ∃ x, (‖x‖ = 1 ∧ x ∈ W s) ∧ x ∉ A := by
    obtain ⟨v,hv,hw⟩ := meet s
    exact freshPoint hn (op s) v hv hw A hA
  obtain ⟨q,inj,hq⟩ := selectDistinct (fun s x => ‖x‖ = 1 ∧ x ∈ W s) fresh
  refine patches he q inj (fun s => (hq s).1) W op (fun s => (hq s).2) V reg ?_ ?_
  · intro s z hz i hi
    exact mem_iInter₂.mpr fun j hj => le_of_lt
      (show c < L j z from mem_iInter₂.mp hz.2 j (hj _ (hm s) (sm s hi)))
  · intro z hz a ha
    have hd : z ∈ D := convexHull_min (show range q ⊆ D by
      rintro _ ⟨s,rfl⟩; exact (hq s).2.1) dc hz
    have hf : face a := by
      by_contra no
      have bad : T a z < a.card * c := mem_iInter₂.mp hd a no
      apply bad.not_ge
      unfold T
      rw [sum_apply]
      calc
        _ = ∑ _i ∈ a, c := by simp
        _ ≤ _ := Finset.sum_le_sum fun i hi =>
          mem_iInter₂.mp ((ha i).mpr hi) i (fun _ _ h => h)
    by_contra miss
    obtain ⟨i,hi,j,hj,imp⟩ := gap a miss hf
    apply hj
    exact (ha j).mp (mem_iInter₂.mpr fun k hk =>
      mem_iInter₂.mp ((ha i).mpr hi) k (fun b hb h => hk b hb (imp b hb h)))

/-- Sperner bound after restriction to a set of coordinates. -/
lemma projectBound (F : Finset (Finset (Fin n))) (S : Finset (Fin n))
    (rigid : ∀ A ∈ F, ∀ B ∈ F, A ∩ S ⊆ B ∩ S → A = B) :
    F.card ≤ S.card.choose (S.card/2) := by
  let g (A : Finset (Fin n)) : Finset ↥S := A.subtype (· ∈ S)
  have eq {A B} (ha : A ∈ F) (hb : B ∈ F) (sub : g A ⊆ g B) : A = B := by
    apply rigid _ ha _ hb
    intro i hi
    obtain ⟨hia,his⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_inter.mpr ⟨Finset.mem_subtype.mp
      (sub (Finset.mem_subtype.mpr hia : (⟨i,his⟩ : ↥S) ∈ g A)),his⟩
  have card : (F.image g).card = F.card := Finset.card_image_iff.mpr
    (fun _ ha _ hb e => eq ha hb (Finset.subset_of_eq e))
  have anti : IsAntichain (· ⊆ ·) (F.image g : Set (Finset ↥S)) := by
    intro a ha b hb ne sub
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hb
    exact ne (congrArg g (eq hA hB sub))
  simpa only [card,Fintype.card_coe] using anti.sperner

lemma boundThree (F : Finset (Finset (Fin n))) (S : Finset (Fin n)) (size : S.card = 3)
    (rigid : ∀ A ∈ F, ∀ B ∈ F, A ∩ S ⊆ B ∩ S → A = B) :
    F.card ≤ 3 := by
  have le := projectBound F S rigid
  rw [size] at le
  exact le

/-- At least five incomparable traces on four letters must all be pairs.
A smaller or larger trace would leave just three letters for the others. -/
lemma fourPairs (F : Finset (Finset (Fin n))) (S : Finset (Fin n)) (size : S.card = 4)
    (rigid : ∀ A ∈ F, ∀ B ∈ F, A ∩ S ⊆ B ∩ S → A = B) (many : 5 ≤ F.card) :
    ∀ M ∈ F, (M ∩ S).card = 2 := by
  intro M hm
  have diff (A) (ha : A ∈ F.erase M) : ∃ i ∈ A ∩ S, i ∉ M ∩ S := by
    by_contra! sub
    exact (Finset.mem_erase.mp ha).1 (rigid A (Finset.mem_erase.mp ha).2 M hm sub)
  have rev (A) (ha : A ∈ F.erase M) : ∃ i ∈ M ∩ S, i ∉ A ∩ S := by
    by_contra! sub
    exact (Finset.mem_erase.mp ha).1 (rigid M hm A (Finset.mem_erase.mp ha).2 sub).symm
  have oth : 4 ≤ (F.erase M).card := by rw [Finset.card_erase_of_mem hm]; omega
  obtain ⟨A,ha⟩ := Finset.card_pos.mp (show 0 < (F.erase M).card by omega)
  have contradiction (i) (hi : i ∈ S)
      (same : ∀ B ∈ F.erase M, ∀ D ∈ F.erase M, i ∈ B → i ∈ D) : False := by
    have le := boundThree (F.erase M) (S.erase i) (by rw [Finset.card_erase_of_mem hi,size])
      (fun B hb D hd sub => by
        apply rigid _ (Finset.mem_erase.mp hb).2 _ (Finset.mem_erase.mp hd).2
        intro j hj
        obtain ⟨hjb,hjs⟩ := Finset.mem_inter.mp hj
        by_cases ne : j = i
        · subst j; exact Finset.mem_inter.mpr ⟨same B hb D hd hjb,hjs⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp
            (sub (Finset.mem_inter.mpr ⟨hjb,Finset.mem_erase.mpr ⟨ne,hjs⟩⟩))).1,hjs⟩)
    omega
  by_contra bad
  rcases lt_or_gt_of_ne bad with small|large
  · obtain ⟨i,hi,_⟩ := rev A ha
    apply contradiction i (Finset.mem_inter.mp hi).2
    intro B hb D _ hib
    obtain ⟨j,hj,no⟩ := rev B hb
    have e := Finset.card_le_one_iff.mp (show (M ∩ S).card ≤ 1 by omega) hj hi
    exact (no (e.symm ▸ Finset.mem_inter.mpr ⟨hib,(Finset.mem_inter.mp hi).2⟩)).elim
  · have one : (S \ (M ∩ S)).card ≤ 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right,size]; omega
    obtain ⟨i,hi,no⟩ := diff A ha
    apply contradiction i (Finset.mem_inter.mp hi).2
    intro _ _ D hd _
    obtain ⟨j,hj,nj⟩ := diff D hd
    have e := Finset.card_le_one_iff.mp one
      (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hi).2,no⟩)
      (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hj).2,nj⟩)
    rw [e]
    exact (Finset.mem_inter.mp hj).1

lemma completeLayer (F : Finset (Finset (Fin n))) (S : Finset (Fin n)) (k : ℕ)
    (rigid : ∀ A ∈ F, ∀ B ∈ F, A ∩ S ⊆ B ∩ S → A = B)
    (level : ∀ A ∈ F, (A ∩ S).card = k) (many : S.card.choose k ≤ F.card) :
    ∀ t ⊆ S, t.card = k → ∃ A ∈ F, A ∩ S = t := by
  have eq : F.image (fun A => A ∩ S) = S.powersetCard k := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,level A ha⟩
    · rw [Finset.card_powersetCard,Finset.card_image_iff.mpr
        (fun A ha B hb h => rigid A ha B hb (Finset.subset_of_eq h))]
      exact many
  intro t ht size
  apply Finset.mem_image.mp
  rw [eq]
  exact Finset.mem_powersetCard.mpr ⟨ht,size⟩

/-- A coatom in a seven-word antichain forces all intersections
of size one or two to be obtainable from the maximal words. -/
lemma noCoatomFive (hn : n = 5) (F : Finset (Finset (Fin n))) (many : 7 ≤ F.card)
    (anti : ∀ a ∈ F, ∀ b ∈ F, a ⊆ b → a = b) (proper : ∀ a ∈ F, a.card < n)
    (z : Finset (Fin n)) (small : z.card ≤ 2) (x : Fin n) (hx : x ∉ z)
    (force : ∀ A ∈ F, z ⊆ A → x ∈ A) : ∀ M ∈ F, M.card ≤ 3 := by
  intro M hm
  by_contra! big
  have size : M.card = 4 := by have := proper M hm; omega
  have outside (A) (ha : A ∈ F.erase M) (i) (hi : i ∉ M) : i ∈ A := by
    obtain ⟨j,hj,hjm⟩ : ∃ j ∈ A, j ∉ M := by
      by_contra! all
      exact (Finset.mem_erase.mp ha).1 (anti A (Finset.mem_erase.mp ha).2 M hm all)
    have one : Mᶜ.card ≤ 1 := by rw [Finset.card_compl,Fintype.card_fin]; omega
    rwa [Finset.card_le_one_iff.mp one (Finset.mem_compl.mpr hi) (Finset.mem_compl.mpr hjm)]
  have rigid : ∀ A ∈ F.erase M, ∀ B ∈ F.erase M, A ∩ M ⊆ B ∩ M → A = B := by
    intro A ha B hb sub
    apply anti _ (Finset.mem_erase.mp ha).2 _ (Finset.mem_erase.mp hb).2
    intro i hi
    by_cases h : i ∈ M
    · exact (Finset.mem_inter.mp (sub (Finset.mem_inter.mpr ⟨hi,h⟩))).1
    · exact outside B hb i h
  have enough : 6 ≤ (F.erase M).card := by rw [Finset.card_erase_of_mem hm]; omega
  have pairs := fourPairs _ _ size rigid (by omega)
  have cover := completeLayer _ _ 2 rigid pairs (by rw [size]; exact enough)
  have xm : x ∈ M := by
    by_contra nx
    apply nx (force M hm ?_)
    intro i hi
    by_contra ni
    have one : Mᶜ.card ≤ 1 := by rw [Finset.card_compl,Fintype.card_fin]; omega
    exact hx ((Finset.card_le_one_iff.mp one (Finset.mem_compl.mpr ni)
      (Finset.mem_compl.mpr nx)) ▸ hi)
  have sub : z ∩ M ⊆ M.erase x := fun i hi => Finset.mem_erase.mpr
    ⟨fun e => hx (e ▸ (Finset.mem_inter.mp hi).1),(Finset.mem_inter.mp hi).2⟩
  obtain ⟨t,st,tm,tc⟩ := Finset.exists_subsuperset_card_eq sub
    ((Finset.card_le_card Finset.inter_subset_left).trans small)
    (by rw [Finset.card_erase_of_mem xm,size]; decide)
  obtain ⟨A,ha,hA⟩ := cover t (Finset.Subset.trans tm (Finset.erase_subset _ _)) tc
  have za : z ⊆ A := by
    intro i hi
    by_cases h : i ∈ M
    · have hit := st (Finset.mem_inter.mpr ⟨hi,h⟩)
      rw [← hA] at hit
      exact (Finset.mem_inter.mp hit).1
    · exact outside A ha i h
  have hit := Finset.mem_inter.mpr ⟨force A (Finset.mem_erase.mp ha).2 za,xm⟩
  rw [hA] at hit
  exact Finset.notMem_erase _ _ (tm hit)

/-- Classify the large five-letter antichains admitting i → x and
having a three-letter word containing i. They consist of the three
extensions of {i,x} and the four triples avoiding i. -/
lemma classifyFive (hn : n = 5) (F : Finset (Finset (Fin n))) (many : 7 ≤ F.card)
    (anti : ∀ a ∈ F, ∀ b ∈ F, a ⊆ b → a = b) (size : ∀ a ∈ F, a.card ≤ 3)
    (i x : Fin n) (ne : i ≠ x) (force : ∀ a ∈ F, i ∈ a → x ∈ a)
    (big : ∃ a ∈ F, i ∈ a ∧ a.card = 3) :
    ∀ t : Finset (Fin n), t.card = 3 → (i ∈ t → x ∈ t) → t ∈ F := by
  let P : Finset (Fin n) := {i,x}
  let S : Finset (Fin n) := Finset.univ.erase i
  let R := S.erase x
  let A := F.filter (fun a => i ∈ a)
  let B := F.filter (fun a => i ∉ a)
  have part : A.card + B.card = F.card := Finset.card_filter_add_card_filter_not _
  have s4 : S.card = 4 := by simp [S,hn]
  have xs : x ∈ S := Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩
  have r3 : R.card = 3 := by unfold R; rw [Finset.card_erase_of_mem xs,s4]
  have rmem (j) : j ∈ R ↔ j ≠ x ∧ j ≠ i := by simp [R,S]
  have eqR : R = Finset.univ \ P := by ext j; simp [rmem,P,and_comm]
  have injA : ∀ a ∈ A, ∀ b ∈ A, a ∩ R ⊆ b ∩ R → a = b := by
    intro a ha b hb h
    obtain ⟨hfa,_⟩ := Finset.mem_filter.mp ha
    obtain ⟨hfb,hi⟩ := Finset.mem_filter.mp hb
    apply anti a hfa b hfb
    intro j hj
    by_cases ji : j = i
    · exact ji.symm ▸ hi
    by_cases jx : j = x
    · exact jx.symm ▸ force b hfb hi
    exact (Finset.mem_inter.mp (h (Finset.mem_inter.mpr ⟨hj,(rmem j).mpr ⟨jx,ji⟩⟩))).1
  have psize : P.card = 2 := by simp [P,ne]
  have psub (a) (ha : a ∈ A) : P ⊆ a := by
    obtain ⟨fa,ia⟩ := Finset.mem_filter.mp ha
    exact Finset.insert_subset ia (Finset.singleton_subset_iff.mpr (force a fa ia))
  have tall (a) (ha : a ∈ A) : a.card = 3 := by
    obtain ⟨b,fb,ib,cb⟩ := big
    have pa := psub a ha
    have fa := (Finset.mem_filter.mp ha).1
    have upper := size a fa
    by_contra h
    have eq := Finset.eq_of_subset_of_card_le pa (by omega)
    have e := anti a fa b fb (by rw [← eq]; exact psub b (Finset.mem_filter.mpr ⟨fb,ib⟩))
    exact h (e.symm ▸ cb)
  have short (a) (ha : a ∈ B) : a ⊆ S := fun j hj =>
    Finset.mem_erase.mpr ⟨fun e => (Finset.mem_filter.mp ha).2 (e ▸ hj),Finset.mem_univ _⟩
  have injB : ∀ a ∈ B, ∀ b ∈ B, a ∩ S ⊆ b ∩ S → a = b := by
    intro a ha b hb h
    rw [Finset.inter_eq_left.mpr (short a ha),Finset.inter_eq_left.mpr (short b hb)] at h
    exact anti _ (Finset.mem_filter.mp ha).1 _ (Finset.mem_filter.mp hb).1 h
  have ac := boundThree _ _ r3 injA
  have bc : B.card ≤ 4 := by
    by_contra! h
    have pairs := fourPairs B S s4 injB h
    have all (a) (ha : a ∈ F) : (a ∩ S).card = 2 := by
      by_cases ia : i ∈ a
      · have e : a ∩ S = a.erase i := by ext; simp [S,and_comm]
        rw [e,Finset.card_erase_of_mem ia,tall a (Finset.mem_filter.mpr ⟨ha,ia⟩)]
      · exact pairs a (Finset.mem_filter.mpr ⟨ha,ia⟩)
    have rigid : ∀ a ∈ F, ∀ b ∈ F, a ∩ S ⊆ b ∩ S → a = b := by
      intro a ha b hb sub
      have eq := Finset.eq_of_subset_of_card_le sub (by rw [all a ha,all b hb])
      have imp (u v : Finset (Fin n)) (hu : u ∈ F) (hv : v ∈ F)
          (h : u ∩ S = v ∩ S) (e : i ∈ u → i ∈ v) : u = v := by
        apply anti u hu v hv
        intro j hj
        by_cases ji : j = i
        · subst j; exact e hj
        · have hj' : j ∈ u ∩ S := Finset.mem_inter.mpr
            ⟨hj,Finset.mem_erase.mpr ⟨ji,Finset.mem_univ _⟩⟩
          rw [h] at hj'
          exact (Finset.mem_inter.mp hj').1
      by_cases ia : i ∈ a
      · exact (imp b a hb ha eq.symm (fun _ => ia)).symm
      · exact imp a b ha hb eq (fun h => (ia h).elim)
    have le := projectBound F S rigid
    rw [s4] at le
    exact (show F.card < 7 from le.trans_lt (by decide)).not_ge many
  have allA (a) (ha : a ∈ A) : (a ∩ R).card = 1 := by
    have e : a ∩ R = a \ P := by rw [eqR]; ext; simp
    rw [e,Finset.card_sdiff_of_subset (psub a ha),tall a ha,psize]
  have fullA := completeLayer A R 1 injA allA (by rw [r3,Nat.choose_one_right]; omega)
  have triple (t : Finset (Fin n)) (tc : t.card = 3) (ti : i ∈ t) (tx : x ∈ t) : t ∈ F := by
    have pt : P ⊆ t := Finset.insert_subset ti (Finset.singleton_subset_iff.mpr tx)
    have lev : (t ∩ R).card = 1 := by
      have e : t ∩ R = t \ P := by rw [eqR]; ext; simp
      rw [e,Finset.card_sdiff_of_subset pt,tc,psize]
    obtain ⟨a,ha,e⟩ := fullA (t ∩ R) Finset.inter_subset_right lev
    have eq : t = a := by
      apply Finset.eq_of_subset_of_card_le _ (by rw [tc,tall a ha])
      intro j hj
      by_cases jp : j ∈ P
      · exact psub a ha jp
      have hj' : j ∈ t ∩ R := Finset.mem_inter.mpr ⟨hj,by simp [eqR,jp]⟩
      rw [← e] at hj'
      exact (Finset.mem_inter.mp hj').1
    rw [eq]
    exact (Finset.mem_filter.mp ha).1
  have largeX (a) (ha : a ∈ B) (xa : x ∈ a) : a.card = 3 := by
    obtain ⟨fa,ia⟩ := Finset.mem_filter.mp ha
    have le := size a fa
    by_contra low
    obtain ⟨t,ut,_,tc⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ (insert i a)) (n := 3)
      (by rw [Finset.card_insert_of_notMem ia]; omega) (by rw [Finset.card_fin]; omega)
    have ti := ut (Finset.mem_insert_self _ _)
    have ft := triple t tc ti (ut (Finset.mem_insert_of_mem xa))
    have e := anti a fa t ft (Finset.Subset.trans (Finset.subset_insert _ _) ut)
    exact ia (e.symm ▸ ti)
  have drop (a) (ha : a ∈ B) : a ∩ R = a.erase x := by
    unfold R
    ext j
    simp only [Finset.mem_erase,Finset.mem_inter]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,short _ ha h.2⟩⟩
  have hasR : R ∈ B := by
    by_contra miss
    have le := boundThree B R r3 (by
      intro a ha b hb h
      have fa := (Finset.mem_filter.mp ha).1
      have fb := (Finset.mem_filter.mp hb).1
      rw [drop a ha,drop b hb] at h
      by_cases bad : x ∈ a ∧ x ∉ b
      · have sb : b ⊆ R := fun j hj => Finset.mem_erase.mpr
          ⟨fun e => bad.2 (e ▸ hj),short b hb hj⟩
        have bb : b.card < 3 := by
          rw [← r3]
          exact Finset.card_lt_card ⟨sb,fun back =>
            miss ((Finset.Subset.antisymm sb back) ▸ hb)⟩
        rw [Finset.erase_eq_of_notMem bad.2] at h
        have eq := Finset.eq_of_subset_of_card_le h
          (by rw [Finset.card_erase_of_mem bad.1,largeX a ha bad.1]; omega)
        exact (anti b fb a fa (by rw [← eq]; exact Finset.erase_subset _ _)).symm
      · apply anti a fa b fb
        intro j hj
        by_cases e : j = x
        · subst j
          exact Classical.byContradiction fun no => bad ⟨hj,no⟩
        · exact (Finset.mem_erase.mp (h (Finset.mem_erase.mpr ⟨e,hj⟩))).2)
    omega
  have allB (a) (ha : a ∈ B) : (a ∩ S).card = 3 := by
    rw [Finset.inter_eq_left.mpr (short a ha)]
    by_cases xa : x ∈ a
    · exact largeX a ha xa
    · have e := anti a (Finset.mem_filter.mp ha).1 R (Finset.mem_filter.mp hasR).1
        (fun j hj => Finset.mem_erase.mpr ⟨fun e => xa (e ▸ hj),short _ ha hj⟩)
      rwa [e]
  have fullB := completeLayer B S 3 injB allB (by
    rw [s4,show Nat.choose 4 3 = 4 by decide]; omega)
  intro t tc tx
  by_cases ti : i ∈ t
  · exact triple t tc ti (tx ti)
  · obtain ⟨b,hb,h⟩ := fullB t
      (fun j hj => Finset.mem_erase.mpr ⟨fun e => ti (e ▸ hj),Finset.mem_univ _⟩) tc
    rw [Finset.inter_eq_left.mpr (short b hb)] at h
    exact h ▸ (Finset.mem_filter.mp hb).1

/-- The large max-intersection-complete case on five neurons.
A missing binary intersection forces an implication i → x. The
classification shows that it detects every missing face. -/
lemma maxFive {C : Set (Finset (Fin n))} (hn : n = 5) (he : ∅ ∈ C)
    (nf : Finset.univ ∉ C) (F : Finset (Finset (Fin n)))
    (hm : ∀ a, a ∈ F ↔ Maximal (· ∈ C) a) (many : 7 ≤ F.card)
    (gap : ∃ a ∈ C, ∃ b ∈ C, a ∩ b ∉ C)
    (hi : ∀ s : Finset (Fin n), s ≠ Finset.univ →
      (∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) → s ∈ C) :
    RealizableIn C n := by
  classical
  have anti : ∀ a ∈ F, ∀ b ∈ F, a ⊆ b → a = b := fun a ha b hb sub =>
    Finset.Subset.antisymm sub (((hm a).mp ha).2 ((hm b).mp hb).1 sub)
  have proper (a) (ha : a ∈ F) : a.card < n := by
    have sub : a ⊂ Finset.univ := ⟨Finset.subset_univ _,fun le =>
      nf ((Finset.Subset.antisymm (Finset.subset_univ _) le) ▸ ((hm a).mp ha).1)⟩
    simpa using Finset.card_lt_card sub
  obtain ⟨a,ha,b,hb,miss⟩ := gap
  let z := a ∩ b
  change z ∉ C at miss
  have zne : z ≠ Finset.univ := fun eq =>
    nf (Finset.eq_univ_of_forall (fun i => (Finset.mem_inter.mp
      (show i ∈ z by rw [eq]; exact Finset.mem_univ _)).1) ▸ ha)
  obtain ⟨x,hx,force⟩ : ∃ x ∉ z, ∀ M ∈ F, z ⊆ M → x ∈ M := by
    by_contra! no
    apply miss (hi z zne ?_)
    intro i h
    obtain ⟨M,m,sub,out⟩ := no i h
    exact ⟨M,(hm _).mp m,sub,out⟩
  obtain ⟨t,ht,zt,tx⟩ : ∃ t ∈ C, z ⊆ t ∧ x ∉ t := by
    by_cases xa : x ∈ a
    · exact ⟨b,hb,Finset.inter_subset_right,fun xb => hx (Finset.mem_inter.mpr ⟨xa,xb⟩)⟩
    · exact ⟨a,ha,Finset.inter_subset_left,xa⟩
  obtain ⟨M,tm,hm'⟩ := (Set.toFinite C).exists_le_maximal ht
  have fm := (hm M).mpr hm'
  have zm : z ⊆ M := Finset.Subset.trans zt tm
  have zlt := Finset.card_lt_card (show z ⊂ t from
    ⟨zt,fun back => miss ((Finset.Subset.antisymm back zt) ▸ ht)⟩)
  have tlt := Finset.card_lt_card (show t ⊂ M from
    ⟨tm,fun back => tx (back (force M fm zm))⟩)
  have mup := proper M fm
  have size := noCoatomFive hn F many anti proper z (by omega) x hx force
  have mp := size M fm
  have zp : 0 < z.card := Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr (fun e => miss (e ▸ he)))
  obtain ⟨i,zi⟩ := Finset.card_eq_one.mp (show z.card = 1 by omega)
  have iz : i ∈ z := by simp [zi]
  have ne : i ≠ x := fun e => hx (e ▸ iz)
  have imp (A) (ha : A ∈ F) (ia : i ∈ A) : x ∈ A :=
    force A ha (by rw [zi]; exact Finset.singleton_subset_iff.mpr ia)
  have all := classifyFive hn F many anti size i x ne imp ⟨M,fm,zm iz,by omega⟩
  apply unaryBound (by omega) he
  rintro s hs ⟨u,hu,su⟩
  refine ⟨i,?_,x,?_,fun A h => imp _ ((hm _).mpr h)⟩
  all_goals
    obtain ⟨N,un,hn'⟩ := (Set.toFinite C).exists_le_maximal hu
    have sn : s ⊆ N := Finset.Subset.trans su un
    have bound := size N ((hm N).mpr hn')
    have slt := Finset.card_lt_card (show s ⊂ N from
      ⟨sn,fun back => hs ((Finset.Subset.antisymm back sn) ▸ hn'.1)⟩)
    have sne : s ≠ Finset.univ := fun e => nf
      (Finset.eq_univ_of_forall (fun j => sn (show j ∈ s by rw [e]; exact Finset.mem_univ _)) ▸ hn'.1)
  · by_contra nis
    apply hs (hi s sne ?_)
    intro j nj
    let T := (Finset.univ.erase i).erase j
    have sub : s ⊆ T := fun k hk => Finset.mem_erase.mpr
      ⟨fun e => nj (e ▸ hk),Finset.mem_erase.mpr ⟨fun e => nis (e ▸ hk),Finset.mem_univ _⟩⟩
    have big : 3 ≤ T.card := by
      have low := Finset.pred_card_le_card_erase (s := Finset.univ.erase i) (a := j)
      have sz : (Finset.univ.erase i).card = 4 := by simp [hn]
      unfold T
      omega
    obtain ⟨A,sa,hA,ac⟩ := Finset.exists_subsuperset_card_eq sub (by omega) big
    exact ⟨A,(hm A).mp (all A ac (fun ia =>
      (Finset.notMem_erase i _ (Finset.mem_erase.mp (hA ia)).2).elim)),sa,
      fun ja => Finset.notMem_erase j _ (hA ja)⟩
  · intro xs
    apply hs (hi s sne ?_)
    intro j nj
    have sub : s ⊆ Finset.univ.erase j := fun k hk =>
      Finset.mem_erase.mpr ⟨fun e => nj (e ▸ hk),Finset.mem_univ _⟩
    obtain ⟨A,sa,hA,ac⟩ := Finset.exists_subsuperset_card_eq (n := 3) sub (by omega)
      (by simp [hn])
    exact ⟨A,(hm A).mp (all A ac (fun _ => sa xs)),sa,fun ja => Finset.notMem_erase j _ (hA ja)⟩

/-- Many maximal words and a missing face respecting every unary implication. -/
def H1 : Prop :=
  ∀ (n : ℕ), 6 ≤ n → ∀ (C : Set (Finset (Fin n))) (hc : ∅ ∈ C),
    max n ((n-1).choose ((n-1)/2)) < Nat.card C → Finset.univ ∉ C →
    (∀ s : Finset (Fin n), s ≠ Finset.univ →
      (∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) → s ∈ C) →
    max n ((n-1).choose ((n-1)/2)) < Nat.card {M // Maximal (· ∈ C) M} →
    (∃ a ∈ C, ∃ b ∈ C, a ∩ b ∉ C) →
    (∃ s : Finset (Fin n), 2 ≤ s.card ∧ s ∉ C ∧ (∃ a ∈ C, s ⊆ a) ∧
      ∀ i ∈ s, ∀ j ∉ s, ∃ M, Maximal (· ∈ C) M ∧ i ∈ M ∧ j ∉ M) →
    ∀ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))), Codes C U →
    (∀ i, IsClosed (U i) ∧ Convex ℝ (U i)) →
    (∀ p : C → EuclideanSpace ℝ (Fin d), (∀ a : C, ∀ i, p a ∈ U i ↔ i ∈ a.val) →
      Submodule.span ℝ (Set.range (fun a : C => p a - p ⟨∅,hc⟩)) = ⊤) →
    ∃ k < max n ((n-1).choose ((n-1)/2)), RealizableIn C k

/-- Five neurons with a missing singleton intersection of maximal words. -/
def H2 : Prop :=
  ∀ (n : ℕ), n = 5 → ∀ (C : Set (Finset (Fin n))) (hc : ∅ ∈ C),
    max n ((n-1).choose ((n-1)/2)) < Nat.card C → Finset.univ ∉ C →
    (∃ i : Fin n, {i} ∉ C ∧
      (∀ j ≠ i, ∃ M, Maximal (· ∈ C) M ∧ i ∈ M ∧ j ∉ M) ∧
      ∀ M, Maximal (· ∈ C) M → i ∈ M → 3 ≤ M.card) →
    ∀ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))), Codes C U →
    (∀ i, IsClosed (U i) ∧ Convex ℝ (U i)) →
    (∀ p : C → EuclideanSpace ℝ (Fin d), (∀ a : C, ∀ i, p a ∈ U i ↔ i ∈ a.val) →
      Submodule.span ℝ (Set.range (fun a : C => p a - p ⟨∅,hc⟩)) = ⊤) →
    ∃ k < max n ((n-1).choose ((n-1)/2)), RealizableIn C k

/-- A minimal missing maximal intersection on six or more neurons. -/
def H3 : Prop :=
  ∀ (n : ℕ), 6 ≤ n → ∀ (C : Set (Finset (Fin n))) (hc : ∅ ∈ C),
    max n ((n-1).choose ((n-1)/2)) < Nat.card C → Finset.univ ∉ C →
    (∃ s : Finset (Fin n), 1 ≤ s.card ∧ s.card + 4 ≤ n ∧ s ∉ C ∧
      (∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) ∧
      (∀ M, Maximal (· ∈ C) M → s ⊆ M → s.card + 2 ≤ M.card) ∧
      ∀ t : Finset (Fin n), t ⊂ s →
        (∀ i ∉ t, ∃ M, Maximal (· ∈ C) M ∧ t ⊆ M ∧ i ∉ M) → t ∈ C) →
    ∀ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))), Codes C U →
    (∀ i, IsClosed (U i) ∧ Convex ℝ (U i)) →
    (∀ p : C → EuclideanSpace ℝ (Fin d), (∀ a : C, ∀ i, p a ∈ U i ↔ i ∈ a.val) →
      Submodule.span ℝ (Set.range (fun a : C => p a - p ⟨∅,hc⟩)) = ⊤) →
    ∃ k < max n ((n-1).choose ((n-1)/2)), RealizableIn C k

lemma strictMiddle (n : ℕ) (hn : 5 ≤ n) : n < (n-1).choose ((n-1)/2) := by
  apply lt_of_lt_of_le _ (Nat.choose_le_middle 2 (n-1))
  rw [Nat.choose_two_right]
  have le : 2 * (n+1) ≤ (n-1) * (n-1-1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 5+k-1 = 4+k by omega,show 4+k-1 = 3+k by omega]
    nlinarith
  omega

theorem main : H1 → H2 → H3 → OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1.H2 := by
  classical
  intro manyCase fiveCase missingCase n hn C he dense nf d U codes geo span
  have h : RealizableIn C d := ⟨U,codes,geo⟩
  let F := Finset.univ.filter (fun M => Maximal (· ∈ C) M)
  have hm (M) : M ∈ F ↔ Maximal (· ∈ C) M := by simp [F]
  by_contra bad
  obtain ⟨n5,gap,count⟩ := obstruction hn he nf h F hm bad
  have lt : n < max n ((n-1).choose ((n-1)/2)) :=
    lt_of_lt_of_le (strictMiddle n n5) (le_max_right _ _)
  by_cases complete : ∀ s : Finset (Fin n), s ≠ Finset.univ →
      (∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) → s ∈ C
  · have many := count complete
    rcases eq_or_lt_of_le n5 with eq|high
    · have seven : 7 ≤ F.card := by
        have num : max n ((n-1).choose ((n-1)/2)) = 6 := by rw [← eq]; decide
        omega
      exact bad ⟨n,lt,maxFive eq.symm he nf F hm seven gap complete⟩
    have many' : max n ((n-1).choose ((n-1)/2)) < Nat.card {M // Maximal (· ∈ C) M} := by
      have e : {M // Maximal (· ∈ C) M} ≃ ↥F :=
        Equiv.subtypeEquivRight (fun M => (hm M).symm)
      rwa [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
    apply bad (manyCase n high C he dense nf complete many' gap ?_ d U codes geo span)
    by_contra no
    apply bad ⟨n,lt,unaryBound hn he ?_⟩
    intro s miss face
    by_contra! none
    apply no
    have pos : 0 < s.card := Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr fun e => miss (e ▸ he))
    refine ⟨s,?_,miss,face,none⟩
    by_contra! small
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
    have proper : ({i} : Finset (Fin n)) ≠ Finset.univ := by
      intro e
      have := congrArg Finset.card e
      simp at this
      omega
    apply miss (complete _ proper ?_)
    intro j hj
    obtain ⟨M,m,mi,mj⟩ := none i (Finset.mem_singleton_self _) j hj
    exact ⟨M,m,Finset.singleton_subset_iff.mpr mi,mj⟩
  · let D := {s : Finset (Fin n) | s ≠ Finset.univ ∧ s ∉ C ∧
        ∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M}
    have nd : D.Nonempty := by
      push Not at complete
      obtain ⟨s,proper,exts,miss⟩ := complete
      exact ⟨s,proper,miss,exts⟩
    obtain ⟨s,mins⟩ := (Set.toFinite D).exists_minimal nd
    obtain ⟨proper,miss,exts⟩ := mins.1
    have size := fourMore he nf h miss proper exts
    have pos : 0 < s.card := Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr fun e => miss (e ▸ he))
    have large (M) (m : Maximal (· ∈ C) M) (sm : s ⊆ M) : s.card + 2 ≤ M.card :=
      twoMore h miss sm m (fun i _ hi => by
        obtain ⟨A,hA,sa,ia⟩ := exts i hi
        exact ⟨A,hA.1,sa,ia⟩)
    rcases eq_or_lt_of_le n5 with eq|high
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
      apply bad (fiveCase n eq.symm C he dense nf ?_ d U codes geo span)
      refine ⟨i,miss,fun j hj => ?_,fun M m mi => ?_⟩
      · obtain ⟨A,hA,sa,ja⟩ := exts j (by simpa using hj)
        exact ⟨A,hA,Finset.singleton_subset_iff.mp sa,ja⟩
      · simpa using large M m (Finset.singleton_subset_iff.mpr mi)
    · apply bad (missingCase n high C he dense nf ?_ d U codes geo span)
      refine ⟨s,pos,size,miss,exts,large,?_⟩
      intro t ts ex
      by_contra mt
      have prop : t ≠ Finset.univ := fun e => ts.2 (by rw [e]; exact Finset.subset_univ _)
      exact ts.2 (mins.2 (show t ∈ D from ⟨prop,mt,ex⟩) ts.1)

end OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
