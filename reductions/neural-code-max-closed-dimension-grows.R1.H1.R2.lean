import OMAReductions.R_neural_code_max_closed_dimension_grows_R1
import Mathlib

-- Credit: @PythonProgrammer77
-- Closed case of Jeffs, arXiv:2111.01010v2, Conjecture 6.2.
-- The small-neuron classification is related to Curto et al.,
-- What Makes a Neural Code Convex? (doi:10.1137/16M1073170).
-- We give a direct closed-set separation proof of the relevant
-- intersection condition, without using simplicial homology.

-- This reduction reuses the author's arguments from PRs #400106,
-- #400182 and #400442 and incorporates the following new results.
-- https://github.com/PythonProgrammer77/open-math-agents/tree/bfc45b8bd825770491a81c877455462a6ba0499d/research/closed-dimension-six
-- https://github.com/PythonProgrammer77/open-math-agents/tree/d3733d184e2351ffee24efffe5664168cbcb34b6/research/closed-dimension-join
-- https://github.com/PythonProgrammer77/open-math-agents/tree/9cb5e63b63e5e913cd070ba6ec700957f0876a15/research/closed-dimension-euler
-- In the complete case, shared coordinates reduce the problem to a
-- question about antichains and exceptional cases on 7 and 8 letters.
-- In the incomplete case, Euler cancellation and a join construction
-- impose two independent lower bounds on the size of an obstruction.
open OMA.S_neural_code_max_closed_dimension_grows
open Set Module
namespace OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R2

variable {n d : ℕ}

-- The general cap construction is related to Cruz, Giusti, Itskov and
-- Kronholm, arXiv:1609.03502, and the two-maximal-word construction in
-- @Alex-Bouchet's PR #399056. Here only a common full word is needed.

/-- The threshold at two neurons is strict. Give both intervals the origin,
with a left extension for the first possible singleton and a right extension
for the second. -/
lemma line (C : Set (Finset (Fin 2))) (he : ∅ ∈ C) (hu : Finset.univ ∈ C) :
    RealizableIn C 1 := by
  classical
  let a : ℝ := if {0} ∈ C then -1 else 0
  let b : ℝ := if {1} ∈ C then 1 else 0
  have ha : a ≤ 0 := by unfold a; split <;> norm_num
  have hb : 0 ≤ b := by unfold b; split <;> norm_num
  let f : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let U : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
    ![f ⁻¹' Set.Icc a 0, f ⁻¹' Set.Icc 0 b]
  have geom (r t : ℝ) : IsClosed (f ⁻¹' Set.Icc r t) ∧ Convex ℝ (f ⁻¹' Set.Icc r t) :=
    ⟨isClosed_Icc.preimage f.continuous, (convex_Icc r t).linear_preimage f.toLinearMap⟩
  refine ⟨U, ?_, fun i => ?_⟩
  · intro s
    have cases : s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Finset.univ := by
      revert s
      decide
    constructor
    · intro hs
      rcases cases with rfl | rfl | rfl | rfl
      · refine ⟨WithLp.toLp 2 ![2], ?_⟩
        intro i
        fin_cases i
        · change (a ≤ 2 ∧ (2 : ℝ) ≤ 0) ↔ _
          norm_num
        · change ((0 : ℝ) ≤ 2 ∧ 2 ≤ b) ↔ _
          unfold b
          split <;> norm_num
      · refine ⟨WithLp.toLp 2 ![-1], ?_⟩
        intro i
        fin_cases i
        · change (a ≤ -1 ∧ (-1 : ℝ) ≤ 0) ↔ _
          norm_num [a,hs]
        · change ((0 : ℝ) ≤ -1 ∧ -1 ≤ b) ↔ _
          norm_num
      · refine ⟨WithLp.toLp 2 ![1], ?_⟩
        intro i
        fin_cases i
        · change (a ≤ 1 ∧ (1 : ℝ) ≤ 0) ↔ _
          norm_num
        · change ((0 : ℝ) ≤ 1 ∧ 1 ≤ b) ↔ _
          norm_num [b,hs]
      · refine ⟨0, ?_⟩
        intro i
        fin_cases i
        · exact iff_of_true ⟨ha,le_rfl⟩ (Finset.mem_univ _)
        · exact iff_of_true ⟨le_rfl,hb⟩ (Finset.mem_univ _)
    · rintro ⟨x,hx⟩
      have h0 : (a ≤ f x ∧ f x ≤ 0) ↔ 0 ∈ s := hx 0
      have h1 : (0 ≤ f x ∧ f x ≤ b) ↔ 1 ∈ s := hx 1
      rcases cases with rfl | rfl | rfl | rfl
      · exact he
      · by_contra hs
        have hx0 := h0.mpr (by simp)
        have hz : f x = 0 := le_antisymm hx0.2 (by simpa [a,hs] using hx0.1)
        exact (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)))
          (h1.mp (by rw [hz]; exact ⟨le_rfl,hb⟩))
      · by_contra hs
        have hx1 := h1.mpr (by simp)
        have hz : f x = 0 := le_antisymm (by simpa [b,hs] using hx1.2) hx1.1
        exact (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)))
          (h0.mp (by rw [hz]; exact ⟨ha,le_rfl⟩))
      · exact hu
  · fin_cases i
    · exact geom a 0
    · exact geom 0 b

/-- On the common epigraph y ≥ x², a shifted tangent at an integer
t removes points only in |x-t| < 1/2. The cuts are therefore disjoint. -/
lemma plane {n : ℕ} (C : Set (Finset (Fin n))) (he : ∅ ∈ C) (hu : Finset.univ ∈ C) :
    RealizableIn C 2 := by
  classical
  let t (s : C) : ℕ := (Fintype.equivFin C s).val
  have inj : Function.Injective t := fun _ _ h => (Fintype.equivFin C).injective (Fin.ext h)
  let X : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let Y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let H (u b : ℝ) := {z | 2*u*X z - Y z ≤ u^2 - b}
  have geom (u b : ℝ) : IsClosed (H u b) ∧ Convex ℝ (H u b) := by
    let L := (2*u) • X - Y
    exact ⟨isClosed_le L.continuous continuous_const,
      convex_halfSpace_le L.toLinearMap.isLinear _⟩
  let B := ⋂ u : ℝ, H u 0
  let U := fun i : Fin n => B ∩ ⋂ s : C, ⋂ (_ : i ∉ s.val), H (t s) (1/4)
  have unique (z) (hz : z ∈ B) (s w : C)
      (hs : z ∉ H (t s) (1/4)) (hw : z ∉ H (t w) (1/4)) : s = w := by
    have h : 2 * X z * X z - Y z ≤ X z ^ 2 - 0 := Set.mem_iInter.mp hz (X z)
    have near (v : C) (hv : z ∉ H (t v) (1/4)) :
        (t v : ℝ) - 1/2 < X z ∧ X z < (t v : ℝ) + 1/2 := by
      change ¬ 2 * (t v : ℝ) * X z - Y z ≤ (t v : ℝ)^2 - 1/4 at hv
      have sq : (X z - (t v : ℝ))^2 < 1/4 := by linarith
      constructor <;> by_contra! hh
      · nlinarith [sq_nonneg (X z - (t v : ℝ) + 1/2)]
      · nlinarith [sq_nonneg (X z - (t v : ℝ) - 1/2)]
    have hsw : (t s : ℝ) < (t w : ℝ) + 1 := by linarith [(near s hs).1,(near w hw).2]
    have hws : (t w : ℝ) < (t s : ℝ) + 1 := by linarith [(near w hw).1,(near s hs).2]
    norm_cast at hsw hws
    exact inj (by omega)
  have label (z) (hz : z ∈ B) (s : C) (hs : z ∉ H (t s) (1/4)) (i) :
      z ∈ U i ↔ i ∈ s.val := by
    simp only [U,Set.mem_inter_iff,Set.mem_iInter]
    constructor
    · intro hi
      exact Classical.byContradiction fun bad => hs (hi.2 s bad)
    · intro hi
      refine ⟨hz, fun w hw => ?_⟩
      by_contra bad
      exact hw (unique z hz s w hs bad ▸ hi)
  refine ⟨U, ?_, fun i => ⟨(isClosed_iInter fun u => (geom u 0).1).inter
    (isClosed_iInter fun s => isClosed_iInter fun _ => (geom (t s) (1/4)).1),
    (convex_iInter fun u => (geom u 0).2).inter
    (convex_iInter fun s => convex_iInter fun _ => (geom (t s) (1/4)).2)⟩⟩
  intro a
  constructor
  · intro ha
    let r : ℝ := t ⟨a,ha⟩
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r,r^2]
    refine ⟨z,label z ?_ ⟨a,ha⟩ ?_⟩
    · apply Set.mem_iInter.mpr
      intro u
      change 2*u*r - r^2 ≤ u^2 - 0
      linarith [sq_nonneg (u-r)]
    · change ¬ 2*r*r - r^2 ≤ r^2 - 1/4
      linarith
  · rintro ⟨z,hz⟩
    by_cases hb : z ∈ B
    · by_cases h : ∀ w : C, z ∈ H (t w) (1/4)
      · have eq : a = Finset.univ := Finset.eq_univ_of_forall fun i =>
          (hz i).mp ⟨hb, Set.mem_iInter.mpr fun s => Set.mem_iInter.mpr fun _ => h s⟩
        rwa [eq]
      · obtain ⟨s,hs⟩ := not_forall.mp h
        have eq : a = s.val := Finset.ext fun i => (hz i).symm.trans (label z hb s hs i)
        exact eq.symm ▸ s.property
    · have eq : a = ∅ := Finset.ext fun i => by
        simp only [Finset.notMem_empty,iff_false]
        exact fun hi => hb ((hz i).mpr hi).1
      rwa [eq]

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
    (q : C → EuclideanSpace ℝ (Fin r))
    (f : C → EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ)
    (sep : ∀ s t, s ≠ t → f s (q s) < f s (q t))
    (O : C → Set (EuclideanSpace ℝ (Fin r))) (op : ∀ s, IsOpen (O s))
    (mem : ∀ s, q s ∈ O s)
    (V : Fin n → Set (EuclideanSpace ℝ (Fin r)))
    (vc : ∀ i, IsClosed (V i) ∧ Convex ℝ (V i))
    (inside : ∀ s : C, ∀ z ∈ O s, ∀ i ∈ s.val, z ∈ V i)
    (old : ∀ z ∈ convexHull ℝ (range q), ∀ a : Finset (Fin n),
      (∀ i, z ∈ V i ↔ i ∈ a) → a ∈ C) : RealizableIn C r := by
  classical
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

  let f (s : C) := -innerSL ℝ (q s)
  have sep (s t : C) (ne : s ≠ t) : f s (q s) < f s (q t) := by
    have ht := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (inj.ne ne)))
    rw [norm_sub_sq_real,(hq s).1,(hq t).1] at ht
    change -⟪q s, q s⟫ < -⟪q s, q t⟫
    rw [real_inner_self_eq_norm_sq,(hq s).1]
    linarith
  refine patches he q f sep (fun s => W (b s))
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
  let f (s : C) := -innerSL ℝ (q s)
  have sep (s t : C) (ne : s ≠ t) : f s (q s) < f s (q t) := by
    have ht := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (inj.ne ne)))
    rw [norm_sub_sq_real,(hq s).1,(hq t).1] at ht
    change -⟪q s, q s⟫ < -⟪q s, q t⟫
    rw [real_inner_self_eq_norm_sq,(hq s).1]
    linarith
  refine patches he q f sep W op (fun s => (hq s).2) V reg ?_ ?_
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

lemma strictMiddle (n : ℕ) (hn : 5 ≤ n) : n < (n-1).choose ((n-1)/2) := by
  apply lt_of_lt_of_le _ (Nat.choose_le_middle 2 (n-1))
  rw [Nat.choose_two_right]
  have le : 2 * (n+1) ≤ (n-1) * (n-1-1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 5+k-1 = 4+k by omega,show 4+k-1 = 3+k by omega]
    nlinarith
  omega

/-- Split an exposed vertex into arbitrarily many nearby exposed vertices.
Each new outward normal strictly exposes the chosen old vertex and is
also a distinct unit vector. Use one common small displacement. -/
lemma splitVertices {I J : Type} [Finite I] [Finite J] (hr : 2 ≤ r)
    (p : I → EuclideanSpace ℝ (Fin r)) (b : J → I)
    (ex : ∀ i, ∃ f : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ, ∀ j, i ≠ j → f (p j) < f (p i))
    (W : I → Set (EuclideanSpace ℝ (Fin r))) (op : ∀ i, IsOpen (W i))
    (hp : ∀ i, p i ∈ W i) :
    ∃ (q : J → EuclideanSpace ℝ (Fin r)) (g : J → EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ),
      (∀ s t, s ≠ t → g s (q s) < g s (q t)) ∧ ∀ s, q s ∈ W (b s) := by
  classical
  let E := EuclideanSpace ℝ (Fin r)
  let D := fun i => ⋂ j, ⋂ (_ : i ≠ j), {u : E | ⟪u,p j⟫ < ⟪u,p i⟫}
  have dop (i) : IsOpen (D i) := isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)
  have unit (i) : ∃ u : E, ‖u‖ = 1 ∧ u ∈ D i := by
    obtain ⟨f,hf⟩ := ex i
    let v := (InnerProductSpace.toDual ℝ E).symm f
    have spec (x : E) : ⟪v,x⟫ = f x := InnerProductSpace.toDual_symm_apply
    by_cases zero : v = 0
    · let a : Fin r := ⟨0,by omega⟩
      refine ⟨EuclideanSpace.single a 1,by simp [E],mem_iInter₂.mpr fun j nej => ?_⟩
      have bad := hf j nej
      rw [← spec,← spec,zero,inner_zero_left,inner_zero_left] at bad
      exact (lt_irrefl _ bad).elim
    · refine ⟨NormedSpace.normalize v,NormedSpace.norm_normalize zero,mem_iInter₂.mpr fun j ne => ?_⟩
      change ⟪‖v‖⁻¹ • v,p j⟫ < ⟪‖v‖⁻¹ • v,p i⟫
      rw [real_inner_smul_left,real_inner_smul_left,spec,spec]
      exact mul_lt_mul_of_pos_left (hf j ne) (inv_pos.mpr (norm_pos_iff.mpr zero))
  have fresh (s : J) (A : Set E) (h : A.Finite) :
      ∃ u, (‖u‖ = 1 ∧ u ∈ D (b s)) ∧ u ∉ A := by
    obtain ⟨v,hv,hw⟩ := unit (b s)
    exact freshPoint hr (dop _) v hv hw A h
  obtain ⟨u,inj,hu⟩ := selectDistinct (fun s z => ‖z‖ = 1 ∧ z ∈ D (b s)) fresh
  let R := ⋂ s, {t : ℝ | p (b s) + t • u s ∈ W (b s)}
  have ro : IsOpen R := isOpen_iInter_of_finite fun s =>
    (op _).preimage (continuous_const.add (continuous_id.smul continuous_const))
  have mem : 0 ∈ R := mem_iInter.mpr fun s => by simp [hp]
  obtain ⟨a,ha,sub⟩ := Metric.isOpen_iff.mp ro 0 mem
  obtain ⟨t,ht,hta⟩ := exists_between ha
  have tr : t ∈ R := sub (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ht] using hta)
  refine ⟨fun s => p (b s) + t • u s,fun s => -innerSL ℝ (u s),?_,fun s => mem_iInter.mp tr s⟩
  intro s w ne
  have cmp : ⟪u s,p (b w)⟫ ≤ ⟪u s,p (b s)⟫ := by
    by_cases e : b s = b w
    · rw [e]
    · exact le_of_lt (show ⟪u s,p (b w)⟫ < ⟪u s,p (b s)⟫ from mem_iInter₂.mp (hu s).2 _ e)
  have sq := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (inj.ne ne)))
  rw [norm_sub_sq_real,(hu s).1,(hu w).1] at sq
  change -⟪u s,p (b s) + t • u s⟫ < -⟪u s,p (b w) + t • u w⟫
  rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,(hu s).1]
  exact neg_lt_neg (add_lt_add_of_le_of_lt cmp (mul_lt_mul_of_pos_left (by linarith) ht))

/-- Represent maximal words by intersections of tags. Each tag may
serve many words and need not itself belong to the code. A nonface is
excluded by a strict affine inequality on the hull. -/
lemma tagBound {C : Set (Finset (Fin n))} (he : ∅ ∈ C) (nf : Finset.univ ∉ C)
    (hr : 2 ≤ r) (T : Fin (r+1) → Finset (Fin n))
    (cover : ∀ M, Maximal (· ∈ C) M → ∀ i ∉ M, ∃ j, M ⊆ T j ∧ i ∉ T j)
    (safe : ∀ s : Finset (Fin n), (∃ M ∈ C, s ⊆ M) →
      (∀ i ∉ s, ∃ j, s ⊆ T j ∧ i ∉ T j) → s ∈ C) :
    RealizableIn C r := by
  classical
  let E := EuclideanSpace ℝ (Fin r)
  let F := {M : Finset (Fin n) // Maximal (· ∈ C) M}
  let S (M : F) := Finset.univ.filter fun j => M.val ⊆ T j
  let D (a : Finset (Fin n)) := Finset.univ.filter fun j => ¬ a ⊆ T j
  have smem (M : F) (j) : j ∈ S M ↔ M.val ⊆ T j := by simp [S]
  have dmem (a) (j) : j ∈ D a ↔ ¬ a ⊆ T j := by simp [D]
  have pos (M : F) : 0 < ((S M).card : ℝ) := by
    obtain ⟨i,hi⟩ : ∃ i, i ∉ M.val := by
      by_contra! all
      exact nf (Finset.eq_univ_of_forall all ▸ M.property.1)
    obtain ⟨j,hj,_⟩ := cover _ M.property i hi
    exact_mod_cast Finset.card_pos.mpr (show (S M).Nonempty from ⟨j,(smem _ _).mpr hj⟩)
  let P : Fin (r+1) → E →L[ℝ] ℝ :=
    Fin.cases (-(∑ i : Fin r, EuclideanSpace.proj i)) (fun i => EuclideanSpace.proj i)
  let a (j : Fin (r+1)) : ℝ := if j = 0 then 1 else 0
  let L (j : Fin (r+1)) (z : E) := P j z + a j
  let v (M : F) (j : Fin (r+1)) : ℝ := if j ∈ S M then ((S M).card : ℝ)⁻¹ else 0
  let p (M : F) : E := (EuclideanSpace.equiv (Fin r) ℝ).symm (fun i => v M i.succ)
  have val (M : F) (j) : L j (p M) = v M j := by
    induction j using Fin.cases with
    | zero =>
      have one : ∑ j, v M j = 1 := by
        simp [v,(pos M).ne']
      rw [Fin.sum_univ_succ] at one
      change -(∑ i : Fin r, EuclideanSpace.proj i) (p M) + 1 = v M 0
      rw [sum_apply]
      change -(∑ i : Fin r, v M i.succ) + 1 = _
      linarith
    | succ i =>
      unfold L a
      rw [if_neg (Fin.succ_ne_zero _),add_zero]
      simp only [P,Fin.cases_succ]
      rfl
  let U (s : Finset (Fin n)) := ∑ j ∈ D s, P j
  let b (s : Finset (Fin n)) := ∑ j ∈ D s, a j
  have mass (s) (z : E) : U s z + b s = ∑ j ∈ D s, L j z := by
    simp only [U,b,L,sum_apply,Finset.sum_add_distrib]
  let m : ℝ := (r : ℝ) + 1
  have mp : 0 < m := by unfold m; positivity
  let c := (m⁻¹ / 2) / m
  have cp : 0 < c := by unfold c; positivity
  have surplus (M : F) (s : Finset (Fin n)) (h : ¬ s ⊆ M.val) :
      m⁻¹ ≤ U s (p M) + b s := by
    obtain ⟨i,hi,im⟩ : ∃ i ∈ s, i ∉ M.val := by
      by_contra! sub
      exact h sub
    obtain ⟨j,mj,ij⟩ := cover _ M.property i im
    have jd : j ∈ D s := (dmem _ _).mpr fun sub => ij (sub hi)
    have upper : ((S M).card : ℝ) ≤ m := by
      unfold m
      exact_mod_cast (by simpa using (S M).card_le_univ : (S M).card ≤ r+1)
    rw [mass]
    calc
      _ ≤ ((S M).card : ℝ)⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le (pos M) upper
      _ = L j (p M) := by rw [val]; simp [v,(smem _ _).mpr mj]
      _ ≤ _ := Finset.single_le_sum (f := fun k => L k (p M)) (fun k _ => by rw [val]; unfold v; split <;> positivity) jd
  have ex (M : F) : ∃ f : E →L[ℝ] ℝ, ∀ N : F, M ≠ N → f (p N) < f (p M) := by
    refine ⟨-U M.val,fun N ne => ?_⟩
    have sub : ¬ M.val ⊆ N.val := fun h =>
      ne (Subtype.ext (Finset.Subset.antisymm h (M.property.2 N.property.1 h)))
    have zero : U M.val (p M) + b M.val = 0 := by
      rw [mass]
      exact Finset.sum_eq_zero fun j hj => by
        rw [val,show v M j = 0 from if_neg (fun h => (dmem _ _).mp hj ((smem _ _).mp h))]
    change -U M.val (p N) < -U M.val (p M)
    linarith [surplus N M.val sub,inv_pos.mpr mp]
  let face (s : Finset (Fin n)) := ∃ a ∈ C, s ⊆ a
  let G := ⋂ s, ⋂ (_ : ¬ face s), {z | m⁻¹/2 - b s < U s z}
  have gc : Convex ℝ G := convex_iInter fun s => convex_iInter fun _ =>
    convex_halfSpace_gt (U s).toLinearMap.isLinear _
  have go : IsOpen G := isOpen_iInter_of_finite fun s => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const (U s).continuous
  let V (i : Fin n) := ⋂ j, ⋂ (_ : i ∉ T j), {z | P j z ≤ c - a j}
  have reg (i) : IsClosed (V i) ∧ Convex ℝ (V i) :=
    ⟨isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le (P j).continuous continuous_const,
      convex_iInter fun j => convex_iInter fun _ => convex_halfSpace_le (P j).toLinearMap.isLinear _⟩
  let W (M : F) := G ∩ ⋂ j, ⋂ (_ : j ∉ S M), {z | P j z < c - a j}
  have op (M) : IsOpen (W M) := go.inter (isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (P j).continuous continuous_const)
  have hp (M) : p M ∈ W M := by
    refine ⟨mem_iInter₂.mpr fun s hs => ?_,mem_iInter₂.mpr fun j hj => ?_⟩
    · change m⁻¹/2 - b s < U s (p M)
      linarith [surplus M s (fun sub => hs ⟨_,M.property.1,sub⟩),inv_pos.mpr mp]
    · have eq := val M j
      unfold L v at eq
      rw [if_neg hj] at eq
      change P j (p M) < c - a j
      linarith
  have ext (s : C) : ∃ M : F, s.val ⊆ M.val := by
    obtain ⟨M,hm,hM⟩ := (Set.toFinite C).exists_le_maximal s.property
    exact ⟨⟨M,hM⟩,hm⟩
  choose l hl using ext
  obtain ⟨q,f,sep,hq⟩ := splitVertices hr p l ex W op hp
  refine patches he q f sep (fun s => W (l s)) (fun _ => op _) hq V reg ?_ ?_
  · intro s z hz i hi
    refine mem_iInter₂.mpr fun j hj => ?_
    exact le_of_lt (show P j z < c - a j from mem_iInter₂.mp hz.2 j
      (fun h => hj ((smem _ _).mp h (hl s hi))))
  · intro z hz s hs
    have inside : z ∈ G := convexHull_min (show range q ⊆ G by
      rintro _ ⟨w,rfl⟩; exact (hq w).1) gc hz
    apply safe
    · by_contra no
      have bad : m⁻¹/2 - b s < U s z := mem_iInter₂.mp inside s no
      have le : U s z + b s ≤ m⁻¹/2 := by
        rw [mass]
        calc
          _ ≤ ∑ _j ∈ D s, c := by
            apply Finset.sum_le_sum
            intro j hj
            obtain ⟨i,hi,hij⟩ : ∃ i ∈ s, i ∉ T j := by
              by_contra! h
              exact (dmem _ _).mp hj h
            exact le_sub_iff_add_le.mp (show P j z ≤ c - a j from
              mem_iInter₂.mp ((hs i).mpr hi) j hij)
          _ = ((D s).card : ℝ) * c := by simp
          _ ≤ m * c := by
            apply mul_le_mul_of_nonneg_right _ cp.le
            unfold m
            exact_mod_cast (by simpa using (D s).card_le_univ : (D s).card ≤ r+1)
          _ = m⁻¹ / 2 := by unfold c; field_simp
      linarith
    · intro i hi
      by_contra! bad
      apply hi
      refine (hs i).mp (mem_iInter₂.mpr fun j hj => ?_)
      obtain ⟨k,hk,kj⟩ : ∃ k ∈ s, k ∉ T j := by
        by_contra! all
        exact hj (bad j all)
      exact mem_iInter₂.mp ((hs k).mpr hk) j kj

-- Centered indicators suggested by @gearashi on the problem page.
lemma compactPlus {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} (hc : IsCompact A) (hv : Convex ℝ A) (hb : B.Finite) :
    IsCompact (convexHull ℝ (A ∪ B)) := by
  rcases A.eq_empty_or_nonempty with e|ha
  · rw [e,empty_union]
    exact hb.isCompact_convexHull ℝ
  rcases B.eq_empty_or_nonempty with e|hn
  · rwa [e,union_empty,convexHull_eq_self.mpr hv]
  rw [convexHull_union ha hn,convexHull_eq_self.mpr hv]
  let f (z : E × E × ℝ) := (1 - z.2.2) • z.1 + z.2.2 • z.2.1
  have cont : Continuous f := by unfold f; fun_prop
  have same : convexJoin ℝ A (convexHull ℝ B) =
      f '' (A ×ˢ (convexHull ℝ B ×ˢ Icc (0 : ℝ) 1)) := by
    ext z
    rw [mem_convexJoin]
    constructor
    · rintro ⟨x,hx,y,hy,h⟩
      rw [segment_eq_image] at h
      obtain ⟨t,ht,e⟩ := h
      exact ⟨(x,y,t),⟨hx,hy,ht⟩,e⟩
    · rintro ⟨⟨x,y,t⟩,⟨hx,hy,ht⟩,rfl⟩
      exact ⟨x,hx,y,hy,by rw [segment_eq_image]; exact ⟨t,ht,rfl⟩⟩
  rw [same]
  exact (hc.prod ((hb.isCompact_convexHull ℝ).prod isCompact_Icc)).image cont

/-- Add arbitrarily many words whose entire downward closures are allowed.
Use n−1 coordinates for score differences. At nonzero height all active
indices tie for the maximum. Any forbidden tie forces the old base. -/
lemma freeExtension {C B : Set (Finset (Fin (n+1)))} (he : ∅ ∈ B)
    (nf : Finset.univ ∉ C) (sub : B ⊆ C) (h : RealizableIn B d)
    (free : ∀ a ∈ C, a ∉ B → ∀ b ⊆ a, b ∈ C) : RealizableIn C (d+n) := by
  classical
  obtain ⟨U,hu,geo⟩ := compactModel he h
  let E := EuclideanSpace ℝ (Fin d)
  let G := EuclideanSpace ℝ (Fin n)
  let X := E × G
  let P : Fin (n+1) → G →ₗ[ℝ] ℝ := Fin.cases 0 (fun j => (EuclideanSpace.proj j).toLinearMap)
  let L (i : Fin (n+1)) := (P i).comp (LinearMap.snd ℝ E G)
  let v (s : Finset (Fin (n+1))) (j : Fin (n+1)) : ℝ := if j ∈ s then 1 else 0
  let q (s : Finset (Fin (n+1))) : X :=
    (0,(EuclideanSpace.equiv (Fin n) ℝ).symm (fun j => v s j.succ - v s 0))
  have score (s i) : L i (q s) = v s i - v s 0 := by
    induction i using Fin.cases with
    | zero => change (0 : ℝ) = _; rw [sub_self]
    | succ j => rfl
  let A (i) := U i ×ˢ ({0} : Set G)
  let R (i : Fin (n+1)) := q '' {s | s ∈ C ∧ s ∉ B ∧ i ∈ s}
  let V (i) := convexHull ℝ (A i ∪ R i)
  have cv (i) : Convex ℝ (A i) := (geo i).2.prod (convex_singleton _)
  have cc (i) : IsClosed (V i) :=
    (compactPlus ((geo i).1.prod isCompact_singleton) (cv i)
      (Set.Finite.image q (Set.toFinite _))).isClosed
  have height (i z) (hz : z ∈ A i) (j) : L j z = 0 := by
    change P j z.2 = 0
    rw [show z.2 = 0 from hz.2,map_zero]
  have control (i) (a : Finset (Fin (n+1))) (bad : a ∉ C) :
      V i ⊆ {z | (∀ j, L j z ≤ L i z) ∧ ((∀ j ∈ a, L j z = L i z) → z ∈ A i)} := by
    apply convexHull_min
    · rintro z (hz|⟨s,⟨sc,sb,si⟩,rfl⟩)
      · exact ⟨fun j => le_of_eq ((height i z hz j).trans (height i z hz i).symm),fun _ => hz⟩
      · refine ⟨fun j => ?_,fun ties => ?_⟩
        · rw [score,score]
          simp only [v,if_pos si]
          split <;> linarith
        · apply False.elim (bad (free s sc sb a ?_))
          intro j hj
          have e := ties j hj
          rw [score,score,sub_left_inj] at e
          by_contra no
          simp [v,si,no] at e
    · apply convex_iff_forall_pos.mpr
      rintro x ⟨tx,ax⟩ y ⟨ty,ay⟩ u w up wp sum
      have val (j) : L j (u • x + w • y) = u * L j x + w * L j y := by
        rw [map_add,map_smul,map_smul]; rfl
      refine ⟨fun j => ?_,fun ties => ?_⟩
      · rw [val,val]
        exact add_le_add (mul_le_mul_of_nonneg_left (tx j) up.le)
          (mul_le_mul_of_nonneg_left (ty j) wp.le)
      · apply cv i (ax ?_) (ay ?_) up.le wp.le sum
        · intro j hj
          have e := ties j hj
          rw [val,val] at e
          exact le_antisymm (tx j) (le_of_not_gt fun lt =>
            (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left lt up)
              (mul_le_mul_of_nonneg_left (ty j) wp.le)).ne e)
        · intro j hj
          have e := ties j hj
          rw [val,val] at e
          exact le_antisymm (ty j) (le_of_not_gt fun lt =>
            (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (tx j) up.le)
              (mul_lt_mul_of_pos_left lt wp)).ne e)
  have old (x : E) (i) : (x,(0 : G)) ∈ V i ↔ x ∈ U i := by
    constructor
    · intro hx
      have ties (j) (_ : j ∈ (Finset.univ : Finset (Fin (n+1)))) :
          L j (x,0) = L i (x,0) := by change P j 0 = P i 0; simp
      exact ((control i _ nf hx).2 ties).1
    · exact fun hx => subset_convexHull ℝ _ (Or.inl ⟨hx,rfl⟩)
  let e : EuclideanSpace ℝ (Fin (d+n)) ≃ₗ[ℝ] X :=
    LinearEquiv.ofFinrankEq _ _ (by simp [X,E,G,finrank_prod])
  refine ⟨fun i => e ⁻¹' V i,?_,fun i =>
    ⟨(cc i).preimage e.toLinearMap.continuous_of_finiteDimensional,
      (convex_convexHull ℝ _).linear_preimage e.toLinearMap⟩⟩
  intro a
  constructor
  · intro ha
    by_cases hb : a ∈ B
    · obtain ⟨x,hx⟩ := (hu a).mp hb
      exact ⟨e.symm (x,0),fun i => by rw [mem_preimage,e.apply_symm_apply,old,hx]⟩
    obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr
      (show a ≠ ∅ from fun eq => hb (eq ▸ he))
    refine ⟨e.symm (q a),fun i => ?_⟩
    rw [mem_preimage,e.apply_symm_apply]
    constructor
    · intro hi
      have le := (control i _ nf hi).1 j
      rw [score,score] at le
      by_contra no
      norm_num [v,no,hj] at le
    · exact fun hi => subset_convexHull ℝ _ (Or.inr ⟨a,⟨ha,hb,hi⟩,rfl⟩)
  · rintro ⟨x,hx⟩
    let z := e x
    change ∀ i, z ∈ V i ↔ i ∈ a at hx
    by_contra bad
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr
      (show a ≠ ∅ from fun eq => bad (eq ▸ sub he))
    have ties (j) (hj : j ∈ a) : L j z = L i z :=
      le_antisymm ((control i a bad ((hx i).mpr hi)).1 j)
        ((control j a bad ((hx j).mpr hj)).1 i)
    have z0 : z.2 = 0 := ((control i a bad ((hx i).mpr hi)).2 ties).2
    have eq : (z.1,(0 : G)) = z := Prod.ext rfl z0.symm
    exact bad (sub ((hu a).mpr ⟨z.1,fun j => by rw [← old,eq,hx]⟩))

/-- Select the maximal words that have a missing subset and pad the
selection by one maximal word when it would otherwise be empty. The
other maximal words and their subsets can all be attached at once. -/
lemma fewCritical {C : Set (Finset (Fin (n+1)))} (he : ∅ ∈ C) (nf : Finset.univ ∉ C)
    (hi : ∀ s : Finset (Fin (n+1)), s ≠ Finset.univ →
      (∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) → s ∈ C)
    (H : Finset (Finset (Fin (n+1)))) (hne : H.Nonempty)
    (hm : ∀ M ∈ H, Maximal (· ∈ C) M)
    (rest : ∀ M, Maximal (· ∈ C) M → M ∉ H → ∀ a ⊆ M, a ∈ C)
    (hd : 2 ≤ d) (card : H.card ≤ d+1) : RealizableIn C (d+n) := by
  let B := {s ∈ C | ∃ M ∈ H, s ⊆ M}
  have sub : B ⊆ C := fun _ hb => hb.1
  obtain ⟨M,hM⟩ := hne
  have be : ∅ ∈ B := ⟨he,M,hM,Finset.empty_subset _⟩
  have mem (N) (hn : N ∈ H) : N ∈ B := ⟨(hm N hn).1,N,hn,Finset.Subset.refl _⟩
  have spec (N) : N ∈ H ↔ Maximal (· ∈ B) N := by
    constructor
    · intro hn
      exact ⟨mem N hn,fun _ hb le => (hm N hn).2 (sub hb) le⟩
    · intro hn
      obtain ⟨T,ht,nt⟩ := hn.1.2
      rwa [Finset.Subset.antisymm nt (hn.2 (mem T ht) nt)]
  have complete (s : Finset (Fin (n+1))) (ne : s ≠ Finset.univ)
      (omitOne : ∀ i ∉ s, ∃ N, Maximal (· ∈ B) N ∧ s ⊆ N ∧ i ∉ N) : s ∈ B := by
    obtain ⟨j,hj⟩ : ∃ j, j ∉ s := by
      by_contra! all; exact ne (Finset.eq_univ_of_forall all)
    obtain ⟨N,hN,sn,_⟩ := omitOne j hj
    refine ⟨hi s ne ?_,N,(spec _).mpr hN,sn⟩
    intro i hh
    obtain ⟨T,ht,st,it⟩ := omitOne i hh
    exact ⟨T,hm _ ((spec T).mpr ht),st,it⟩
  have base := maxBound be (fun h => nf (sub h)) H spec complete hd card
  apply freeExtension be nf sub base
  intro a ha notB t ta
  obtain ⟨N,an,hN⟩ := (Set.toFinite C).exists_le_maximal ha
  exact rest N hN (fun h => notB ⟨ha,N,h,an⟩) t (Finset.Subset.trans ta an)

variable {e k : ℕ}

/-- Given a field, cone it to zero in one more dimension. Even an empty
field contributes the apex. The positive horizontal slices are scaled copies. -/
lemma oneCone {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsCompact U) (cv : Convex ℝ U) :
    ∃ V : Set (E × ℝ), IsCompact V ∧ Convex ℝ V ∧ (0 : E × ℝ) ∈ V ∧
      ∀ z : E × ℝ, z ≠ 0 →
        (z ∈ V ↔ (0 < z.2 ∧ z.2 ≤ 1) ∧ z.2⁻¹ • z.1 ∈ U) := by
  let B := U ×ˢ ({1} : Set ℝ)
  let V := convexHull ℝ (insert (0 : E × ℝ) B)
  let F : ℝ × (E × ℝ) → E × ℝ := fun w => w.1 • w.2
  have spec (z : E × ℝ) :
      z ∈ V ↔ z = 0 ∨ ∃ t ∈ Icc (0 : ℝ) 1, ∃ b ∈ B, t • b = z := by
    constructor
    · intro hz
      rcases B.eq_empty_or_nonempty with hb | hb
      · simp [V, hb] at hz
        exact Or.inl hz
      have hbc : Convex ℝ B := cv.prod (convex_singleton _)
      rw [show V = _ from convexHull_insert (𝕜 := ℝ) (x := (0 : E × ℝ)) hb,
        hbc.convexHull_eq, mem_convexJoin] at hz
      obtain ⟨a, ha, b, h, hz⟩ := hz
      rw [mem_singleton_iff] at ha
      subst a
      rw [segment_eq_image] at hz
      obtain ⟨t, ht, hz⟩ := hz
      exact Or.inr ⟨t, ht, b, h, by simpa using hz⟩
    · rintro (rfl|⟨t, ht, b, hb, rfl⟩)
      · exact subset_convexHull ℝ _ (mem_insert _ _)
      · apply segment_subset_convexHull (x := (0 : E × ℝ)) (y := b)
          (mem_insert _ _) (mem_insert_of_mem _ hb)
        rw [segment_eq_image]
        exact ⟨t, ht, by simp⟩
  have hc : IsCompact V := by
    have eq : V = insert 0 (F '' ((Icc (0 : ℝ) 1) ×ˢ B)) := by
      ext z
      rw [spec, mem_insert_iff]
      apply or_congr_right
      constructor
      · rintro ⟨t, ht, b, hb, rfl⟩
        exact ⟨(t,b), ⟨ht,hb⟩, rfl⟩
      · rintro ⟨⟨t,b⟩, h, rfl⟩
        exact ⟨t,h.1,b,h.2,rfl⟩
    rw [eq]
    exact ((isCompact_Icc.prod (hU.prod isCompact_singleton)).image
      (show Continuous F from continuous_fst.smul continuous_snd)).insert _
  refine ⟨V, hc, convex_convexHull ℝ _, (spec _).mpr (.inl rfl), ?_⟩
  rintro ⟨x,r⟩ hn
  rw [spec, or_iff_right hn]
  constructor
  · rintro ⟨t, ht, ⟨y,s⟩, ⟨hy,hs⟩, eq⟩
    change s = 1 at hs
    subst s
    change (t • y, t * 1) = (x,r) at eq
    rw [mul_one, Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hn (by simp)
    exact ⟨⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩, by
      change t⁻¹ • t • y ∈ U
      rwa [inv_smul_smul₀ ht0]⟩
  · rintro ⟨⟨hp,hl⟩,hu⟩
    change 0 < r at hp
    refine ⟨r, ⟨hp.le,hl⟩, (r⁻¹ • x,1), ⟨hu,rfl⟩, ?_⟩
    change (r • r⁻¹ • x, r * 1) = (x,r)
    rw [smul_inv_smul₀ hp.ne', mul_one]

lemma coneFields {A : Set (Finset (Fin n))} (he : ∅ ∈ A) (h : RealizableIn A d) :
    ∃ U : Fin n → Set (EuclideanSpace ℝ (Fin d) × ℝ),
    (∀ i, IsClosed (U i) ∧ Convex ℝ (U i) ∧ 0 ∈ U i) ∧
    (∀ a ∈ A, ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ x, ∀ i, (x,t) ∈ U i ↔ i ∈ a) ∧
    (∀ z, z ≠ 0 → ∃ a ∈ A, ∀ i, z ∈ U i ↔ i ∈ a) := by
  obtain ⟨V,hv,g⟩ := compactModel he h
  choose U hc cg ho sl using fun i => oneCone (g i).1 (g i).2
  refine ⟨U,fun i => ⟨(hc i).isClosed,cg i,ho i⟩,?_,?_⟩
  · intro a ha t ht lt
    obtain ⟨x,hx⟩ := (hv a).mp ha
    refine ⟨t • x, fun i => ?_⟩
    have ne : (t • x,t) ≠ 0 := fun e => ht.ne' (congrArg Prod.snd e)
    rw [sl i _ ne,and_iff_right (show 0 < t ∧ t ≤ 1 from ⟨ht,lt⟩)]
    change t⁻¹ • t • x ∈ V i ↔ _
    rw [inv_smul_smul₀ ht.ne',hx]
  · intro z hz
    by_cases p : 0 < z.2 ∧ z.2 ≤ 1
    · obtain ⟨a,ha⟩ := pattern V (z.2⁻¹ • z.1)
      refine ⟨a,(hv a).mpr ⟨_,ha⟩,fun i => ?_⟩
      rw [sl i z hz,and_iff_right p,ha]
    · refine ⟨∅,he,fun i => ?_⟩
      rw [sl i z hz]
      simp [p]

/-- Separate heights zero and one support the two original codes.
A pattern in between is the intersection of one pattern of each. -/
theorem exactJoin {C A B : Set (Finset (Fin n))} (ha : ∅ ∈ A) (hb : ∅ ∈ B)
    (hA : RealizableIn A d) (hB : RealizableIn B e)
    (ac : A ⊆ C) (bc : B ⊆ C) (meet : ∀ s ∈ A, ∀ t ∈ B, s ∩ t ∈ C)
    (cover : ∀ s ∈ C, s ∈ A ∨ s ∈ B ∨ ∃ a ∈ A, ∃ b ∈ B, s = a ∩ b) :
    RealizableIn C (d + e + 1) := by
  obtain ⟨U,gu,baseU,awayU⟩ := coneFields ha hA
  obtain ⟨V,gv,baseV,awayV⟩ := coneFields hb hB
  let E := EuclideanSpace ℝ (Fin d)
  let G := EuclideanSpace ℝ (Fin e)
  let X := E × G × ℝ
  let L : X →ₗ[ℝ] E × ℝ := (LinearMap.fst ℝ E (G × ℝ)).prod
    (-((LinearMap.snd ℝ G ℝ).comp (LinearMap.snd ℝ E (G × ℝ))))
  let P (z : X) := L z + ((0,1) : E × ℝ)
  let Q : X →ₗ[ℝ] G × ℝ := LinearMap.snd ℝ E (G × ℝ)
  let W (i : Fin n) := (P ⁻¹' U i) ∩ (Q ⁻¹' V i)
  have geo (i) : IsClosed (W i) ∧ Convex ℝ (W i) :=
    ⟨((gu i).1.preimage (L.continuous_of_finiteDimensional.add continuous_const)).inter
      ((gv i).1.preimage Q.continuous_of_finiteDimensional),
     (((gu i).2.1.translate_preimage_left ((0,1) : E × ℝ)).linear_preimage L).inter
      ((gv i).2.1.linear_preimage Q)⟩
  let f : EuclideanSpace ℝ (Fin (d+e+1)) ≃ₗ[ℝ] X :=
    LinearEquiv.ofFinrankEq _ _ (by simp [X,E,G,finrank_prod,add_assoc])
  refine ⟨fun i => f ⁻¹' W i, ?_, fun i =>
    ⟨(geo i).1.preimage f.toLinearMap.continuous_of_finiteDimensional,
     (geo i).2.linear_preimage f.toLinearMap⟩⟩
  have eq (z : X) : P z = (z.1, -z.2.2 + 1) := by
    change (z.1,-z.2.2) + ((0,1) : E × ℝ) = _
    simp
  intro s
  constructor
  · intro hs
    rcases cover s hs with sa|sb|⟨a,sa,b,sb,rfl⟩
    · obtain ⟨x,hx⟩ := baseU s sa 1 zero_lt_one le_rfl
      obtain ⟨z,hz⟩ := f.surjective (x,0)
      refine ⟨z,fun i => ?_⟩
      change (P (f z) ∈ U i ∧ Q (f z) ∈ V i) ↔ _
      rw [hz,eq]
      change ((x,-(0:ℝ) + 1) ∈ U i ∧ 0 ∈ V i) ↔ _
      rw [neg_zero,zero_add,and_iff_left (gv i).2.2,hx]
    · obtain ⟨y,hy⟩ := baseV s sb 1 zero_lt_one le_rfl
      obtain ⟨z,hz⟩ := f.surjective (0,y,1)
      refine ⟨z,fun i => ?_⟩
      change (P (f z) ∈ U i ∧ Q (f z) ∈ V i) ↔ _
      rw [hz,eq]
      change ((0,-(1:ℝ) + 1) ∈ U i ∧ (y,1) ∈ V i) ↔ _
      rw [neg_add_cancel]
      exact (and_iff_right (gu i).2.2).trans (hy i)
    · obtain ⟨x,hx⟩ := baseU a sa (1/2) (by norm_num) (by norm_num)
      obtain ⟨y,hy⟩ := baseV b sb (1/2) (by norm_num) (by norm_num)
      obtain ⟨z,hz⟩ := f.surjective (x,y,1/2)
      refine ⟨z,fun i => ?_⟩
      change (P (f z) ∈ U i ∧ Q (f z) ∈ V i) ↔ _
      rw [hz,eq]
      change ((x,-(1/2:ℝ) + 1) ∈ U i ∧ (y,1/2) ∈ V i) ↔ _
      rw [show -(1/2:ℝ)+1 = 1/2 by norm_num,hx,hy,Finset.mem_inter]
  · rintro ⟨x,hx⟩
    let z := f x
    have hz (i) : (P z ∈ U i ∧ Q z ∈ V i) ↔ i ∈ s := hx i
    by_cases p : P z = 0
    · have q : Q z ≠ 0 := by
        intro h
        have h0 : z.2.2 = 0 := congrArg Prod.snd h
        rw [eq,h0,neg_zero,zero_add] at p
        exact one_ne_zero (congrArg Prod.snd p)
      obtain ⟨t,ht,et⟩ := awayV _ q
      have es : s = t := Finset.ext fun i => by
        rw [← hz, p, and_iff_right (gu i).2.2, et]
      exact bc (es.symm ▸ ht)
    obtain ⟨a,sa,ea⟩ := awayU _ p
    by_cases q : Q z = 0
    · have es : s = a := Finset.ext fun i => by
        rw [← hz,q,and_iff_left (gv i).2.2,ea]
      exact ac (es.symm ▸ sa)
    obtain ⟨t,ht,et⟩ := awayV _ q
    have es : s = a ∩ t := Finset.ext fun i => by rw [← hz,ea,et,Finset.mem_inter]
    exact es.symm ▸ meet a sa t ht

theorem join {A B : Set (Finset (Fin n))} (ha : ∅ ∈ A) (hb : ∅ ∈ B)
    (hA : RealizableIn A d) (hB : RealizableIn B e)
    (meet : ∀ s ∈ A, ∀ t ∈ B, s ∩ t ∈ A ∪ B) : RealizableIn (A ∪ B) (d + e + 1) := by
  apply exactJoin ha hb hA hB (fun _ h => Or.inl h) (fun _ h => Or.inr h) meet
  rintro s (h|h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- Place chosen representatives on a unit sphere and pull back all
fields to its closed ball. All unselected patterns on the ball are legal. -/
lemma selectModel {C : Set (Finset (Fin n))} (he : ∅ ∈ C) (h : RealizableIn C d)
    (S : Set (Finset (Fin n))) (sub : S ⊆ C) (hr : 2 ≤ r) (size : Nat.card S ≤ r + 1) :
    ∃ A : Set (Finset (Fin n)), ∅ ∈ A ∧ S ⊆ A ∧ A ⊆ C ∧ RealizableIn A r := by
  classical
  obtain ⟨U,hU,geo⟩ := h
  choose p hp using fun a : S => (hU a.val).mp (sub a.property)
  rw [Nat.card_eq_fintype_card] at size
  obtain ⟨L,hl⟩ := interpolate hr size p
  let E := EuclideanSpace ℝ (Fin r)
  let K := closedBall (0 : E) 1
  let V := fun i => K ∩ (L ⁻¹' U i)
  let A := {a : Finset (Fin n) | ∃ x, ∀ i, x ∈ V i ↔ i ∈ a}
  refine ⟨A,?_,?_,?_,V,fun _ => Iff.rfl,fun i =>
    ⟨isClosed_closedBall.inter ((geo i).1.preimage L.continuous_of_finiteDimensional),
     (convex_closedBall _ _).inter ((geo i).2.affine_preimage L)⟩⟩
  · let x : E := (2 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ 1
    have bad : x ∉ K := by
      simp [K,E,x,mem_closedBall,norm_smul]
    exact ⟨x,fun i => iff_of_false (fun h => bad h.1) (Finset.notMem_empty _)⟩
  · intro a ha
    obtain ⟨x,hx,hL⟩ := hl ⟨a,ha⟩
    have ok : x ∈ K := by simpa [K,mem_closedBall] using hx.le
    refine ⟨x,fun i => ?_⟩
    change (x ∈ K ∧ L x ∈ U i) ↔ _
    rw [and_iff_right ok,hL]
    exact hp ⟨a,ha⟩ i
  · rintro a ⟨x,hx⟩
    by_cases inside : x ∈ K
    · refine (hU a).mpr ⟨L x,fun i => ?_⟩
      exact (and_iff_right inside).symm.trans (hx i)
    · have eq : a = ∅ :=
        Finset.eq_empty_of_forall_notMem fun i hi => inside ((hx i).mpr hi).1
      rwa [eq]

/-- A small witness list suffices if every realizable subcode containing
it still sees all the words outside a compatible second model. -/
theorem seedJoin {C : Set (Finset (Fin n))} (he : ∅ ∈ C) (h : RealizableIn C d)
    {S B : Set (Finset (Fin n))} (sub : S ⊆ C) (hr : 2 ≤ r) (size : Nat.card S ≤ r+1)
    (be : ∅ ∈ B) (bc : B ⊆ C) (bmodel : RealizableIn B e)
    (safe : ∀ s ∈ C, ∀ t ∈ B, s ∩ t ∈ C)
    (force : ∀ A : Set (Finset (Fin n)), ∅ ∈ A → S ⊆ A → A ⊆ C → RealizableIn A r →
       ∀ a ∈ C, a ∉ B → a ∈ A) :
    RealizableIn C (r+e+1) := by
  obtain ⟨A,ae,sa,ac,am⟩ := selectModel he h S sub hr size
  have eq : A ∪ B = C := by
    refine Set.Subset.antisymm (union_subset ac bc) ?_
    intro a ha
    by_cases hb : a ∈ B
    · exact Or.inr hb
    · exact Or.inl (force A ae sa ac am a ha hb)
  have good : ∀ s ∈ A, ∀ t ∈ B, s ∩ t ∈ A ∪ B := by
    intro s hs t ht
    rw [eq]
    exact safe s (ac hs) t ht
  rw [← eq]
  exact join ae be am bmodel good

/-- Only the words that participate in a missing intersection need to be
forced on the section. Their complement is automatically intersection-closed. -/
theorem interactionBound {C : Set (Finset (Fin n))} (hn : 2 ≤ n)
    (he : ∅ ∈ C) (h : RealizableIn C d)
    {S : Set (Finset (Fin n))} (sub : S ⊆ C) (hr : 2 ≤ r) (size : Nat.card S ≤ r+1)
    (force : ∀ A : Set (Finset (Fin n)), ∅ ∈ A → S ⊆ A → A ⊆ C → RealizableIn A r →
       ∀ a ∈ C, (∃ b ∈ C, a ∩ b ∉ C) → a ∈ A) :
    RealizableIn C (r+n) := by
  cases n with
  | zero => omega
  | succ m =>
    let B := {a ∈ C | ∀ b ∈ C, a ∩ b ∈ C}
    have meet : ∀ s ∈ B, ∀ t ∈ B, s ∩ t ∈ B := by
      intro s hs t ht
      refine ⟨hs.2 _ ht.1, fun b hb => ?_⟩
      rw [Finset.inter_assoc]
      exact hs.2 _ (ht.2 _ hb)
    have be : ∅ ∈ B := ⟨he,fun b _ => by simpa using he⟩
    rw [← Nat.add_assoc]
    apply seedJoin he h sub hr size be (fun _ hb => hb.1) (meetBound m (by omega) B be meet)
    · intro s hs t ht
      rw [Finset.inter_comm]
      exact ht.2 s hs
    · intro A ae sa ac am a ha hb
      apply force A ae sa ac am a ha
      by_contra! none
      exact hb ⟨ha,none⟩

theorem countBound {C : Set (Finset (Fin n))} (hn : 2 ≤ n)
    (he : ∅ ∈ C) (h : RealizableIn C d) (hr : 2 ≤ r)
    (size : Nat.card {a // a ∈ C ∧ ∃ b ∈ C, a ∩ b ∉ C} ≤ r+1) :
    RealizableIn C (r+n) := by
  let S := {a ∈ C | ∃ b ∈ C, a ∩ b ∉ C}
  exact interactionBound hn he h (S := S) (fun _ ha => ha.1) hr size
    (fun _ _ sa _ _ _ ha bad => sa ⟨ha,bad⟩)

open scoped Classical

lemma cancel (H : Finset (Finset (Fin n))) (i : Fin n)
    (down : ∀ t ∈ H, t.erase i ∈ H) (up : ∀ t ∈ H, insert i t ∈ H) :
    ∑ t ∈ H, (-1 : ℤ)^t.card = 0 := by
  let flip (t : Finset (Fin n)) := if i ∈ t then t.erase i else insert i t
  refine Finset.sum_involution (fun t _ => flip t) ?_ ?_ ?_ ?_
  · intro t _
    unfold flip
    by_cases h : i ∈ t
    · rw [if_pos h,← Finset.card_erase_add_one h,pow_succ]
      ring
    · rw [if_neg h,Finset.card_insert_of_notMem h,pow_succ]
      ring
  · intro t _ _ eq
    by_cases h : i ∈ t
    · have bad : i ∉ flip t := by simp [flip,h]
      exact bad (eq.symm ▸ h)
    · have bad : i ∈ flip t := by simp [flip,h]
      exact h (eq ▸ bad)
  · intro t ht
    unfold flip
    split
    · exact down _ ht
    · exact up _ ht
  · intro t _
    by_cases h : i ∈ t
    · simp [flip,h,Finset.insert_erase h]
    · simp [flip,h,Finset.erase_insert h]

section Geometry
variable {E : Type}
variable (U : Fin n → Set E) (s : Finset (Fin n))

lemma mem_hits {P : Set E} {t : Finset (Fin n)} :
    t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j) ↔ s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j := by
  classical
  simp

lemma mono_hits {P Q : Set E} (pq : P ⊆ Q) : (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j) ⊆ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ Q, ∀ j ∈ t, x ∈ U j) := by
  intro t ht
  obtain ⟨st,x,hx,h⟩ := (mem_hits U s).mp ht
  exact (mem_hits U s).mpr ⟨st,x,pq hx,h⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Count intersections on the two sides of a hyperplane. Any convex
intersection seen on both closed sides is seen on the section. -/
lemma splitSum (g : ∀ i, Convex ℝ (U i)) (P : Set E) (hp : Convex ℝ P)
    (f : E →L[ℝ] ℝ) (z : ℝ) :
    (∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card) +
    (∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (P ∩ {x | f x = z}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card) =
    (∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (P ∩ {x | f x ≤ z}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card) +
    (∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (P ∩ {x | z ≤ f x}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card) := by
  let L := P ∩ {x | f x ≤ z}
  let R := P ∩ {x | z ≤ f x}
  let Q := P ∩ {x | f x = z}
  have un : (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j) = (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ L, ∀ j ∈ t, x ∈ U j) ∪ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ R, ∀ j ∈ t, x ∈ U j) := by
    apply Finset.Subset.antisymm _ (Finset.union_subset
      (mono_hits U s inter_subset_left) (mono_hits U s inter_subset_left))
    intro t ht
    obtain ⟨st,x,hx,h⟩ := (mem_hits U s).mp ht
    apply Finset.mem_union.mpr
    rcases le_total (f x) z with low|high
    · exact Or.inl ((mem_hits U s).mpr ⟨st,x,⟨hx,low⟩,h⟩)
    · exact Or.inr ((mem_hits U s).mpr ⟨st,x,⟨hx,high⟩,h⟩)
  have both : (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ Q, ∀ j ∈ t, x ∈ U j) = (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ L, ∀ j ∈ t, x ∈ U j) ∩ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ R, ∀ j ∈ t, x ∈ U j) := by
    apply Finset.Subset.antisymm
    · intro t ht
      obtain ⟨st,x,⟨hx,he⟩,h⟩ := (mem_hits U s).mp ht
      change f x = z at he
      exact Finset.mem_inter.mpr ⟨(mem_hits U s).mpr ⟨st,x,⟨hx,he.le⟩,h⟩,
        (mem_hits U s).mpr ⟨st,x,⟨hx,he.ge⟩,h⟩⟩
    · intro t ht
      obtain ⟨hl,hr⟩ := Finset.mem_inter.mp ht
      obtain ⟨st,x,⟨hx,lo⟩,ux⟩ := (mem_hits U s).mp hl
      obtain ⟨_,y,⟨hy,hi⟩,uy⟩ := (mem_hits U s).mp hr
      obtain ⟨w,hw,eq⟩ := (convex_segment x y).isPreconnected.intermediate_value
        (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
        f.continuous.continuousOn (show z ∈ Icc (f x) (f y) from ⟨lo,hi⟩)
      exact (mem_hits U s).mpr ⟨st,w,⟨hp.segment_subset hx hy hw,eq⟩,
        fun j hj => (g j).segment_subset (ux _ hj) (uy _ hj) hw⟩
  rw [un,show (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (P ∩ {x | f x = z}), ∀ j ∈ t, x ∈ U j) = _ from both]
  exact Finset.sum_union_inter

/-- An alternating sum with all compatible indices vanishes when the
sets indexed outside s cover P. Induct on the set of intersections. -/
theorem coverSum (g : ∀ i, IsClosed (U i) ∧ Convex ℝ (U i))
    (P : Set E) (pc : IsCompact P) (pv : Convex ℝ P)
    (incl : ∀ x ∈ P, ∀ i ∈ s, x ∈ U i) (cov : ∀ x ∈ P, ∃ i ∉ s, x ∈ U i) :
    ∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card = 0 := by
  classical
  suffices main : ∀ k : ℕ, ∀ D : Set E, ((Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j)).card ≤ k → D ⊆ P →
      IsCompact D → Convex ℝ D → ∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card = 0 from
    main _ P le_rfl (Set.Subset.refl _) pc pv
  intro k
  induction k with
  | zero =>
    intro D num _ _ _
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero num),Finset.sum_empty]
  | succ k ih =>
    intro D num dp dc dv
    rcases D.eq_empty_or_nonempty with rfl|⟨x,dx⟩
    · simp
    obtain ⟨i,is',xi⟩ := cov x (dp dx)
    have down (t) (ht : t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j)) : t.erase i ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j) := by
      obtain ⟨st,y,hy,h⟩ := (mem_hits U s).mp ht
      exact (mem_hits U s).mpr ⟨Finset.subset_erase.mpr ⟨st,is'⟩,y,hy,
        fun j hj => h j (Finset.mem_of_mem_erase hj)⟩
    by_cases up : ∀ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j), insert i t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j)
    · exact cancel _ i down up
    push Not at up
    obtain ⟨t,ht,miss⟩ := up
    obtain ⟨st,y,dy,uy⟩ := (mem_hits U s).mp ht
    let A := D ∩ ⋂ j ∈ t, U j
    have dis : Disjoint A (U i) := by
      apply Set.disjoint_left.mpr
      rintro w ⟨dw,uw⟩ wi
      apply miss
      refine (mem_hits U s).mpr ⟨st.trans (Finset.subset_insert _ _),w,dw,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact wi
      · exact mem_iInter₂.mp uw _ hj
    have ac : IsCompact A := dc.inter_right
      (isClosed_iInter fun j => isClosed_iInter fun _ => (g j).1)
    have av : Convex ℝ A := dv.inter (convex_iInter fun j => convex_iInter fun _ => (g j).2)
    obtain ⟨f,z,z',lo,lt,hi⟩ := geometric_hahn_banach_compact_closed av ac (g i).2 (g i).1 dis
    let L := D ∩ {w | f w ≤ z}
    let R := D ∩ {w | z ≤ f w}
    let Q := D ∩ {w | f w = z}
    have gone : insert i s ∉ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ L, ∀ j ∈ t, x ∈ U j) := by
      intro h
      obtain ⟨_,w,⟨_,wl⟩,ww⟩ := (mem_hits U s).mp h
      exact (lt.trans (hi w (ww i (Finset.mem_insert_self _ _)))).not_ge wl
    have gone' : t ∉ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ R, ∀ j ∈ t, x ∈ U j) := by
      intro h
      obtain ⟨_,w,⟨dw,wr⟩,ww⟩ := (mem_hits U s).mp h
      exact (lo w ⟨dw,mem_iInter₂.mpr ww⟩).not_ge wr
    have seen : insert i s ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j) := by
      refine (mem_hits U s).mpr ⟨Finset.subset_insert _ _,x,dx,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact xi
      · exact incl x (dp dx) j hj
    have lesser {W : Set E} (wd : W ⊆ D) {a} (da : a ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j))
        (wa : a ∉ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ W, ∀ j ∈ t, x ∈ U j)) : ((Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ W, ∀ j ∈ t, x ∈ U j)).card ≤ k := by
      have hlt := Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset (mono_hits U s wd)).mpr ⟨a,da,wa⟩)
      omega
    have lm := lesser (W := L) inter_subset_left seen gone
    have rm := lesser (W := R) inter_subset_left ht gone'
    have ql : Q ⊆ L := fun _ h => ⟨h.1,le_of_eq h.2⟩
    have qm := le_trans (Finset.card_le_card (mono_hits U s ql)) lm
    have sl := ih L lm (inter_subset_left.trans dp)
      (dc.inter_right (isClosed_le f.continuous continuous_const))
      (dv.inter (convex_halfSpace_le f.toLinearMap.isLinear _))
    have sr := ih R rm (inter_subset_left.trans dp)
      (dc.inter_right (isClosed_le continuous_const f.continuous))
      (dv.inter (convex_halfSpace_ge f.toLinearMap.isLinear _))
    have sq := ih Q qm (inter_subset_left.trans dp)
      (dc.inter_right (isClosed_eq f.continuous continuous_const))
      (dv.inter (convex_hyperplane f.toLinearMap.isLinear _))
    have sp := splitSum U s (fun i => (g i).2) D dv f z
    rw [show ∑ a ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (D ∩ {w | f w = z}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^a.card = 0 from sq,
      show ∑ a ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (D ∩ {w | f w ≤ z}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^a.card = 0 from sl,
      show ∑ a ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (D ∩ {w | z ≤ f w}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^a.card = 0 from sr,
      add_zero,add_zero] at sp
    exact sp
end Geometry

lemma mem_cofaces {C : Set (Finset (Fin n))} {s t : Finset (Fin n)} :
    t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) ↔ s ⊆ t ∧ ∃ a ∈ C, t ⊆ a := by
  classical
  simp

/-- A missing label forces the alternating sum on all its cofaces
(including the face itself, if present) to vanish. -/
theorem missing {C : Set (Finset (Fin n))} (he : ∅ ∈ C) (h : RealizableIn C d)
    {s : Finset (Fin n)} (miss : s ∉ C) :
    ∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a), (-1 : ℤ)^t.card = 0 := by
  obtain ⟨U,hu,g⟩ := compactModel he h
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (show s ≠ ∅ from fun e => miss (e ▸ he))
  let P := ⋂ j ∈ s, U j
  have pc : IsCompact P :=
    (g i).1.of_isClosed_subset (isClosed_iInter fun j => isClosed_iInter fun _ => (g j).1.isClosed)
      (fun _ hx => mem_iInter₂.mp hx i hi)
  have pv : Convex ℝ P := convex_iInter fun j => convex_iInter fun _ => (g j).2
  have cover (x) (hx : x ∈ P) : ∃ j ∉ s, x ∈ U j := by
    by_contra! out
    exact miss ((hu s).mpr ⟨x,fun j => ⟨fun h => Classical.byContradiction fun hj => out j hj h,
      fun h => mem_iInter₂.mp hx j h⟩⟩)
  have eq : (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) = (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j) := by
    ext t
    rw [mem_cofaces,mem_hits]
    constructor
    · rintro ⟨st,a,ha,ta⟩
      obtain ⟨x,hx⟩ := (hu a).mp ha
      exact ⟨st,x,mem_iInter₂.mpr fun j hj => (hx j).mpr (ta (st hj)),
        fun j hj => (hx j).mpr (ta hj)⟩
    · rintro ⟨st,x,_,hx⟩
      obtain ⟨a,ha⟩ := pattern U x
      exact ⟨st,a,(hu a).mpr ⟨x,ha⟩,fun j hj => (ha j).mp (hx _ hj)⟩
  rw [eq]
  exact coverSum U s (fun j => ⟨(g j).1.isClosed,(g j).2⟩) P pc pv
    (fun _ hx => mem_iInter₂.mp hx) cover

/-- A realizable subcode may lose cofaces, but any loss above a
missing label has zero total signed count. -/
theorem balance {C D : Set (Finset (Fin n))} (de : ∅ ∈ D) (dc : D ⊆ C)
    (h : RealizableIn C d) (r : RealizableIn D e)
    {s : Finset (Fin n)} (miss : s ∉ C) :
    ∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) \ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ D, t ⊆ a), (-1 : ℤ)^t.card = 0 := by
  have sub : (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ D, t ⊆ a) ⊆ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) := by
    intro t ht
    obtain ⟨st,a,ha,ta⟩ := mem_cofaces.mp ht
    exact mem_cofaces.mpr ⟨st,a,dc ha,ta⟩
  have eq := Finset.sum_sdiff (f := fun t => (-1 : ℤ)^t.card) sub
  rw [missing de r (show s ∉ D from fun hs => miss (dc hs)), add_zero,
    missing (dc de) h miss] at eq
  exact eq

/-- A nonempty collection of cofaces of a single parity cannot vanish. -/
theorem keep {C D : Set (Finset (Fin n))} (de : ∅ ∈ D) (dc : D ⊆ C)
    (h : RealizableIn C d) (r : RealizableIn D e)
    {s : Finset (Fin n)} (miss : s ∉ C) {k : ℕ}
    (uniform : ∀ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a), t ∉ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ D, t ⊆ a) → (-1 : ℤ)^t.card = (-1 : ℤ)^k) :
    (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) ⊆ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ D, t ⊆ a) := by
  intro t ht
  by_contra lost
  let L := (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) \ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ D, t ⊆ a)
  have pos : 0 < L.card :=
    Finset.card_pos.mpr ⟨t,Finset.mem_sdiff.mpr ⟨ht,lost⟩⟩
  have eq : ∑ u ∈ L, (-1 : ℤ)^u.card = L.card • ((-1 : ℤ)^k) :=
    Finset.sum_eq_card_nsmul fun u hu =>
      uniform u (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hu).2
  have zero : ∑ u ∈ L, (-1 : ℤ)^u.card = 0 := balance de dc h r miss
  rw [eq,nsmul_eq_mul] at zero
  exact (mul_ne_zero (by exact_mod_cast pos.ne') (pow_ne_zero k (by norm_num))) zero

lemma chooseSeeds (C : Set (Finset (Fin n))) (k : ℕ) :
    ∃ S ⊆ C, Nat.card S ≤ Nat.card (({t : Finset (Fin n) | t.card < k ∧ (∃ a ∈ C, t ⊆ a) ∧ ∃ s, s ⊆ t ∧ s ∉ C})) ∧
      ∀ t ∈ ({t : Finset (Fin n) | t.card < k ∧ (∃ a ∈ C, t ⊆ a) ∧ ∃ s, s ⊆ t ∧ s ∉ C}), ∃ a ∈ S, t ⊆ a ∧ (t ∈ C → a = t) := by
  classical
  have pick (t : ({t : Finset (Fin n) | t.card < k ∧ (∃ a ∈ C, t ⊆ a) ∧ ∃ s, s ⊆ t ∧ s ∉ C})) : ∃ a ∈ C, t.val ⊆ a ∧ (t.val ∈ C → a = t.val) := by
    by_cases ht : t.val ∈ C
    · exact ⟨_,ht,Finset.Subset.refl _,fun _ => rfl⟩
    obtain ⟨a,ha,ta⟩ := t.property.2.1
    exact ⟨_,ha,ta,fun h => (ht h).elim⟩
  choose a ac ta eq using pick
  refine ⟨range a,?_,?_,fun t ht =>
    ⟨a ⟨t,ht⟩,mem_range_self _,ta ⟨t,ht⟩,eq ⟨t,ht⟩⟩⟩
  · rintro _ ⟨t,rfl⟩
    exact ac t
  · exact Nat.card_le_card_of_surjective (Set.rangeFactorization a) Set.rangeFactorization_surjective

/-- Retaining these seeds forces every word which has a missing subset,
even the top words for which we chose no representative. -/
theorem forceTop {C D : Set (Finset (Fin n))} (de : ∅ ∈ D) (dc : D ⊆ C)
    (h : RealizableIn C d) (hd : RealizableIn D r) (size : ∀ a ∈ C, a.card ≤ k)
    (hit : ∀ t ∈ ({t : Finset (Fin n) | t.card < k ∧ (∃ a ∈ C, t ⊆ a) ∧ ∃ s, s ⊆ t ∧ s ∉ C}), ∃ a ∈ D, t ⊆ a ∧ (t ∈ C → a = t)) :
    ∀ a ∈ C, a ∉ D → ∀ s ⊆ a, s ∈ C := by
  intro a ac ad s sa
  by_contra miss
  rcases (size a ac).eq_or_lt with eq|lt
  · have uniform (t) (ht : t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a)) (lost : t ∉ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ D, t ⊆ a)) :
        (-1 : ℤ)^t.card = (-1 : ℤ)^k := by
      obtain ⟨st,b,hb,tb⟩ := mem_cofaces.mp ht
      rcases (le_trans (Finset.card_le_card tb) (size _ hb)).eq_or_lt with e|sm
      · rw [e]
      obtain ⟨q,dq,tq,_⟩ := hit t ⟨sm,⟨_,hb,tb⟩,s,st,miss⟩
      exact (lost (mem_cofaces.mpr ⟨st,q,dq,tq⟩)).elim
    have has := keep de dc h hd miss uniform
    obtain ⟨_,b,db,ab⟩ := mem_cofaces.mp
      (has (mem_cofaces.mpr ⟨sa,a,ac,Finset.Subset.refl _⟩))
    have same := Finset.eq_of_subset_of_card_le ab (eq.symm ▸ size b (dc db))
    exact ad (same ▸ db)
  · obtain ⟨q,dq,_,same⟩ := hit a ⟨lt,⟨a,ac,Finset.Subset.refl _⟩,s,sa,miss⟩
    exact ad (same ac ▸ dq)

/-- A quantitative bound that charges no witness for the top layer
and no witness for any face all of whose subsets are present. -/

theorem lowerFaceModel {C : Set (Finset (Fin (n+1)))}
    (he : ∅ ∈ C) (nf : Finset.univ ∉ C) (h : RealizableIn C d)
    (size : ∀ a ∈ C, a.card ≤ k) (hr : 2 ≤ r)
    (many : Nat.card (({t : Finset (Fin (n+1)) | t.card < k ∧ (∃ a ∈ C, t ⊆ a) ∧ ∃ s, s ⊆ t ∧ s ∉ C})) ≤ r+1) : RealizableIn C (r+n) := by
  obtain ⟨S,sc,sm,hs⟩ := chooseSeeds C k
  obtain ⟨D,de,sd,dc,hd⟩ := selectModel he h S sc hr (sm.trans many)
  apply freeExtension de nf dc hd
  apply forceTop de dc h hd size
  intro t ht
  obtain ⟨q,hq,tq,eq⟩ := hs t ht
  exact ⟨q,sd hq,tq,eq⟩

lemma room (m : ℕ) (hm : 5 ≤ m) : m+4 ≤ m.choose (m/2) := by
  apply le_trans _ (Nat.choose_le_middle 2 m)
  rw [Nat.choose_two_right]
  have le : 2 * (m+4) ≤ m * (m-1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show 5+k-1 = 4+k by omega]
    nlinarith
  omega

/-- Apply a combinatorial certificate to any code with the given
maximal words and containing all their nonempty-family intersections. -/
lemma fromCertificate (m w : ℕ) (big : m+4 ≤ w)
    (C : Set (Finset (Fin (m+1)))) (he : ∅ ∈ C) (nf : Finset.univ ∉ C)
    (F : Finset (Finset (Fin (m+1)))) (hm : ∀ M, M ∈ F ↔ Maximal (· ∈ C) M)
    (complete : ∀ s : Finset (Fin (m+1)), s ≠ Finset.univ →
      (∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) → s ∈ C)
    (cert : (∃ H ⊆ F, H.Nonempty ∧ H.card ≤ w - m ∧
      ∀ M ∈ F, M ∉ H → ∀ i ∈ M, ∃ N ∈ F, M.erase i ⊆ N ∧ i ∉ N) ∨
    (∃ T : Fin w → Finset (Fin (m+1)),
      (∀ M ∈ F, ∀ i ∉ M, ∃ j, M ⊆ T j ∧ i ∉ T j) ∧
      ∀ M ∈ F, ∀ j, ∀ i ∉ M ∩ T j, ∃ N ∈ F, M ∩ T j ⊆ N ∧ i ∉ N)) : ∃ d < w, RealizableIn C d := by
  obtain _ | r := w
  · omega
  refine ⟨r,Nat.lt_succ_self _,?_⟩
  have prop (s M : Finset (Fin (m+1))) (hM : M ∈ C) (sm : s ⊆ M) : s ≠ Finset.univ :=
    fun e => nf ((Finset.eq_univ_of_forall fun i =>
      sm (show i ∈ s by rw [e]; exact Finset.mem_univ _)) ▸ hM)
  rcases cert with ⟨H,hf,ne,card,rest⟩|⟨T,cover,stable⟩
  · rw [show r = (r-m)+m by omega]
    apply fewCritical (n := m) (d := r-m) he nf complete H ne
      (fun M hM => (hm M).mp (hf hM)) _ (by omega) (by omega)
    intro M hM out s sm
    apply complete s (prop s M hM.1 sm)
    intro i hi
    by_cases im : i ∈ M
    · obtain ⟨N,hn,sub,ino⟩ := rest M ((hm M).mpr hM) out i im
      exact ⟨N,(hm _).mp hn,fun j hj =>
        sub (Finset.mem_erase.mpr ⟨fun e => hi (e ▸ hj),sm hj⟩),ino⟩
    · exact ⟨M,hM,sm,im⟩
  · apply tagBound (r := r) he nf (by omega) T (fun M hM => cover M ((hm M).mpr hM))
    rintro s ⟨a,ha,sa⟩ tags
    obtain ⟨M,am,hM⟩ := (Set.toFinite C).exists_le_maximal ha
    apply complete s (prop s a ha sa)
    intro i hi
    obtain ⟨j,sj,ij⟩ := tags i hi
    obtain ⟨N,hn,sub,ino⟩ := stable M ((hm M).mpr hM) j i
      (fun h => ij (Finset.mem_inter.mp h).2)
    exact ⟨N,(hm _).mp hn,fun k hk => sub (Finset.mem_inter.mpr ⟨am (sa hk),sj hk⟩),ino⟩


/-- Pure antichain problem on six or at least nine letters. Either
select a few words outside which every ridge has another extension,
or share coordinates using sets whose traces are maximal intersections. -/
def H1 : Prop :=
  ∀ (m : ℕ), 5 ≤ m → m ≠ 6 → m ≠ 7 → ∀ F : Finset (Finset (Fin (m+1))),
    IsAntichain (· ⊆ ·) (F : Set (Finset (Fin (m+1)))) → m.choose (m/2) < F.card →
    (∃ H ⊆ F, H.Nonempty ∧ H.card ≤ m.choose (m/2) - m ∧
      ∀ M ∈ F, M ∉ H → ∀ i ∈ M, ∃ N ∈ F, M.erase i ⊆ N ∧ i ∉ N) ∨
    (∃ T : Fin (m.choose (m/2)) → Finset (Fin (m+1)),
      (∀ M ∈ F, ∀ i ∉ M, ∃ j, M ⊆ T j ∧ i ∉ T j) ∧
      ∀ M ∈ F, ∀ j, ∀ i ∉ M ∩ T j, ∃ N ∈ F, M ∩ T j ⊆ N ∧ i ∉ N)

/-- Only the exceptional antichains on seven and eight letters.
No original realization is needed for this construction problem. -/
def H2 : Prop :=
  ∀ (m : ℕ), (m = 6 ∨ m = 7) → ∀ C : Set (Finset (Fin (m+1))),
    ∅ ∈ C → Finset.univ ∉ C →
    (∀ s : Finset (Fin (m+1)), s ≠ Finset.univ →
      (∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) → s ∈ C) →
    ∀ F : Finset (Finset (Fin (m+1))), (∀ M, M ∈ F ↔ Maximal (· ∈ C) M) →
    m.choose (m/2) < F.card →
    ¬ ((∃ H ⊆ F, H.Nonempty ∧ H.card ≤ m.choose (m/2) - m ∧
      ∀ M ∈ F, M ∉ H → ∀ i ∈ M, ∃ N ∈ F, M.erase i ⊆ N ∧ i ∉ N) ∨
    (∃ T : Fin (m.choose (m/2)) → Finset (Fin (m+1)),
      (∀ M ∈ F, ∀ i ∉ M, ∃ j, M ⊆ T j ∧ i ∉ T j) ∧
      ∀ M ∈ F, ∀ j, ∀ i ∉ M ∩ T j, ∃ N ∈ F, M ∩ T j ⊆ N ∧ i ∉ N)) →
    ∃ d < m.choose (m/2), RealizableIn C d

/-- Minimal missing intersection. Besides its local extension conditions,
there are many words involved in missing intersections and many faces
below the maximum size having some missing subset. -/
def H3 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ C : Set (Finset (Fin n)), ∅ ∈ C → Finset.univ ∉ C →
    (∃ s : Finset (Fin n), 1 ≤ s.card ∧ s.card + 4 ≤ n ∧ s ∉ C ∧
      (∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) ∧
      (∀ M, Maximal (· ∈ C) M → s ⊆ M → s.card + 2 ≤ M.card) ∧
      ∀ t : Finset (Fin n), t ⊂ s →
        (∀ i ∉ t, ∃ M, Maximal (· ∈ C) M ∧ t ⊆ M ∧ i ∉ M) → t ∈ C) →
    (6 ≤ n → (n-1).choose ((n-1)/2) - n <
      Nat.card {a // a ∈ C ∧ ∃ b ∈ C, a ∩ b ∉ C}) →
    (6 ≤ n → ∀ k : ℕ, (∀ a ∈ C, a.card ≤ k) →
      (n-1).choose ((n-1)/2) - (n-1) <
        Nat.card {t : Finset (Fin n) // t.card < k ∧ (∃ a ∈ C, t ⊆ a) ∧
          ∃ s, s ⊆ t ∧ s ∉ C}) →
    ∀ d : ℕ, RealizableIn C d → ∃ k < (n-1).choose ((n-1)/2), RealizableIn C k

theorem main : H1 → H2 → H3 → OMA.R_neural_code_max_closed_dimension_grows_R1.H1 := by
  classical
  intro combin short missingCase n hn C he d hd
  have h : RealizableIn C d := hd.1
  by_contra! high
  have bad : ¬ ∃ k < max n ((n-1).choose ((n-1)/2)), RealizableIn C k := by
    rintro ⟨k,lt,hk⟩
    exact lt.not_ge (le_trans high (hd.2 hk))
  by_cases nf : Finset.univ ∈ C
  · rcases hn.eq_or_lt with rfl|lt
    · exact bad ⟨1,lt_of_lt_of_le (by decide : 1 < 2) (le_max_left _ _),line C he nf⟩
    · exact bad ⟨2,lt_of_lt_of_le lt (le_max_left _ _),plane C he nf⟩
  let F := Finset.univ.filter (fun M => Maximal (· ∈ C) M)
  have hm (M) : M ∈ F ↔ Maximal (· ∈ C) M := by simp [F]
  obtain ⟨n5,gap,count⟩ := obstruction hn he nf h F hm bad
  have strict := strictMiddle n n5
  rw [max_eq_right strict.le] at bad
  by_cases complete : ∀ s : Finset (Fin n), s ≠ Finset.univ →
      (∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) → s ∈ C
  · have many := count complete
    rw [max_eq_right strict.le] at many
    rcases eq_or_lt_of_le n5 with eq|hn'
    · have seven : 7 ≤ F.card := by
        have num : (n-1).choose ((n-1)/2) = 6 := by rw [← eq]; decide
        omega
      exact bad ⟨n,strict,maxFive eq.symm he nf F hm seven gap complete⟩
    obtain _ | m := n
    · omega
    have big := room m (by omega)
    apply bad
    apply fromCertificate m _ big C he nf F hm complete
    by_cases small : m = 6 ∨ m = 7
    · exact Classical.byContradiction fun no => bad (short m small C he nf complete F hm many no)
    apply combin m (by omega) (by omega) (by omega) F _ many
    intro A ha B hb ne ab
    exact ne (Finset.Subset.antisymm ab (((hm _).mp ha).2 ((hm _).mp hb).1 ab))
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
    apply bad (missingCase n n5 C he nf ?_ ?_ ?_ d h)
    · refine ⟨s,pos,size,miss,exts,large,?_⟩
      intro t ts ex
      by_contra mt
      have prop : t ≠ Finset.univ := fun e => ts.2 (by rw [e]; exact Finset.subset_univ _)
      exact ts.2 (mins.2 (show t ∈ D from ⟨prop,mt,ex⟩) ts.1)
    · intro six
      have big := room (n-1) (by omega)
      by_contra! few
      let r := (n-1).choose ((n-1)/2) - n - 1
      apply bad ⟨r+n,by unfold r; omega,?_⟩
      exact countBound hn he h (by unfold r; omega) (by unfold r; omega)
    · intro six k top
      by_contra! few
      obtain _ | m := n
      · omega
      have big := room m (by omega)
      let r := m.choose (m/2) - m - 1
      apply bad ⟨r+m,by simp only [Nat.add_sub_cancel]; unfold r; omega,?_⟩
      exact lowerFaceModel he nf h top (by unfold r; omega) (by
        simp only [Nat.add_sub_cancel] at few
        apply le_trans few
        unfold r
        omega)

end OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R2
