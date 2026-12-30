import OMAReductions.R_mo_320319_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_320319_R1_H2_R1

open Set Topology TopologicalSpace

namespace DoubleQuotient

variable {X B : Type} (f g : B → X)

private def Rel : X ⊕ X → X ⊕ X → Prop
  | .inl x, .inl y => x = y
  | .inr x, .inr y => x = y
  | .inl x, .inr y => ∃ z, x = f z ∧ y = g z
  | .inr x, .inl y => ∃ z, y = f z ∧ x = g z

private def relation (hf : Function.Injective f) (hg : Function.Injective g) :
    Setoid (X ⊕ X) where
  r := Rel f g
  iseqv := by
    constructor
    · rintro (x | x) <;> rfl
    · rintro (x | x) (y | y) h
      · exact h.symm
      · exact h
      · exact h
      · exact h.symm
    · rintro (x | x) (y | y) (w | w) h k
      all_goals change Rel f g _ _ at h k ⊢
      all_goals simp only [Rel] at h k ⊢
      · exact h.trans k
      · exact h ▸ k
      · obtain ⟨z, rfl, rfl⟩ := h
        obtain ⟨v, rfl, hv⟩ := k
        rw [hg hv]
      · exact k ▸ h
      · exact k ▸ h
      · obtain ⟨z, rfl, rfl⟩ := h
        obtain ⟨v, hv, rfl⟩ := k
        rw [hf hv]
      · exact h ▸ k
      · exact h.trans k

variable {f g} (hf : Function.Injective f) (hg : Function.Injective g)

private abbrev Space := Quotient (relation f g hf hg)

private def proj : X ⊕ X → Space hf hg := Quotient.mk _

private def left : X → Space hf hg := proj hf hg ∘ Sum.inl

private def right : X → Space hf hg := proj hf hg ∘ Sum.inr

theorem eq_left_iff {x y} : left hf hg x = left hf hg y ↔ x = y :=
  ⟨Quotient.exact, fun h => h ▸ rfl⟩

theorem eq_right_iff {x y} : right hf hg x = right hf hg y ↔ x = y :=
  ⟨Quotient.exact, fun h => h ▸ rfl⟩

theorem eq_cross_iff {x y} :
    left hf hg x = right hf hg y ↔ ∃ z, x = f z ∧ y = g z :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ (relation f g hf hg) (.inl x) (.inr y) h⟩

theorem cover : range (left hf hg) ∪ range (right hf hg) = univ := by
  apply eq_univ_of_forall
  intro q
  induction q using Quotient.ind with
  | _ p =>
    cases p with
    | inl x => exact Or.inl ⟨x, rfl⟩
    | inr x => exact Or.inr ⟨x, rfl⟩

variable [TopologicalSpace X] [TopologicalSpace B]
variable (cf : IsClosedEmbedding f) (cg : IsClosedEmbedding g)

theorem isClosedMap_left : IsClosedMap (left cf.injective cg.injective) := by
  intro s hs
  rw [← isQuotientMap_quotient_mk'.isClosed_preimage, isClosed_sum_iff]
  constructor
  · suffices (left cf.injective cg.injective) ⁻¹' (left cf.injective cg.injective '' s) = s by
      exact this.symm ▸ hs
    exact Set.preimage_image_eq s (fun _ _ => (eq_left_iff _ _).mp)
  · suffices (right cf.injective cg.injective) ⁻¹' (left cf.injective cg.injective '' s) =
        g '' (f ⁻¹' s) by
      exact this.symm ▸ cg.isClosedMap _ (hs.preimage cf.continuous)
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨z, rfl, rfl⟩ := (eq_cross_iff _ _).mp hxy
      exact ⟨z, hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨f z, hz, (eq_cross_iff _ _).mpr ⟨z, rfl, rfl⟩⟩

theorem isClosedMap_right : IsClosedMap (right cf.injective cg.injective) := by
  intro s hs
  rw [← isQuotientMap_quotient_mk'.isClosed_preimage, isClosed_sum_iff]
  constructor
  · suffices (left cf.injective cg.injective) ⁻¹' (right cf.injective cg.injective '' s) =
        f '' (g ⁻¹' s) by
      exact this.symm ▸ cf.isClosedMap _ (hs.preimage cg.continuous)
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨z, rfl, rfl⟩ := (eq_cross_iff _ _).mp hyx.symm
      exact ⟨z, hy, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨g z, hz, ((eq_cross_iff _ _).mpr ⟨z, rfl, rfl⟩).symm⟩
  · suffices (right cf.injective cg.injective) ⁻¹' (right cf.injective cg.injective '' s) = s by
      exact this.symm ▸ hs
    exact Set.preimage_image_eq s (fun _ _ => (eq_right_iff _ _).mp)

theorem closedEmbedding_left : IsClosedEmbedding (left cf.injective cg.injective) :=
  .of_continuous_injective_isClosedMap (continuous_quotient_mk'.comp continuous_inl)
    (fun _ _ => (eq_left_iff _ _).mp) (isClosedMap_left cf cg)

theorem closedEmbedding_right : IsClosedEmbedding (right cf.injective cg.injective) :=
  .of_continuous_injective_isClosedMap (continuous_quotient_mk'.comp continuous_inr)
    (fun _ _ => (eq_right_iff _ _).mp) (isClosedMap_right cf cg)


end DoubleQuotient

open Manifold
open scoped Manifold ContDiff

namespace InteriorChart

variable {X H E : Type} [TopologicalSpace X] [TopologicalSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace H X]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]

private noncomputable def chart (x : X) : OpenPartialHomeomorph X E where
  toPartialEquiv :=
    ((extChartAt I x).symm.restr (interior (extChartAt I x).target)).symm
  open_source := by
    simp only [PartialEquiv.symm_source, PartialEquiv.restr_target, PartialEquiv.symm_target,
      PartialEquiv.symm_symm]
    rw [extChartAt_source]
    exact isOpen_extChartAt_preimage (I := I) x isOpen_interior
  open_target := by
    change IsOpen ((extChartAt I x).target ∩ interior (extChartAt I x).target)
    rw [inter_eq_right.mpr interior_subset]
    exact isOpen_interior
  continuousOn_toFun := by
    change ContinuousOn (extChartAt I x) _
    apply (continuousOn_extChartAt x).mono
    exact inter_subset_left
  continuousOn_invFun := by
    change ContinuousOn (extChartAt I x).symm _
    exact (continuousOn_extChartAt_symm x).mono inter_subset_left

theorem chart_source_subset (x : X) : (chart I x).source ⊆ I.interior X := by
  intro y hy
  have h : y ∈ (chartAt H x).source := by
    rw [← extChartAt_source I x]
    exact hy.1
  exact (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x) h).mpr hy.2

theorem mem_chart (x : X) (hx : x ∈ I.interior X) : x ∈ (chart I x).source :=
  ⟨mem_extChartAt_source x, ModelWithCorners.isInteriorPoint_iff.mp hx⟩

theorem smooth_chart (x : X) :
    ContMDiffOn I 𝓘(ℝ, E) ∞ (chart I x) (chart I x).source :=
  (contMDiffOn_extChartAt (x := x)).mono (fun _ hy => by rw [← extChartAt_source I x]; exact hy.1)

theorem smooth_chart_symm (x : X) :
    ContMDiffOn 𝓘(ℝ, E) I ∞ (chart I x).symm (chart I x).target :=
  (contMDiffOn_extChartAt_symm x).mono inter_subset_left

end InteriorChart

namespace CollaredAtlas

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
variable {j k : X → Q} {u : Set X}

theorem isOpen_image_away (hj : IsClosedEmbedding j) (hk : IsClosedEmbedding k)
    (hcover : range j ∪ range k = univ) (hu : IsOpen u)
    (haway : Disjoint (j '' u) (range k)) : IsOpen (j '' u) := by
  rw [← isClosed_compl_iff]
  have heq : (j '' u)ᶜ = j '' uᶜ ∪ range k := by
    ext y
    constructor
    · intro hy
      have hall : y ∈ range j ∪ range k := hcover ▸ mem_univ y
      rcases hall with ⟨x, rfl⟩ | h
      · exact Or.inl ⟨x, fun hx => hy ⟨x, hx, rfl⟩, rfl⟩
      · exact Or.inr h
    · rintro (⟨x, hx, rfl⟩ | hk') h
      · rcases h with ⟨y, hy, he⟩
        exact hx (hj.injective he ▸ hy)
      · exact disjoint_left.mp haway h hk'
  exact heq.symm ▸ (hj.isClosedMap _ hu.isClosed_compl).union hk.isClosed_range

private noncomputable def localSide [Nonempty X] (hj : IsClosedEmbedding j) (hk : IsClosedEmbedding k)
    (hcover : range j ∪ range k = univ) (hu : IsOpen u)
    (haway : Disjoint (j '' u) (range k)) : OpenPartialHomeomorph X Q :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (hj.injective.injOn.toPartialEquiv j u)
    hj.continuous.continuousOn (by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.mp hs
      have hu' : IsOpen (u ∩ t) := hu.inter ht
      have hd' : Disjoint (j '' (u ∩ t)) (range k) :=
        haway.mono_left (image_mono inter_subset_left)
      convert isOpen_image_away hj hk hcover hu' hd' using 1
      ext q
      simp [and_comm])
    hu

end CollaredAtlas

namespace CollaredAtlas

open Filter Function

variable {X Q H V : Type} [TopologicalSpace X] [TopologicalSpace Q] [TopologicalSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace H X]
variable {I : ModelWithCorners ℝ V H} [IsManifold I ∞ X]
variable {j : X → Q} {u : Set X}

/-- The coordinates of a patch are smooth on a copy, with injective differential.
Its inverse coordinates are smooth on that copy's open interior. -/
private structure Good (s : OpenPartialHomeomorph X Q) (a : OpenPartialHomeomorph Q V) : Prop where
  forward : ∀ x, j x ∈ a.source →
    ContMDiffAt I 𝓘(ℝ, V) ∞ (a ∘ j) x ∧
      Injective (mfderiv I 𝓘(ℝ, V) (a ∘ j) x)
  backward : ContMDiffOn 𝓘(ℝ, V) I ∞ (s.symm ∘ a.symm)
    (a.target ∩ a.symm ⁻¹' s.target)

theorem chart_derivative (e : OpenPartialHomeomorph X V)
    (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source)
    (hi : ContMDiffOn 𝓘(ℝ, V) I ∞ e.symm e.target) {x : X} (hx : x ∈ e.source) :
    Injective (mfderiv I 𝓘(ℝ, V) e x) := by
  have h₁ := (he.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have h₂ := (hi.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))).mdifferentiableAt (by simp)
  have h₃ : e.symm ∘ e =ᶠ[𝓝 x] id :=
    (e.open_source.eventually_mem hx).mono fun _ hz => e.left_inv hz
  have hcomp := mfderiv_comp x h₂ h₁
  rw [h₃.mfderiv_eq, mfderiv_id] at hcomp
  intro a b hab
  have eq := congrArg (mfderiv 𝓘(ℝ, V) I e.symm (e x)) hab
  exact (congrArg (fun L : V →L[ℝ] V => L a) hcomp).trans
    (eq.trans (congrArg (fun L : V →L[ℝ] V => L b) hcomp).symm)

variable (s : OpenPartialHomeomorph X Q) (hs : ⇑s = j)

private noncomputable def interiorPatch (x : X) : OpenPartialHomeomorph Q V :=
  s.symm.trans (InteriorChart.chart I x)

include hs in
theorem interior_good (hj : Injective j) (x : X) :
    Good (I := I) (j := j) s (interiorPatch (I := I) s x) := by
  let e := InteriorChart.chart I x
  let a := interiorPatch (I := I) s x
  constructor
  · intro y hy
    have hsx : j y ∈ s.target := hy.1
    have hsy : y ∈ s.source := by
      have eq : j (s.symm (j y)) = j y := by exact (congrFun hs _).symm.trans (s.right_inv hsx)
      exact hj eq ▸ s.map_target hsx
    have hseq : s.symm (j y) = y := by rw [← hs, s.left_inv hsy]
    have hey : y ∈ e.source := hseq ▸ hy.2
    have heq : a ∘ j =ᶠ[𝓝 y] e := (s.open_source.eventually_mem hsy).mono fun z hz => by
      change e (s.symm (j z)) = e z
      rw [← hs, s.left_inv hz]
    refine ⟨(InteriorChart.smooth_chart I x).contMDiffAt (e.open_source.mem_nhds hey)
      |>.congr_of_eventuallyEq heq, ?_⟩
    rw [heq.mfderiv_eq]
    exact chart_derivative e (InteriorChart.smooth_chart I x) (InteriorChart.smooth_chart_symm I x) hey
  · refine ((InteriorChart.smooth_chart_symm I x).mono ?_).congr ?_
    · exact fun _ hz => hz.1.1
    · intro z hz
      change s.symm (s (e.symm z)) = e.symm z
      exact s.left_inv hz.1.2

theorem empty_good {k : X → Q} (t : OpenPartialHomeomorph X Q)
    (ht : ⇑t = k) (hd : Disjoint s.target (range k)) (x : X) :
    Good (I := I) (j := k) t (interiorPatch (I := I) s x) := by
  constructor
  · intro y hy
    exact (disjoint_left.mp hd hy.1 ⟨y, rfl⟩).elim
  · intro z hz
    have hz' : (interiorPatch (I := I) s x).symm z ∈ range k := by
      exact ⟨t.symm _, by rw [← ht]; exact t.right_inv hz.2⟩
    exact (disjoint_left.mp hd
      ((interiorPatch (I := I) s x).map_target hz.1).1 hz').elim


theorem transition_out (hs : ⇑s = j) (x : X) {a : OpenPartialHomeomorph Q V}
    (ha : Good (I := I) (j := j) s a) :
    ContDiffOn ℝ ∞ ((interiorPatch (I := I) s x).symm.trans a)
      ((interiorPatch (I := I) s x).symm.trans a).source := by
  apply ContMDiffOn.contDiffOn
  intro z hz
  let e := InteriorChart.chart I x
  have hz₁ : z ∈ e.target := hz.1.1
  have hz₂ : j (e.symm z) ∈ a.source := by
    rw [← hs]
    exact hz.2
  have h₁ := (InteriorChart.smooth_chart_symm I x).contMDiffAt (e.open_target.mem_nhds hz₁)
  have h₂ := (ha.forward _ hz₂).1
  have hh := (h₂.comp z h₁).contMDiffWithinAt (s := ((interiorPatch (I := I) s x).symm.trans a).source)
  rw [← hs] at hh
  exact hh

theorem transition_in (x : X) {a : OpenPartialHomeomorph Q V}
    (ha : Good (I := I) (j := j) s a) :
    ContDiffOn ℝ ∞ (a.symm.trans (interiorPatch (I := I) s x))
      (a.symm.trans (interiorPatch (I := I) s x)).source := by
  apply ContMDiffOn.contDiffOn
  intro z hz
  let e := InteriorChart.chart I x
  have hz₁ : z ∈ a.target ∩ a.symm ⁻¹' s.target := ⟨hz.1, hz.2.1⟩
  have hz₂ : s.symm (a.symm z) ∈ e.source := hz.2.2
  have ho : IsOpen (a.target ∩ a.symm ⁻¹' s.target) :=
    a.symm.continuousOn.isOpen_inter_preimage a.open_target s.open_target
  have h₁ := ha.backward.contMDiffAt (ho.mem_nhds hz₁)
  have h₂ := (InteriorChart.smooth_chart I x).contMDiffAt (e.open_source.mem_nhds hz₂)
  exact (h₂.comp z h₁).contMDiffWithinAt

private noncomputable def charting (A : Set (OpenPartialHomeomorph Q V))
    (h : ∀ q : Q, ∃ a ∈ A, q ∈ a.source) : ChartedSpace V Q where
  atlas := A
  chartAt q := (h q).choose
  mem_chart_source q := (h q).choose_spec.2
  chart_mem_atlas q := (h q).choose_spec.1

theorem manifold_charting {A : Set (OpenPartialHomeomorph Q V)}
    (h : ∀ q : Q, ∃ a ∈ A, q ∈ a.source)
    (hc : ∀ a ∈ A, ∀ b ∈ A, ContDiffOn ℝ ∞ (a.symm.trans b) (a.symm.trans b).source) :
    @IsManifold ℝ _ V _ _ V _ 𝓘(ℝ, V) ∞ Q _ (charting A h) := by
  letI := charting A h
  apply isManifold_of_contDiffOn
  intro a b ha hb
  change a ∈ A at ha
  change b ∈ A at hb
  simpa using hc a ha b hb

theorem from_charted_forward [ChartedSpace V Q] [IsManifold 𝓘(ℝ, V) ∞ Q]
    (hj : Continuous j) {a : OpenPartialHomeomorph Q V} (ha : a ∈ atlas V Q)
    {x : X} (hx : j x ∈ a.source)
    (h : ContMDiffAt I 𝓘(ℝ, V) ∞ (a ∘ j) x)
    (hderiv : Injective (mfderiv I 𝓘(ℝ, V) (a ∘ j) x)) :
    ContMDiffAt I 𝓘(ℝ, V) ∞ j x ∧ Injective (mfderiv I 𝓘(ℝ, V) j x) := by
  have hm := IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, V)) (n := ∞) ha
  have heq : j =ᶠ[𝓝 x] a.symm ∘ (a ∘ j) :=
    ((a.open_source.preimage hj).eventually_mem hx).mono fun y hy => (a.left_inv hy).symm
  have hj' := ((contMDiffAt_symm_of_mem_maximalAtlas hm (a.map_source hx)).comp x h).congr_of_eventuallyEq heq
  refine ⟨hj', ?_⟩
  rw [mfderiv_comp x ((contMDiffAt_of_mem_maximalAtlas hm hx).mdifferentiableAt (by simp))
    (hj'.mdifferentiableAt (by simp))] at hderiv
  intro v w hvw
  exact hderiv (congrArg (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) a (j x)) hvw)


/-- Add interior charts to a compatible family of charts covering the seam. -/
theorem assemble {l r : X → Q}
    (hl : IsClosedEmbedding l) (hr : IsClosedEmbedding r)
    (hcover : range l ∪ range r = univ)
    (sl sr : OpenPartialHomeomorph X Q) (hsl : ⇑sl = l) (hsr : ⇑sr = r)
    (dsl : Disjoint sl.target (range r)) (dsr : Disjoint sr.target (range l))
    (usl : I.interior X ⊆ sl.source) (usr : I.interior X ⊆ sr.source)
    (S : Set (OpenPartialHomeomorph Q V))
    (hS : ∀ q, q ∈ range l ∩ range r → ∃ a ∈ S, q ∈ a.source)
    (hcompat : ∀ a ∈ S, ∀ b ∈ S, ContDiffOn ℝ ∞ (a.symm.trans b) (a.symm.trans b).source)
    (hgl : ∀ a ∈ S, Good (I := I) (j := l) sl a)
    (hgr : ∀ a ∈ S, Good (I := I) (j := r) sr a)
    (hlseam : ∀ x, x ∉ I.interior X → l x ∈ range r)
    (hrseam : ∀ x, x ∉ I.interior X → r x ∈ range l) :
    ∃ (c : ChartedSpace V Q) (_ : @IsManifold ℝ _ V _ _ V _ 𝓘(ℝ, V) ∞ Q _ c),
      let u (j : X → Q) := ∀ x, ContMDiffAt I 𝓘(ℝ, V) ∞ j x ∧
        Injective (mfderiv I 𝓘(ℝ, V) j x)
      u l ∧ u r := by
  classical
  let L := interiorPatch (I := I) sl
  let R := interiorPatch (I := I) sr
  let A := range L ∪ range R ∪ S
  have cover : ∀ q, ∃ a ∈ A, q ∈ a.source := by
    intro q
    have hq : q ∈ range l ∪ range r := hcover ▸ mem_univ _
    rcases hq with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · by_cases hx : x ∈ I.interior X
      · have hsx := usl hx
        have hq : l x ∈ sl.target := hsl ▸ sl.map_source hsx
        refine ⟨L x, Or.inl (Or.inl ⟨x, rfl⟩), hq, ?_⟩
        change sl.symm (l x) ∈ (InteriorChart.chart I x).source
        rw [← hsl, sl.left_inv hsx]
        exact InteriorChart.mem_chart I x hx
      · obtain ⟨a, ha, haq⟩ := hS (l x) ⟨⟨x, rfl⟩, hlseam x hx⟩
        exact ⟨a, Or.inr ha, haq⟩
    · by_cases hx : x ∈ I.interior X
      · have hsx := usr hx
        have hq : r x ∈ sr.target := hsr ▸ sr.map_source hsx
        refine ⟨R x, Or.inl (Or.inr ⟨x, rfl⟩), hq, ?_⟩
        change sr.symm (r x) ∈ (InteriorChart.chart I x).source
        rw [← hsr, sr.left_inv hsx]
        exact InteriorChart.mem_chart I x hx
      · obtain ⟨a, ha, haq⟩ := hS (r x) ⟨hrseam x hx, ⟨x, rfl⟩⟩
        exact ⟨a, Or.inr ha, haq⟩
  have gl : ∀ a ∈ A, Good (I := I) (j := l) sl a := by
    rintro a ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ha)
    · exact interior_good sl hsl hl.injective x
    · exact empty_good sr sl hsl dsr x
    · exact hgl _ ha
  have gr : ∀ a ∈ A, Good (I := I) (j := r) sr a := by
    rintro a ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ha)
    · exact empty_good sl sr hsr dsl x
    · exact interior_good sr hsr hr.injective x
    · exact hgr _ ha
  have compat : ∀ a ∈ A, ∀ b ∈ A, ContDiffOn ℝ ∞ (a.symm.trans b) (a.symm.trans b).source := by
    rintro a ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ha) b hb
    · exact transition_out sl hsl x (gl b hb)
    · exact transition_out sr hsr x (gr b hb)
    · have ha' : a ∈ A := Or.inr ha
      rcases hb with (⟨x, rfl⟩ | ⟨x, rfl⟩) | hb
      · exact transition_in sl x (gl a ha')
      · exact transition_in sr x (gr a ha')
      · exact hcompat a ha b hb
  letI := charting A cover
  letI := manifold_charting cover compat
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · intro x
    obtain ⟨a, ha, hx⟩ := cover (l x)
    exact from_charted_forward hl.continuous ha hx (gl a ha |>.forward x hx).1
      (gl a ha |>.forward x hx).2
  · intro x
    obtain ⟨a, ha, hx⟩ := cover (r x)
    exact from_charted_forward hr.continuous ha hx (gr a ha |>.forward x hx).1
      (gr a ha |>.forward x hx).2

end CollaredAtlas

namespace SignedCollar

open Function
open scoped NNReal

variable {X B Q : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Q]

private def clamp (p : B × ℝ) : B × ℝ≥0 := (p.1, p.2.toNNReal)

private def includePos (p : B × ℝ≥0) : B × ℝ := (p.1, p.2)

private def reflect (τ : B ≃ₜ B) (p : B × ℝ) : B × ℝ := (τ p.1, -p.2)

theorem reflect_cancel (τ : B ≃ₜ B) (p : B × ℝ) : reflect τ.symm (reflect τ p) = p := by
  simp [reflect]

theorem continuous_clamp : Continuous (@clamp B) := by
  exact continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)

theorem continuous_includePos : Continuous (@includePos B) :=
  continuous_fst.prodMk (NNReal.continuous_coe.comp continuous_snd)

theorem continuous_reflect (τ : B ≃ₜ B) : Continuous (reflect τ) :=
  (τ.continuous.comp continuous_fst).prodMk continuous_snd.neg

theorem clamp_includePos (p : B × ℝ≥0) : clamp (includePos p) = p := by
  simp [clamp, includePos]

theorem includePos_clamp {p : B × ℝ} (hp : 0 ≤ p.2) : includePos (clamp p) = p := by
  simp [clamp, includePos, Real.coe_toNNReal _ hp]

variable (c : OpenPartialHomeomorph X (B × ℝ≥0)) (τ : B ≃ₜ B)
variable (b : B → X) (l r : X → Q)

private noncomputable def signed (p : B × ℝ) : Q :=
  if 0 ≤ p.2 then l (c.symm (clamp p))
  else r (c.symm (clamp (reflect τ p)))

private structure Data : Prop where
  all : c.target = univ
  mem : ∀ z, b z ∈ c.source
  zero : ∀ z, c (b z) = (z, 0)

variable {c b}

theorem zero_inv (hc : Data c b) (z : B) : c.symm (z, 0) = b z := by
  rw [← hc.zero z, c.left_inv (hc.mem z)]

theorem signed_of_nonpos (hc : Data c b)
    (hcross : ∀ x y, l x = r y ↔ ∃ z, x = b z ∧ y = b (τ z))
    {p : B × ℝ} (hp : p.2 ≤ 0) :
    signed c τ l r p = r (c.symm (clamp (reflect τ p))) := by
  by_cases h : 0 ≤ p.2
  · have hz := le_antisymm hp h
    rw [signed, if_pos h]
    change l (c.symm (p.1, p.2.toNNReal)) =
      r (c.symm (τ p.1, (-p.2).toNNReal))
    simp only [hz, neg_zero, Real.toNNReal_zero, zero_inv hc]
    exact (hcross _ _).mpr ⟨p.1, rfl, rfl⟩
  · exact if_neg h

theorem left_coordinate (x : X) (hx : x ∈ c.source) :
    signed c τ l r (includePos (c x)) = l x := by
  rw [signed, if_pos (show 0 ≤ (includePos (c x)).2 from NNReal.coe_nonneg _), clamp_includePos, c.left_inv hx]

theorem right_coordinate (hc : Data c b)
    (hcross : ∀ x y, l x = r y ↔ ∃ z, x = b z ∧ y = b (τ z))
    (x : X) (hx : x ∈ c.source) :
    signed c τ l r (reflect τ.symm (includePos (c x))) = r x := by
  rw [signed_of_nonpos τ l r hc hcross (neg_nonpos.mpr (NNReal.coe_nonneg _)),
    show reflect τ (reflect τ.symm (includePos (c x))) = includePos (c x) from
      reflect_cancel τ.symm _, clamp_includePos, c.left_inv hx]

theorem left_characterize (hc : Data c b) (hl : Injective l)
    (hcross : ∀ x y, l x = r y ↔ ∃ z, x = b z ∧ y = b (τ z))
    {p : B × ℝ} {x : X} (hp : signed c τ l r p = l x) :
    x ∈ c.source ∧ p = includePos (c x) := by
  have hall (q : B × ℝ≥0) : q ∈ c.target := hc.all ▸ mem_univ q
  by_cases h : 0 ≤ p.2
  · rw [signed, if_pos h] at hp
    have hx := hl hp
    exact ⟨hx ▸ c.map_target (hall _), by rw [← hx, c.right_inv (hall _), includePos_clamp h]⟩
  · rw [signed, if_neg h] at hp
    obtain ⟨z, _, hz⟩ := (hcross _ _).mp hp.symm
    have heq := congrArg c hz
    rw [c.right_inv (hall _), hc.zero] at heq
    have hp₂ : 0 < -p.2 := neg_pos.mpr (lt_of_not_ge h)
    have h₂ : 0 < (-p.2).toNNReal := Real.toNNReal_pos.mpr hp₂
    exact (ne_of_gt h₂ (congrArg Prod.snd heq)).elim

theorem right_characterize (hc : Data c b) (hr : Injective r)
    (hcross : ∀ x y, l x = r y ↔ ∃ z, x = b z ∧ y = b (τ z))
    {p : B × ℝ} {x : X} (hp : signed c τ l r p = r x) :
    x ∈ c.source ∧ p = reflect τ.symm (includePos (c x)) := by
  have hall (q : B × ℝ≥0) : q ∈ c.target := hc.all ▸ mem_univ q
  by_cases h : p.2 ≤ 0
  · rw [signed_of_nonpos τ l r hc hcross h] at hp
    have hx := hr hp
    refine ⟨hx ▸ c.map_target (hall _), ?_⟩
    rw [← hx, c.right_inv (hall _), includePos_clamp (neg_nonneg.mpr h), reflect_cancel]
  · have hpos : 0 < p.2 := lt_of_not_ge h
    rw [signed, if_pos hpos.le] at hp
    obtain ⟨z, hz, _⟩ := (hcross _ _).mp hp
    have heq := congrArg c hz
    rw [c.right_inv (hall _), hc.zero] at heq
    exact (ne_of_gt (Real.toNNReal_pos.mpr hpos) (congrArg Prod.snd heq)).elim

theorem signed_openEmbedding (hc : Data c b)
    (hl : IsClosedEmbedding l) (hr : IsClosedEmbedding r)
    (hcross : ∀ x y, l x = r y ↔ ∃ z, x = b z ∧ y = b (τ z))
    (htop : ∀ u : Set Q, IsOpen u ↔ IsOpen (l ⁻¹' u) ∧ IsOpen (r ⁻¹' u)) :
    IsOpenEmbedding (signed c τ l r) := by
  have hcc := c.symm.continuousOn
  rw [OpenPartialHomeomorph.symm_source, hc.all, continuousOn_univ] at hcc
  have hcon : Continuous (signed c τ l r) := by
    apply Continuous.if_le (hl.continuous.comp (hcc.comp continuous_clamp))
      (hr.continuous.comp (hcc.comp (continuous_clamp.comp (continuous_reflect τ))))
      continuous_const continuous_snd
    intro p hp
    change l (c.symm (p.1, p.2.toNNReal)) = r (c.symm (τ p.1, (-p.2).toNNReal))
    simp only [clamp, reflect, ← hp, neg_zero, Real.toNNReal_zero, zero_inv hc]
    exact (hcross _ _).mpr ⟨p.1, rfl, rfl⟩
  have hinj : Injective (signed c τ l r) := by
    intro p q heq
    by_cases h : 0 ≤ q.2
    · rw [show signed c τ l r q = l (c.symm (clamp q)) from if_pos h] at heq
      have hp := left_characterize τ l r hc hl.injective hcross heq
      rw [hp.2, c.right_inv (hc.all ▸ mem_univ _), includePos_clamp h]
    · have hneg := (lt_of_not_ge h).le
      rw [signed_of_nonpos τ l r hc hcross hneg] at heq
      have hp := right_characterize τ l r hc hr.injective hcross heq
      rw [hp.2, c.right_inv (hc.all ▸ mem_univ _),
        includePos_clamp (neg_nonneg.mpr hneg), reflect_cancel]
  have hopen : IsOpenMap (signed c τ l r) := by
    intro u hu
    apply (htop _).2
    constructor
    · have heq : l ⁻¹' (signed c τ l r '' u) = c.source ∩ (includePos ∘ c) ⁻¹' u := by
        ext x
        constructor
        · rintro ⟨p, hp, he⟩
          obtain ⟨hx, rfl⟩ := left_characterize τ l r hc hl.injective hcross he
          exact ⟨hx, hp⟩
        · rintro ⟨hx, hp⟩
          exact ⟨_, hp, left_coordinate τ l r x hx⟩
      rw [heq]
      exact (continuous_includePos.comp_continuousOn c.continuousOn).isOpen_inter_preimage
        c.open_source hu
    · have heq : r ⁻¹' (signed c τ l r '' u) =
          c.source ∩ (reflect τ.symm ∘ includePos ∘ c) ⁻¹' u := by
        ext x
        constructor
        · rintro ⟨p, hp, he⟩
          obtain ⟨hx, rfl⟩ := right_characterize τ l r hc hr.injective hcross he
          exact ⟨hx, hp⟩
        · rintro ⟨hx, hp⟩
          exact ⟨_, hp, right_coordinate τ l r hc hcross x hx⟩
      rw [heq]
      exact ((continuous_reflect τ.symm).comp continuous_includePos
        |>.comp_continuousOn c.continuousOn).isOpen_inter_preimage c.open_source hu
  exact .of_continuous_injective_isOpenMap hcon hinj hopen

end SignedCollar

namespace CollaredAtlas

open Function Filter

variable {X Q H Y K U V : Type}
  [TopologicalSpace X] [TopologicalSpace Q] [TopologicalSpace H]
  [TopologicalSpace Y] [TopologicalSpace K]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [ChartedSpace H X] [ChartedSpace K Y]
variable {I : ModelWithCorners ℝ V H} {J : ModelWithCorners ℝ U K}

theorem germ_derivative {f : Y → X} {g : X → Y} {y : Y}
    (hf : ContMDiffAt J I ∞ f y) (hg : ContMDiffAt I J ∞ g (f y))
    (heq : g ∘ f =ᶠ[𝓝 y] id) : Injective (mfderiv J I f y) := by
  have hcomp := mfderiv_comp y (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  rw [heq.mfderiv_eq, mfderiv_id] at hcomp
  intro a b hab
  have eq := congrArg (mfderiv I J g (f y)) hab
  exact (congrArg (fun L : U →L[ℝ] U => L a) hcomp).trans
    (eq.trans (congrArg (fun L : U →L[ℝ] U => L b) hcomp).symm)

theorem seam_good {j : X → Q} (s : OpenPartialHomeomorph X Q)
    (i : OpenPartialHomeomorph Y Q) (e : OpenPartialHomeomorph Y V)
    (ef : ContMDiffOn J 𝓘(ℝ, V) ∞ e e.source)
    (ei : ContMDiffOn 𝓘(ℝ, V) J ∞ e.symm e.target)
    (fwd : ∀ x, j x ∈ i.target →
      ContMDiffAt I J ∞ (i.symm ∘ j) x ∧ Injective (mfderiv I J (i.symm ∘ j) x))
    (inv : ContMDiffOn J I ∞ (s.symm ∘ i) (i.source ∩ i ⁻¹' s.target)) :
    Good (I := I) (j := j) s (i.symm.trans e) := by
  constructor
  · intro x hx
    have hx' : i.symm (j x) ∈ e.source := hx.2
    have h₁ := ef.contMDiffAt (e.open_source.mem_nhds hx')
    have h₂ := ei.contMDiffAt (e.open_target.mem_nhds (e.map_source hx'))
    obtain ⟨h₃, h₄⟩ := fwd x hx.1
    refine ⟨?_, ?_⟩
    · change ContMDiffAt I 𝓘(ℝ, V) ∞ (e ∘ (i.symm ∘ j)) x
      exact h₁.comp x h₃
    · have heq : e.symm ∘ e =ᶠ[𝓝 (i.symm (j x))] id :=
        (e.open_source.eventually_mem hx').mono fun _ hy => e.left_inv hy
      have heInj := germ_derivative h₁ h₂ heq
      change Injective (mfderiv I 𝓘(ℝ, V) (e ∘ (i.symm ∘ j)) x)
      rw [mfderiv_comp x (h₁.mdifferentiableAt (by simp)) (h₃.mdifferentiableAt (by simp))]
      exact heInj.comp h₄
  · exact inv.comp (ei.mono fun _ hz => hz.1.1) fun _ hz => ⟨hz.1.2, hz.2⟩

theorem seam_compat (i : OpenPartialHomeomorph Y Q) (e e' : OpenPartialHomeomorph Y V)
    (ei : ContMDiffOn 𝓘(ℝ, V) J ∞ e.symm e.target)
    (ef' : ContMDiffOn J 𝓘(ℝ, V) ∞ e' e'.source) :
    ContDiffOn ℝ ∞ ((i.symm.trans e).symm.trans (i.symm.trans e'))
      ((i.symm.trans e).symm.trans (i.symm.trans e')).source := by
  apply ContMDiffOn.contDiffOn
  refine (ef'.comp (ei.mono fun _ hz => hz.1.1) ?_).congr ?_
  · intro z hz
    have hz' : i.symm (i (e.symm z)) ∈ e'.source := hz.2.2
    rwa [i.left_inv hz.1.2] at hz'
  · intro z hz
    change e' (i.symm (i (e.symm z))) = e' (e.symm z)
    rw [i.left_inv hz.1.2]

end CollaredAtlas

namespace SmoothSignedCollar

open Function Filter SignedCollar
open scoped NNReal

private abbrev R (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev HalfSpace := EuclideanHalfSpace 4
private noncomputable abbrev J := (𝓡 3).prod 𝓘(ℝ, ℝ)

variable {X B Q : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Q]
  [ChartedSpace HalfSpace X] [ChartedSpace (R 3) B] [IsManifold (𝓡∂ 4) ∞ X]
  [IsManifold (𝓡 3) ∞ B]


private structure SmoothData (c : OpenPartialHomeomorph X (B × ℝ≥0)) (b : B → X) : Prop
    extends Data c b where
  forward : ∀ x ∈ c.source, ContMDiffAt (𝓡∂ 4) J ∞ (includePos ∘ c) x ∧
    Injective (mfderiv (𝓡∂ 4) J (includePos ∘ c) x)
  backward : ContMDiffOn J (𝓡∂ 4) ∞ (c.symm ∘ clamp) {p | 0 < p.2}

private noncomputable def linearFour : (R 3 × ℝ) ≃L[ℝ] R 4 :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    simp)

private noncomputable def chartFour (y : B × ℝ) : OpenPartialHomeomorph (B × ℝ) (R 4) :=
  (InteriorChart.chart J y).trans linearFour.toHomeomorph.toOpenPartialHomeomorph

theorem chartFour_source (y : B × ℝ) :
    (chartFour y).source = (InteriorChart.chart J y).source := by
  simp [chartFour, OpenPartialHomeomorph.trans_source]

theorem chartFour_smooth (y : B × ℝ) :
    ContMDiffOn J (𝓡 4) ∞ (chartFour y) (chartFour y).source := by
  rw [chartFour_source]
  exact linearFour.toContinuousLinearMap.contDiff.contMDiff.comp_contMDiffOn (InteriorChart.smooth_chart J y)

theorem chartFour_inv (y : B × ℝ) :
    ContMDiffOn (𝓡 4) J ∞ (chartFour y).symm (chartFour y).target := by
  apply (InteriorChart.smooth_chart_symm J y).comp
    linearFour.symm.toContinuousLinearMap.contDiff.contMDiff.contMDiffOn
  intro z hz
  exact hz.2

theorem contMDiff_reflect (τ : B ≃ₘ⟮𝓡 3, 𝓡 3⟯ B) :
    ContMDiff J J ∞ (reflect τ.toHomeomorph) := by
    exact
    (τ.contMDiff.comp contMDiff_fst).prodMk
      (contDiff_neg.contMDiff.comp (contMDiff_snd (I := 𝓡 3) (J := 𝓘(ℝ, ℝ))))

theorem injective_reflect (τ : B ≃ₘ⟮𝓡 3, 𝓡 3⟯ B) (p : B × ℝ) :
    Injective (mfderiv J J (reflect τ.toHomeomorph) p) :=
  CollaredAtlas.germ_derivative ((contMDiff_reflect τ) p)
    ((contMDiff_reflect τ.symm) _) (Filter.Eventually.of_forall (reflect_cancel τ.toHomeomorph))

variable {c : OpenPartialHomeomorph X (B × ℝ≥0)} {b : B → X}
variable (τ : B ≃ₘ⟮𝓡 3, 𝓡 3⟯ B) {l r : X → Q}
variable [Nonempty B]
variable (hc : SmoothData c b) (hl : IsClosedEmbedding l) (hr : IsClosedEmbedding r)
variable (hcross : ∀ x y, l x = r y ↔ ∃ z, x = b z ∧ y = b (τ z))
variable (htop : ∀ u : Set Q, IsOpen u ↔ IsOpen (l ⁻¹' u) ∧ IsOpen (r ⁻¹' u))

private noncomputable def i : OpenPartialHomeomorph (B × ℝ) Q :=
  (signed_openEmbedding τ.toHomeomorph l r hc.toData hl hr hcross htop).toOpenPartialHomeomorph _

theorem i_target :
    (i τ hc hl hr hcross htop).target = range (signed c τ.toHomeomorph l r) := by simp [i]

theorem i_left_inverse (p : B × ℝ) :
    (i τ hc hl hr hcross htop).symm (signed c τ.toHomeomorph l r p) = p :=
  (signed_openEmbedding τ.toHomeomorph l r hc.toData hl hr hcross htop).toOpenPartialHomeomorph_left_inv _

theorem left_forward (x : X) (hx : l x ∈ (i τ hc hl hr hcross htop).target) :
    ContMDiffAt (𝓡∂ 4) J ∞ ((i τ hc hl hr hcross htop).symm ∘ l) x ∧
      Injective (mfderiv (𝓡∂ 4) J ((i τ hc hl hr hcross htop).symm ∘ l) x) := by
  rw [i_target] at hx
  obtain ⟨p, hp⟩ := hx
  have hx' := (left_characterize τ.toHomeomorph l r hc.toData hl.injective hcross hp).1
  have he : (i τ hc hl hr hcross htop).symm ∘ l =ᶠ[𝓝 x] includePos ∘ c :=
    (c.open_source.eventually_mem hx').mono fun y hy => by
      change (i τ hc hl hr hcross htop).symm (l y) = includePos (c y)
      rw [← left_coordinate τ.toHomeomorph l r y hy, i_left_inverse]
  obtain ⟨hf, hi⟩ := hc.forward x hx'
  refine ⟨hf.congr_of_eventuallyEq he, ?_⟩
  rw [he.mfderiv_eq]
  exact hi

theorem right_forward (x : X) (hx : r x ∈ (i τ hc hl hr hcross htop).target) :
    ContMDiffAt (𝓡∂ 4) J ∞ ((i τ hc hl hr hcross htop).symm ∘ r) x ∧
      Injective (mfderiv (𝓡∂ 4) J ((i τ hc hl hr hcross htop).symm ∘ r) x) := by
  rw [i_target] at hx
  obtain ⟨p, hp⟩ := hx
  have hx' := (right_characterize τ.toHomeomorph l r hc.toData hr.injective hcross hp).1
  have he : (i τ hc hl hr hcross htop).symm ∘ r =ᶠ[𝓝 x]
      reflect τ.symm.toHomeomorph ∘ (includePos ∘ c) :=
    (c.open_source.eventually_mem hx').mono fun y hy => by
      change (i τ hc hl hr hcross htop).symm (r y) = reflect τ.symm.toHomeomorph (includePos (c y))
      rw [← right_coordinate τ.toHomeomorph l r hc.toData hcross y hy, i_left_inverse]
      rfl
  obtain ⟨hf, hi⟩ := hc.forward x hx'
  have hg := (contMDiff_reflect τ.symm) (includePos (c x))
  refine ⟨(hg.comp x hf).congr_of_eventuallyEq he, ?_⟩
  rw [he.mfderiv_eq, mfderiv_comp x (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
  exact (injective_reflect τ.symm _).comp hi


include hc in
theorem collar_pos (hs : range b = (𝓡∂ 4).boundary X)
    {x : X} (hx : x ∈ c.source) (hinterior : x ∈ (𝓡∂ 4).interior X) :
    0 < (includePos (c x)).2 := by
  apply lt_of_le_of_ne (NNReal.coe_nonneg _)
  intro he
  have hz : (c x).2 = 0 := NNReal.coe_injective he.symm
  have heq : c x = ((c x).1, 0) := Prod.ext rfl hz
  have hxb : x = b (c x).1 := by
    exact (c.left_inv hx).symm.trans ((congrArg c.symm heq).trans (zero_inv hc.toData _))
  have hbd : x ∈ (𝓡∂ 4).boundary X := hs ▸ ⟨_, hxb.symm⟩
  exact (((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).mp hinterior) hbd

theorem left_backward (sl : OpenPartialHomeomorph X Q) (hsl : ⇑sl = l)
    (hsi : sl.source ⊆ (𝓡∂ 4).interior X) (hs : range b = (𝓡∂ 4).boundary X) :
    ContMDiffOn J (𝓡∂ 4) ∞ (sl.symm ∘ i τ hc hl hr hcross htop)
      ((i τ hc hl hr hcross htop).source ∩
        (i τ hc hl hr hcross htop) ⁻¹' sl.target) := by
  let d := i τ hc hl hr hcross htop
  have coords {p : B × ℝ} (hp : d p ∈ sl.target) :
      0 < p.2 ∧ c.symm (clamp p) = sl.symm (d p) := by
    let x := sl.symm (d p)
    have he : signed c τ.toHomeomorph l r p = l x :=
      ((congrFun hsl x).symm.trans (sl.right_inv hp)).symm
    obtain ⟨hx₁, hx₂⟩ := left_characterize τ.toHomeomorph l r hc.toData hl.injective hcross he
    refine ⟨?_, ?_⟩
    · rw [hx₂]
      exact collar_pos hc hs hx₁ (hsi (sl.map_target hp))
    · change c.symm (clamp p) = x
      rw [hx₂, clamp_includePos, c.left_inv hx₁]
  exact (hc.backward.mono fun _ hp => (coords hp.2).1).congr fun _ hp => (coords hp.2).2.symm

theorem right_backward (sr : OpenPartialHomeomorph X Q) (hsr : ⇑sr = r)
    (hsi : sr.source ⊆ (𝓡∂ 4).interior X) (hs : range b = (𝓡∂ 4).boundary X) :
    ContMDiffOn J (𝓡∂ 4) ∞ (sr.symm ∘ i τ hc hl hr hcross htop)
      ((i τ hc hl hr hcross htop).source ∩
        (i τ hc hl hr hcross htop) ⁻¹' sr.target) := by
  let d := i τ hc hl hr hcross htop
  have coords {p : B × ℝ} (hp : d p ∈ sr.target) :
      0 < (reflect τ.toHomeomorph p).2 ∧
        c.symm (clamp (reflect τ.toHomeomorph p)) = sr.symm (d p) := by
    let x := sr.symm (d p)
    have he : signed c τ.toHomeomorph l r p = r x :=
      ((congrFun hsr x).symm.trans (sr.right_inv hp)).symm
    obtain ⟨hx₁, hx₂⟩ := right_characterize τ.toHomeomorph l r hc.toData hr.injective hcross he
    have heq : reflect τ.toHomeomorph p = includePos (c x) := by
      rw [hx₂]
      exact reflect_cancel τ.toHomeomorph.symm _
    rw [heq, clamp_includePos, c.left_inv hx₁]
    exact ⟨collar_pos hc hs hx₁ (hsi (sr.map_target hp)), rfl⟩
  exact (hc.backward.comp (contMDiff_reflect τ).contMDiffOn fun _ hp => (coords hp.2).1).congr
    fun _ hp => (coords hp.2).2.symm

end SmoothSignedCollar

open OMA.S_mo_320319 (R HalfSpace IsBoundaryRealization IsDouble)
open Function
open scoped NNReal

/-- Only an untwisted, one-sided chart of a neighborhood of the boundary is needed.
The remaining step concerns a single copy of X and does not involve a twist or a double. -/
def H1 : Prop :=
  ∀ (X B : Type)
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace HalfSpace X] [IsManifold (𝓡∂ 4) ∞ X]
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]
    [Nonempty B] (b : B → X), IsBoundaryRealization b →
    ∃ c : OpenPartialHomeomorph X (B × ℝ≥0),
      c.target = univ ∧
      (∀ z, b z ∈ c.source) ∧
      (∀ z, c (b z) = (z, 0)) ∧
      (∀ x ∈ c.source,
        ContMDiffAt (𝓡∂ 4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ (fun y => ((c y).1, ((c y).2 : ℝ))) x ∧
        Injective (mfderiv (𝓡∂ 4) ((𝓡 3).prod 𝓘(ℝ, ℝ))
          (fun y => ((c y).1, ((c y).2 : ℝ))) x)) ∧
      ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞
        (fun p : B × ℝ => c.symm (p.1, p.2.toNNReal)) {p | 0 < p.2}

/-- The quotient of the two copies is Hausdorff and second countable. -/
def H2 : Prop :=
  ∀ (X Q : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [TopologicalSpace Q] (l r : X → Q),
    IsClosedEmbedding l → IsClosedEmbedding r → range l ∪ range r = univ →
    T2Space Q ∧ SecondCountableTopology Q

theorem main : H1 → H2 → OMA.R_mo_320319_R1.H2 := by
  classical
  intro collars separated X B _ _ _ _ _ _ _ _ _ _ b τ hb
  cases isEmpty_or_nonempty X with
  | inl hX =>
    letI := hX
    let c : ChartedSpace (R 4) X := CollaredAtlas.charting ∅ (fun x => isEmptyElim x)
    letI := c
    refine ⟨X, inferInstance, inferInstance, inferInstance, c, inferInstance, id, id, ?_, ?_, ?_⟩
    · intro e he
      simp at he
      subst e
      exact ⟨.id, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
    · simp
    · intro x
      exact isEmptyElim x
  | inr hX =>
    letI := hX
    let bt : B → X := b ∘ τ
    have hf := hb.1
    have hg : IsClosedEmbedding bt := hf.comp τ.toHomeomorph.isClosedEmbedding
    let Q := DoubleQuotient.Space hf.injective hg.injective
    let l : X → Q := DoubleQuotient.left hf.injective hg.injective
    let r : X → Q := DoubleQuotient.right hf.injective hg.injective
    have hl : IsClosedEmbedding l := DoubleQuotient.closedEmbedding_left hf hg
    have hr : IsClosedEmbedding r := DoubleQuotient.closedEmbedding_right hf hg
    have hcover : range l ∪ range r = univ := DoubleQuotient.cover _ _
    have hcross (x y : X) : l x = r y ↔ ∃ z, x = b z ∧ y = b (τ z) :=
      DoubleQuotient.eq_cross_iff _ _
    have htop (u : Set Q) : IsOpen u ↔ IsOpen (l ⁻¹' u) ∧ IsOpen (r ⁻¹' u) :=
      isQuotientMap_quotient_mk'.isOpen_preimage.symm.trans isOpen_sum_iff
    obtain ⟨t₂, sc⟩ := separated X Q l r hl hr hcover
    let U := (𝓡∂ 4).interior X
    have hU : IsOpen U := (𝓡∂ 4).isOpen_interior (n := ∞) (by simp)
    have haway (x : X) (hx : x ∈ U) : x ∉ range b := by
      rw [hb.2.2.2]
      exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).mp hx
    have dL : Disjoint (l '' U) (range r) := by
      apply disjoint_left.mpr
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy⟩
      obtain ⟨z, hz, _⟩ := (hcross x y).mp hy.symm
      exact haway x hx ⟨z, hz.symm⟩
    have dR : Disjoint (r '' U) (range l) := by
      apply disjoint_left.mpr
      rintro _ ⟨y, hy, rfl⟩ ⟨x, hx⟩
      obtain ⟨z, _, hz⟩ := (hcross x y).mp hx
      exact haway y hy ⟨τ z, hz.symm⟩
    let sl := CollaredAtlas.localSide hl hr hcover hU dL
    let sr := CollaredAtlas.localSide hr hl (union_comm _ _ ▸ hcover) hU dR
    have hls : ⇑sl = l := rfl
    have hrs : ⇑sr = r := rfl
    have hsl : sl.source = U := rfl
    have hsr : sr.source = U := rfl
    have hstl : sl.target = l '' U := rfl
    have hstr : sr.target = r '' U := rfl
    have bL (x : X) (hx : x ∉ U) : l x ∈ range r := by
      have hd : x ∈ (𝓡∂ 4).boundary X :=
        not_not.mp fun h => hx (((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).mpr h)
      obtain ⟨z, rfl⟩ := hb.2.2.2.symm ▸ hd
      exact ⟨b (τ z), ((hcross _ _).mpr ⟨z, rfl, rfl⟩).symm⟩
    have bR (x : X) (hx : x ∉ U) : r x ∈ range l := by
      have hd : x ∈ (𝓡∂ 4).boundary X :=
        not_not.mp fun h => hx (((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).mpr h)
      obtain ⟨z, rfl⟩ := hb.2.2.2.symm ▸ hd
      exact ⟨b (τ.symm z), (hcross _ _).mpr ⟨τ.symm z, rfl, (congrArg b (τ.apply_symm_apply z)).symm⟩⟩
    have build (S : Set (OpenPartialHomeomorph Q (R 4)))
        (hS : ∀ q, q ∈ range l ∩ range r → ∃ a ∈ S, q ∈ a.source)
        (hcompat : ∀ a ∈ S, ∀ a' ∈ S, ContDiffOn ℝ ∞ (a.symm.trans a') (a.symm.trans a').source)
        (hgl : ∀ a ∈ S, CollaredAtlas.Good (I := 𝓡∂ 4) (j := l) sl a)
        (hgr : ∀ a ∈ S, CollaredAtlas.Good (I := 𝓡∂ 4) (j := r) sr a) :
        ∃ (chart : ChartedSpace (R 4) Q)
          (_ : @IsManifold ℝ _ (R 4) _ _ (R 4) _ (𝓡 4) ∞ Q _ chart), IsDouble (D := Q) b τ := by
      obtain ⟨chart, manifold, h₁, h₂⟩ :=
        CollaredAtlas.assemble hl hr hcover sl sr hls hrs (hstl.symm ▸ dL) (hstr.symm ▸ dR)
          hsl.symm.subset hsr.symm.subset S hS hcompat hgl hgr bL bR
      letI := chart
      letI := manifold
      refine ⟨chart, manifold, l, r, ?_, hcover, hcross⟩
      intro j hj
      simp at hj
      rcases hj with rfl | rfl
      · exact ⟨hl, fun x => (h₁ x).1, fun x => (h₁ x).2⟩
      · exact ⟨hr, fun x => (h₂ x).1, fun x => (h₂ x).2⟩
    have existChart :
        ∃ (chart : ChartedSpace (R 4) Q)
          (_ : @IsManifold ℝ _ (R 4) _ _ (R 4) _ (𝓡 4) ∞ Q _ chart), IsDouble (D := Q) b τ := by
      cases isEmpty_or_nonempty B with
      | inl hB =>
        refine build ∅ ?_ (by simp) (by simp) (by simp)
        rintro q ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
        obtain ⟨z, _⟩ := (hcross x y).mp hy.symm
        exact (hB.false z).elim
      | inr hB =>
        letI := hB
        obtain ⟨c, hc₁, hc₂, hc₃, hc₄, hc₅⟩ := collars X B b hb
        have hc : SmoothSignedCollar.SmoothData c b := ⟨⟨hc₁, hc₂, hc₃⟩, hc₄, hc₅⟩
        let d := SmoothSignedCollar.i τ hc hl hr hcross htop
        let seam (y : B × ℝ) := d.symm.trans (SmoothSignedCollar.chartFour y)
        refine build (range seam) ?_ ?_ ?_ ?_
        · rintro q ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
          obtain ⟨z, rfl, _⟩ := (hcross x y).mp hy.symm
          let p : B × ℝ := (z, 0)
          have hp : SignedCollar.signed c τ.toHomeomorph l r p = l (b z) := by
            rw [SignedCollar.signed, if_pos (le_refl (0 : ℝ))]
            change l (c.symm (z, (0 : ℝ).toNNReal)) = l (b z)
            rw [Real.toNNReal_zero, SignedCollar.zero_inv hc.toData]
          have hinv := SmoothSignedCollar.i_left_inverse τ hc hl hr hcross htop p
          change d.symm (SignedCollar.signed c τ.toHomeomorph l r p) = p at hinv
          rw [hp] at hinv
          have htarget : l (b z) ∈ d.target := by
            rw [SmoothSignedCollar.i_target]
            exact ⟨p, hp⟩
          refine ⟨seam p, ⟨p, rfl⟩, htarget, ?_⟩
          change d.symm (l (b z)) ∈ (SmoothSignedCollar.chartFour p).source
          rw [hinv, SmoothSignedCollar.chartFour_source]
          exact InteriorChart.mem_chart _ _ BoundarylessManifold.isInteriorPoint
        · rintro a ⟨y, rfl⟩ a' ⟨y', rfl⟩
          exact CollaredAtlas.seam_compat d _ _ (SmoothSignedCollar.chartFour_inv y)
            (SmoothSignedCollar.chartFour_smooth y')
        · rintro a ⟨y, rfl⟩
          exact CollaredAtlas.seam_good sl d _ (SmoothSignedCollar.chartFour_smooth y)
            (SmoothSignedCollar.chartFour_inv y)
            (SmoothSignedCollar.left_forward τ hc hl hr hcross htop)
            (SmoothSignedCollar.left_backward τ hc hl hr hcross htop sl hls hsl.subset hb.2.2.2)
        · rintro a ⟨y, rfl⟩
          exact CollaredAtlas.seam_good sr d _ (SmoothSignedCollar.chartFour_smooth y)
            (SmoothSignedCollar.chartFour_inv y)
            (SmoothSignedCollar.right_forward τ hc hl hr hcross htop)
            (SmoothSignedCollar.right_backward τ hc hl hr hcross htop sr hrs hsr.subset hb.2.2.2)
    obtain ⟨chart, manifold, dbl⟩ := existChart
    exact ⟨Q, inferInstance, t₂, sc, chart, manifold, dbl⟩

end OMA.R_mo_320319_R1_H2_R1
