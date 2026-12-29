import OMAReductions.R_mo_320319_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_320319_R1_H2_R1_H1
noncomputable section

open Set Filter Manifold
open scoped Manifold ContDiff NNReal Topology

private abbrev R (n : ℕ) := EuclideanSpace ℝ (Fin n)
private noncomputable abbrev J := (𝓡 3).prod 𝓘(ℝ, ℝ)

variable {B : Type} [TopologicalSpace B]

private def width (a : B → ℝ) : Set (B × ℝ≥0) :=
  {p | (p.2 : ℝ) < a p.1}

private theorem smooth_width [T2Space B] [SecondCountableTopology B]
    [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]
    {W : Set (B × ℝ≥0)} (hW : IsOpen W) (hzero : ∀ z : B, (z, 0) ∈ W) :
    ∃ a : C^∞⟮𝓡 3, B; 𝓘(ℝ, ℝ), ℝ⟯, (∀ z, 0 < a z) ∧ width a ⊆ W := by
  let admissible (z : B) : Set ℝ :=
    {r | 0 < r ∧ ∀ t : ℝ≥0, (t : ℝ) < r → (z, t) ∈ W}
  have hc (z : B) : Convex ℝ (admissible z) := by
    intro r hr s hs u v hu hv huv
    change 0 < u * r + v * s ∧
      ∀ t : ℝ≥0, (t : ℝ) < u * r + v * s → (z, t) ∈ W
    have hr' : 0 < r := hr.1
    have hs' : 0 < s := hs.1
    constructor
    · by_cases h : u = 0
      · have : v = 1 := by linarith
        simpa [h, this] using hs'
      · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hu (Ne.symm h)) hr')
          (mul_nonneg hv hs'.le)
    · intro t ht
      by_cases h : r ≤ s
      · apply hs.2 t
        exact ht.trans_le (by nlinarith [mul_nonneg hu (sub_nonneg.mpr h)])
      · apply hr.2 t
        exact ht.trans_le (by nlinarith [mul_nonneg hv (sub_nonneg.mpr (le_of_not_ge h))])
  have hl (z : B) : ∃ r : ℝ, ∀ᶠ y in 𝓝 z, r ∈ admissible y := by
    obtain ⟨U, hU, V, hV, huv⟩ := mem_nhds_prod_iff.mp (hW.mem_nhds (hzero z))
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨r, mem_of_superset hU ?_⟩
    intro y hy
    refine ⟨hr, fun t ht => huv ⟨hy, hrV ?_⟩⟩
    simpa [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg t.coe_nonneg] using ht
  letI := ChartedSpace.locallyCompactSpace (R 3) B
  obtain ⟨a, ha⟩ :=
    exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞)) (𝓡 3) hc hl
  exact ⟨a, fun z => (ha z).1, fun p hp => (ha p.1).2 p.2 hp⟩

private def expand (a : B → ℝ) (p : B × ℝ) : B × ℝ :=
  (p.1, p.2 / (a p.1 - p.2))

private def compress (a : B → ℝ) (p : B × ℝ) : B × ℝ :=
  (p.1, a p.1 * p.2 / (1 + p.2))

private theorem expand_nonneg (a : B → ℝ) {p : B × ℝ}
    (hp : 0 ≤ p.2) (hpa : p.2 < a p.1) : 0 ≤ (expand a p).2 :=
  div_nonneg hp (sub_nonneg.mpr hpa.le)

private theorem compress_nonneg (a : B → ℝ) {p : B × ℝ}
    (ha : 0 ≤ a p.1) (hp : 0 ≤ p.2) : 0 ≤ (compress a p).2 :=
  div_nonneg (mul_nonneg ha hp) (by linarith)

private theorem compress_lt (a : B → ℝ) {p : B × ℝ}
    (ha : 0 < a p.1) (hp : 0 ≤ p.2) : (compress a p).2 < a p.1 := by
  change a p.1 * p.2 / (1 + p.2) < a p.1
  apply (div_lt_iff₀ (by linarith)).mpr
  linarith

private theorem compress_expand (a : B → ℝ) {p : B × ℝ}
    (ha : 0 < a p.1) (hpa : p.2 < a p.1) : compress a (expand a p) = p := by
  refine Prod.ext (by rfl) ?_
  have hn : a p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hpa.ne'
  have hd : 1 + p.2 / (a p.1 - p.2) ≠ 0 := by
    intro h
    field_simp [hn] at h
    linarith
  change a p.1 * (p.2 / (a p.1 - p.2)) / (1 + p.2 / (a p.1 - p.2)) = p.2
  rw [div_eq_iff hd, ← mul_div_assoc]
  field_simp [hn]
  <;> ring

private theorem expand_compress (a : B → ℝ) {p : B × ℝ}
    (ha : 0 < a p.1) (hp : 0 ≤ p.2) : expand a (compress a p) = p := by
  refine Prod.ext (by rfl) ?_
  have hd : 1 + p.2 ≠ 0 := by linarith
  have hn : a p.1 - a p.1 * p.2 / (1 + p.2) ≠ 0 :=
    sub_ne_zero.mpr (compress_lt a ha hp).ne'
  change (a p.1 * p.2 / (1 + p.2)) / (a p.1 - a p.1 * p.2 / (1 + p.2)) = p.2
  rw [div_eq_iff hn]
  field_simp [hd]
  <;> ring

private def includeRay (p : B × ℝ≥0) : B × ℝ := (p.1, (p.2 : ℝ))
private noncomputable def restrictRay (p : B × ℝ) : B × ℝ≥0 := (p.1, p.2.toNNReal)

private theorem include_restrict {p : B × ℝ} (hp : 0 ≤ p.2) :
    includeRay (restrictRay p) = p := Prod.ext rfl (Real.coe_toNNReal _ hp)

private theorem restrict_include (p : B × ℝ≥0) :
    restrictRay (includeRay p) = p := Prod.ext rfl Real.toNNReal_coe

private noncomputable def rescale (a : B → ℝ) (ha : ∀ z, 0 < a z) (hc : Continuous a) :
    OpenPartialHomeomorph (B × ℝ≥0) (B × ℝ≥0) where
  toFun p := restrictRay (expand a (includeRay p))
  invFun p := restrictRay (compress a (includeRay p))
  source := width a
  target := univ
  map_source' _ _ := mem_univ _
  map_target' p _ := by
    have h := compress_nonneg a (p := includeRay p) (ha p.1).le p.2.coe_nonneg
    change ((compress a (includeRay p)).2.toNNReal : ℝ) < a p.1
    rw [Real.coe_toNNReal _ h]
    exact compress_lt a (p := includeRay p) (ha p.1) p.2.coe_nonneg
  left_inv' p hp := by
    rw [include_restrict (expand_nonneg a (p := includeRay p) p.2.coe_nonneg hp),
      compress_expand a (p := includeRay p) (ha p.1) hp, restrict_include]
  right_inv' p _ := by
    rw [include_restrict (compress_nonneg a (p := includeRay p) (ha p.1).le p.2.coe_nonneg),
      expand_compress a (ha p.1) p.2.coe_nonneg, restrict_include]
  open_source := isOpen_lt (NNReal.continuous_coe.comp continuous_snd) (hc.comp continuous_fst)
  open_target := isOpen_univ
  continuousOn_toFun := by
    have h₂ : ContinuousOn (fun p : B × ℝ≥0 =>
        (p.2 : ℝ) / (a p.1 - (p.2 : ℝ))) (width a) :=
      (NNReal.continuous_coe.comp continuous_snd).continuousOn.div
        ((hc.comp continuous_fst).sub (NNReal.continuous_coe.comp continuous_snd)).continuousOn
        (fun _ hp => sub_ne_zero.mpr (ne_of_gt hp))
    exact continuous_fst.continuousOn.prodMk (continuous_real_toNNReal.comp_continuousOn h₂)
  continuousOn_invFun := by
    have h := NNReal.continuous_coe.comp (continuous_snd : Continuous (Prod.snd : B × ℝ≥0 → ℝ≥0))
    have h₂ : Continuous (fun p : B × ℝ≥0 => a p.1 * (p.2 : ℝ) / (1 + (p.2 : ℝ))) :=
      ((hc.comp continuous_fst).mul h).div (continuous_const.add h)
        (fun p => ne_of_gt (by positivity))
    exact (continuous_fst.prodMk (continuous_real_toNNReal.comp h₂)).continuousOn

variable [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]

private theorem expand_smooth {a : B → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a)
    {p : B × ℝ} (hp : p.2 < a p.1) : ContMDiffAt J J ∞ (expand a) p :=
  contMDiffAt_fst.prodMk
    (contMDiffAt_snd.div₀ ((ha.contMDiffAt.comp p contMDiffAt_fst).sub contMDiffAt_snd)
      (sub_ne_zero.mpr hp.ne'))

private theorem compress_smooth {a : B → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a)
    {p : B × ℝ} (hp : -1 < p.2) : ContMDiffAt J J ∞ (compress a) p :=
  contMDiffAt_fst.prodMk
    (((ha.contMDiffAt.comp p contMDiffAt_fst).mul contMDiffAt_snd).div₀
      (contMDiffAt_const.add contMDiffAt_snd) (by linarith))

private theorem expand_derivative {a : B → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a) (ha' : ∀ z, 0 < a z)
    {p : B × ℝ} (hp : 0 ≤ p.2) (hp' : p.2 < a p.1) :
    Function.Injective (mfderiv J J (expand a) p) := by
  have hpos := expand_nonneg a hp hp'
  have hn : ∀ᶠ y : B × ℝ in 𝓝 p, y.2 < a y.1 :=
    (isOpen_lt continuous_snd (ha.continuous.comp continuous_fst)).mem_nhds hp'
  have heq : compress a ∘ expand a =ᶠ[𝓝 p] id :=
    hn.mono (fun y hy => compress_expand a (ha' y.1) hy)
  have h := mfderiv_comp p
    ((compress_smooth ha (p := expand a p) (by linarith)).mdifferentiableAt (by simp))
    ((expand_smooth ha hp').mdifferentiableAt (by simp))
  rw [heq.mfderiv_eq, mfderiv_id] at h
  intro u v huv
  have hx := congrArg (mfderiv J J (compress a) (expand a p)) huv
  exact (congrArg (fun F => F u) h).trans (hx.trans (congrArg (fun F => F v) h).symm)

variable {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    [T2Space B] [SecondCountableTopology B]

theorem normalize_collar {b : B → X} (e : OpenPartialHomeomorph X (B × ℝ≥0))
    (hb : ∀ z, b z ∈ e.source) (hz : ∀ z, e (b z) = (z, 0))
    (hf : ∀ x ∈ e.source, ContMDiffAt (𝓡∂ 4) J ∞ (includeRay ∘ e) x ∧
      Function.Injective (mfderiv (𝓡∂ 4) J (includeRay ∘ e) x))
    (hg : ContMDiffOn J (𝓡∂ 4) ∞ (e.symm ∘ restrictRay)
      {p | 0 < p.2 ∧ restrictRay p ∈ e.target}) :
    ∃ c : OpenPartialHomeomorph X (B × ℝ≥0),
      c.target = univ ∧ (∀ z, b z ∈ c.source) ∧ (∀ z, c (b z) = (z, 0)) ∧
      (∀ x ∈ c.source, ContMDiffAt (𝓡∂ 4) J ∞ (includeRay ∘ c) x ∧
        Function.Injective (mfderiv (𝓡∂ 4) J (includeRay ∘ c) x)) ∧
      ContMDiffOn J (𝓡∂ 4) ∞ (c.symm ∘ restrictRay) {p | 0 < p.2} := by
  have hzero (z : B) : (z, 0) ∈ e.target := hz z ▸ e.map_source (hb z)
  obtain ⟨a, ha, haw⟩ := smooth_width e.open_target hzero
  let s := rescale a ha a.contMDiff.continuous
  let c := e.trans s
  refine ⟨c, ?_, ?_, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_target]
    change univ ∩ s.symm ⁻¹' e.target = univ
    exact eq_univ_of_forall fun p => ⟨mem_univ _, haw (s.map_target (mem_univ p))⟩
  · intro z
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hb z, ?_⟩
    change e (b z) ∈ width a
    rw [hz]
    exact ha z
  · intro z
    change s (e (b z)) = _
    rw [hz]
    simp [s, rescale, restrictRay, expand, includeRay]
  · intro x hx
    have hx' : x ∈ e.source ∩ e ⁻¹' width a := by
      rw [show c.source = e.source ∩ e ⁻¹' width a from OpenPartialHomeomorph.trans_source e s] at hx
      exact hx
    have heq : includeRay ∘ c =ᶠ[𝓝 x] expand a ∘ includeRay ∘ e := by
      filter_upwards [c.open_source.mem_nhds hx] with y hy
      have hy' : y ∈ e.source ∩ e ⁻¹' width a := by
        rw [show c.source = e.source ∩ e ⁻¹' width a from OpenPartialHomeomorph.trans_source e s] at hy
        exact hy
      exact include_restrict (expand_nonneg a (p := includeRay (e y)) (e y).2.coe_nonneg hy'.2)
    have hs := expand_smooth a.contMDiff (p := includeRay (e x)) hx'.2
    have hd := expand_derivative a.contMDiff ha (p := includeRay (e x)) (e x).2.coe_nonneg hx'.2
    have hfx := hf x hx'.1
    refine ⟨(hs.comp x hfx.1).congr_of_eventuallyEq heq, ?_⟩
    rw [heq.mfderiv_eq, mfderiv_comp x (hs.mdifferentiableAt (by simp))
      (hfx.1.mdifferentiableAt (by simp))]
    exact hd.comp hfx.2
  · intro p hp
    change 0 < p.2 at hp
    have hcp : 0 < (compress a p).2 := div_pos (mul_pos (ha p.1) hp) (by linarith)
    have hmp : restrictRay (compress a p) ∈ e.target := haw (by
      change ((compress a p).2.toNNReal : ℝ) < a p.1
      rw [Real.coe_toNNReal _ hcp.le]
      exact compress_lt a (ha p.1) hp.le)
    have he : IsOpen {p : B × ℝ | 0 < p.2 ∧ restrictRay p ∈ e.target} :=
      (isOpen_lt continuous_const continuous_snd).inter
        (e.open_target.preimage (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
    have hgs := (hg _ ⟨hcp, hmp⟩).contMDiffAt (he.mem_nhds ⟨hcp, hmp⟩)
    have heq : c.symm ∘ restrictRay =ᶠ[𝓝 p] (e.symm ∘ restrictRay) ∘ compress a := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hp] with q hq
      change 0 < q.2 at hq
      have hq' : includeRay (restrictRay q) = q := include_restrict hq.le
      change e.symm (restrictRay (compress a (includeRay (restrictRay q)))) =
        e.symm (restrictRay (compress a q))
      rw [hq']
    exact ((hgs.comp p (compress_smooth a.contMDiff (by linarith))).congr_of_eventuallyEq
      heq).contMDiffWithinAt

end

end OMA.P_mo_320319_R1_H2_R1_H1


namespace OMA.P_mo_320319_R1_H2_R1_H1

open Set Function Filter Manifold Topology
open scoped ContDiff Manifold Topology NNReal

private abbrev BaseModel := EuclideanSpace ℝ (Fin 3)

theorem globalize_collar {X B : Type} [TopologicalSpace X] [Nonempty X]
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [ChartedSpace (BaseModel) B] [IsManifold (𝓡 3) ∞ B]
    (b : B → X) (hb : Continuous b)
    (F : X → B × ℝ≥0) (hF : ∀ z, F (b z) = (z, 0))
    (hlocal : ∀ z, ∃ U : Set X, b z ∈ U ∧ IsOpen U ∧ IsOpenEmbedding (U.domRestrict F)) :
    ∃ e : OpenPartialHomeomorph X (B × ℝ≥0),
      (∀ z, b z ∈ e.source) ∧ EqOn e F e.source := by
  classical
  choose U hzU hoU heU using hlocal
  let S := ⋃ z, U z
  have hS : IsOpen S := isOpen_iUnion hoU
  have hUS (z) : U z ⊆ S := subset_iUnion U z
  have hcont : ContinuousOn F S := by
    apply (continuousOn_iUnion_iff_of_isOpen hoU).mpr
    intro z
    exact continuousOn_iff_continuous_domRestrict.mpr (heU z).continuous
  let g : S → B := fun x => (F x).1
  have hgc : Continuous g :=
    continuous_fst.comp (continuousOn_iff_continuous_domRestrict.mp hcont)
  have : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace (BaseModel) B
  obtain ⟨ι, f, hf⟩ := SmoothBumpCovering.exists_isSubordinate (𝓡 3) isClosed_univ
    (U := fun z => b ⁻¹' U z) fun z _ => ((hoU z).preimage hb).mem_nhds (hzU z)
  let K (i : ι) := tsupport (f i)
  have hK (i : ι) : IsClosed (K i) := isClosed_closure
  have hcov (z : B) : ∃ i, z ∈ K i := by
    let i := f.ind z (mem_univ z)
    have h : f i z = 1 := (f.eventuallyEq_one z (mem_univ z)).self_of_nhds
    exact ⟨i, subset_closure (show f i z ≠ 0 by rw [h]; exact one_ne_zero)⟩
  let D (i : ι) : Set S := g ⁻¹' K i \ Subtype.val ⁻¹' U (f.c i)
  have hD : IsClosed (⋃ i, D i) :=
    ((f.locallyFinite.closure.preimage_continuous hgc).subset (fun _ => sdiff_subset)).isClosed_iUnion
      fun i => ((hK i).preimage hgc).inter ((hoU _).preimage continuous_subtype_val).isClosed_compl
  let W : Set X := Subtype.val '' (⋃ i, D i)ᶜ
  have hW : IsOpen W := hS.isOpenEmbedding_subtypeVal.isOpenMap _ hD.isOpen_compl
  have hWS : W ⊆ S := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hWu {x : X} (hx : x ∈ W) {i : ι} (hi : (F x).1 ∈ K i) : x ∈ U (f.c i) := by
    obtain ⟨y, hy, rfl⟩ := hx
    by_contra hn
    exact hy (mem_iUnion.mpr ⟨i, hi, hn⟩)
  have hbW (z : B) : b z ∈ W := by
    refine ⟨⟨b z, hUS z (hzU z)⟩, ?_, rfl⟩
    intro hz
    obtain ⟨i, hi, hn⟩ := mem_iUnion.mp hz
    exact hn (hf i (show z ∈ K i by simpa [g, hF z] using hi))
  have hinj : InjOn F W := by
    intro x hx y hy he
    obtain ⟨i, hi⟩ := hcov (F x).1
    have hx' := hWu hx hi
    have hy' := hWu hy (he ▸ hi)
    exact congrArg Subtype.val ((heU (f.c i)).injective
      (show (U (f.c i)).domRestrict F ⟨x, hx'⟩ = (U (f.c i)).domRestrict F ⟨y, hy'⟩ from he))
  have hopen (A : Set W) (hA : IsOpen A) : IsOpen (W.domRestrict F '' A) := by
    let T : Set X := Subtype.val '' A
    have hT : IsOpen T := hW.isOpenEmbedding_subtypeVal.isOpenMap _ hA
    have eq : W.domRestrict F '' A = ⋃ z, (U z).domRestrict F '' (Subtype.val ⁻¹' T) := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨z, hz⟩ := mem_iUnion.mp (hWS x.property)
        exact mem_iUnion.mpr ⟨z, ⟨⟨x.val, hz⟩, ⟨x, hx, rfl⟩, rfl⟩⟩
      · rintro hp
        obtain ⟨z, x, ⟨y, hy, he⟩, rfl⟩ := mem_iUnion.mp hp
        exact ⟨y, hy, congrArg F he⟩
    rw [eq]
    exact isOpen_iUnion fun z => (heU z).isOpenMap _ (hT.preimage continuous_subtype_val)
  have hEmb : IsOpenEmbedding (W.domRestrict F) :=
    .of_continuous_injective_isOpenMap (continuousOn_iff_continuous_domRestrict.mp (hcont.mono hWS))
      (fun x y h => Subtype.ext (hinj x.property y.property h)) hopen
  let e : OpenPartialHomeomorph X (B × ℝ≥0) := {
    toFun := F
    invFun := fun y => if h : y ∈ range (W.domRestrict F) then
      (hEmb.isEmbedding.toHomeomorph.symm ⟨y, h⟩).val else Classical.choice ‹Nonempty X›
    source := W
    target := range (W.domRestrict F)
    map_source' := fun x hx => ⟨⟨x, hx⟩, rfl⟩
    map_target' := fun y hy => by simpa only [dif_pos hy] using
      (hEmb.isEmbedding.toHomeomorph.symm ⟨y, hy⟩).property
    left_inv' := fun x hx => by
      simp only [dif_pos (show F x ∈ range (W.domRestrict F) from ⟨⟨x, hx⟩, rfl⟩)]
      exact congrArg Subtype.val (hEmb.isEmbedding.toHomeomorph.symm_apply_apply ⟨x, hx⟩)
    right_inv' := fun y hy => by
      simp only [dif_pos hy]
      exact congrArg Subtype.val (hEmb.isEmbedding.toHomeomorph.apply_symm_apply ⟨y, hy⟩)
    open_source := hW
    open_target := hEmb.isOpen_range
    continuousOn_toFun := hcont.mono hWS
    continuousOn_invFun := continuousOn_iff_continuous_domRestrict.mpr (by
      convert continuous_subtype_val.comp hEmb.isEmbedding.toHomeomorph.symm.continuous using 1
      funext p
      change (if h : p.val ∈ range (W.domRestrict F) then
        (hEmb.isEmbedding.toHomeomorph.symm ⟨p.val, h⟩).val else Classical.choice ‹Nonempty X›) = _
      simp only [dif_pos p.property, Subtype.eta]; rfl) }
  exact ⟨e, hbW, fun _ _ => rfl⟩

end OMA.P_mo_320319_R1_H2_R1_H1


namespace OMA.P_mo_320319_R1_H2_R1_H1

open Filter Set Function Topology
open scoped Topology NNReal

noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private def push (v : E) : ℝ →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight v

private def flat (l : E →L[ℝ] ℝ) (v : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (push v).comp l

private def above (l : E →L[ℝ] ℝ) (v : E) (x : E) : E :=
  flat l v x + push v (max (l x) 0)

private def reflect (l : E →L[ℝ] ℝ) (v : E) (x : E) : E :=
  flat l v x + push v (max (-l x) 0)

private theorem flat_apply (l : E →L[ℝ] ℝ) (v x : E) :
    flat l v x = x - l x • v := rfl

private theorem flat_mem (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) (x : E) :
    l (flat l v x) = 0 := by
  simp [flat_apply, hv]

private theorem above_mem (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) (x : E) :
    0 ≤ l (above l v x) := by
  change 0 ≤ l (flat l v x + max (l x) 0 • v)
  simp [flat_mem l v hv, hv]

private theorem reflect_mem (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) (x : E) :
    0 ≤ l (reflect l v x) := by
  change 0 ≤ l (flat l v x + max (-l x) 0 • v)
  simp [flat_mem l v hv, hv]

private theorem above_lipschitz (l : E →L[ℝ] ℝ) (v : E) :
    ∃ K : ℝ≥0, LipschitzWith K (above l v) := by
  exact ⟨_, (flat l v).lipschitz.add
    ((push v).lipschitz.comp (by simpa only [max_comm] using l.lipschitz.const_max 0))⟩

private theorem reflect_lipschitz (l : E →L[ℝ] ℝ) (v : E) :
    ∃ K : ℝ≥0, LipschitzWith K (reflect l v) := by
  have hl : LipschitzWith ‖l‖₊ (fun x => -l x) := l.lipschitz.neg
  exact ⟨_, (flat l v).lipschitz.add
    ((push v).lipschitz.comp (by simpa only [max_comm] using hl.const_max 0))⟩

private theorem add_clamps (l : E →L[ℝ] ℝ) (v x : E) :
    above l v x + flat l v x - reflect l v x = x := by
  by_cases h : 0 ≤ l x
  · simp only [above, reflect, max_eq_left h, max_eq_right (neg_nonpos.mpr h),
      map_zero, add_zero, flat_apply]
    change (x - l x • v + l x • v) + (x - l x • v) - (x - l x • v) = x
    abel
  · have h' := le_of_not_ge h
    simp only [above, reflect, max_eq_right h', max_eq_left (neg_nonneg.mpr h'),
      map_zero, add_zero, map_neg, flat_apply]
    change (x - l x • v) + (x - l x • v) - (x - l x • v + -(l x • v)) = x
    abel

private def extendHalf (l : E →L[ℝ] ℝ) (v : E) (f : E → F) (x : E) : F :=
  f (above l v x) + f (flat l v x) - f (reflect l v x)

private theorem extendHalf_eq (l : E →L[ℝ] ℝ) (v : E) (f : E → F) {x : E}
    (hx : 0 ≤ l x) : extendHalf l v f x = f x := by
  simp only [extendHalf, above, reflect, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx),
    map_zero, add_zero, add_sub_cancel_right]
  congr 1
  change x - l x • v + l x • v = x
  abel

private theorem extendHalf_strict (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    {f : E → F} {d : E → E →L[ℝ] F} {x : E} (hx : l x = 0)
    (hd : ∀ᶠ y in 𝓝[{y | 0 ≤ l y}] x, HasFDerivWithinAt f (d y) {y | 0 ≤ l y} y)
    (hc : ContinuousWithinAt d {y | 0 ≤ l y} x) :
    HasStrictFDerivAt (extendHalf l v f) (d x) x := by
  let H : Set E := {y | 0 ≤ l y}
  let L := d x
  let g : E → F := fun y => f y - L y
  have hD : ∀ᶠ y in 𝓝[H] x, HasFDerivWithinAt g (d y - L) H y :=
    hd.mono (fun y hy => hy.sub L.hasFDerivWithinAt)
  have hC : ContinuousWithinAt (fun y => d y - L) H x := hc.sub continuousWithinAt_const
  have hH : Convex ℝ H := convex_halfSpace_ge l.toLinearMap.isLinear 0
  obtain ⟨Ka, ha⟩ := above_lipschitz l v
  obtain ⟨Kr, hr⟩ := reflect_lipschitz l v
  let Kz := ‖flat l v‖₊
  have hz : LipschitzWith Kz (flat l v) := (flat l v).lipschitz
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hcp
  let C : ℝ := (Ka : ℝ) + Kz + Kr + 1
  have hCpos : 0 < C := by dsimp [C]; positivity
  let k : ℝ≥0 := ⟨c / C, (div_pos hcp hCpos).le⟩
  have hk : ‖d x - L‖₊ < k := by
    change ‖d x - d x‖₊ < k
    rw [sub_self, nnnorm_zero]
    exact div_pos hcp hCpos
  obtain ⟨T, hT, hlip⟩ :=
    hH.exists_nhdsWithin_lipschitzOnWith_of_hasFDerivWithinAt_of_nnnorm_lt hD hC k hk
  have hnear (m : E → E) (hm : Continuous m) (hmx : m x = x) (hmH : ∀ y, m y ∈ H) :
      ∀ᶠ y in 𝓝 x, m y ∈ T := by
    have ht : Tendsto m (𝓝 x) (𝓝[H] x) := by
      rw [nhdsWithin, tendsto_inf]
      refine ⟨?_, tendsto_principal.mpr (Eventually.of_forall hmH)⟩
      have h : Tendsto m (𝓝 x) (𝓝 (m x)) := hm.continuousAt
      rwa [hmx] at h
    exact ht.eventually hT
  have hza : flat l v x = x := by simp [flat_apply, hx]
  have haa : above l v x = x := by simp [above, hx, hza]
  have hra : reflect l v x = x := by simp [reflect, hx, hza]
  have hnA := hnear (above l v) ha.continuous haa (above_mem l v hv)
  have hnR := hnear (reflect l v) hr.continuous hra (reflect_mem l v hv)
  have hnZ := hnear (flat l v) hz.continuous hza (fun y => (flat_mem l v hv y).ge)
  have hdif (m : E → E) {M : ℝ≥0} (hm : LipschitzWith M m) {p q : E}
      (hp : m p ∈ T) (hq : m q ∈ T) :
      ‖g (m p) - g (m q)‖ ≤ (k : ℝ) * ((M : ℝ) * ‖p - q‖) := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (hlip.dist_le_mul _ hp _ hq).trans
      (mul_le_mul_of_nonneg_left (hm.dist_le_mul p q) k.coe_nonneg)
  have hp₁ : Tendsto (Prod.fst : E × E → E) (𝓝 (x,x)) (𝓝 x) := continuous_fst.continuousAt
  have hp₂ : Tendsto (Prod.snd : E × E → E) (𝓝 (x,x)) (𝓝 x) := continuous_snd.continuousAt
  filter_upwards [hp₁.eventually hnA, hp₁.eventually hnR, hp₁.eventually hnZ,
    hp₂.eventually hnA, hp₂.eventually hnR, hp₂.eventually hnZ] with p pa pr pz qa qr qz
  have hEq (y : E) : extendHalf l v f y - L y =
      g (above l v y) + g (flat l v y) - g (reflect l v y) := by
    have hLy := congrArg L (add_clamps l v y)
    simp only [map_sub, map_add] at hLy
    rw [← hLy]
    unfold g extendHalf
    abel
  calc
    _ = ‖(extendHalf l v f p.1 - L p.1) - (extendHalf l v f p.2 - L p.2)‖ := by
      rw [map_sub]
      congr 1
      abel
    _ = ‖(g (above l v p.1) - g (above l v p.2) + (g (flat l v p.1) - g (flat l v p.2))) -
        (g (reflect l v p.1) - g (reflect l v p.2))‖ := by
      rw [hEq, hEq]
      congr 1
      abel
    _ ≤ (k : ℝ) * ((Ka : ℝ) * ‖p.1 - p.2‖) + (k : ℝ) * ((Kz : ℝ) * ‖p.1 - p.2‖) +
        (k : ℝ) * ((Kr : ℝ) * ‖p.1 - p.2‖) :=
      (norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (hdif _ ha pa qa) (hdif _ hz pz qz)))
        (hdif _ hr pr qr))
    _ ≤ c * ‖p.1 - p.2‖ := by
      have h : (k : ℝ) * C = c := div_mul_cancel₀ c hCpos.ne'
      dsimp [C] at h
      nlinarith [mul_nonneg k.coe_nonneg (norm_nonneg (p.1 - p.2)),
        congrArg (fun t : ℝ => t * ‖p.1 - p.2‖) h]

private theorem halfspace_sign (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (m : F →L[ℝ] ℝ) {f : E → F} {x : E} (hx : l x = 0)
    (hs : ∀ᶠ y in 𝓝[{y | 0 ≤ l y}] x, 0 ≤ m (f y) ∧ (m (f y) = 0 ↔ l y = 0)) :
    ∀ᶠ y in 𝓝 x, 0 ≤ m (extendHalf l v f y) ↔ 0 ≤ l y := by
  have hn (g : E → E) (hg : Continuous g) (hgx : g x = x) (hgl : ∀ y, 0 ≤ l (g y)) :
      ∀ᶠ y in 𝓝 x, 0 ≤ m (f (g y)) ∧ (m (f (g y)) = 0 ↔ l (g y) = 0) := by
    have ht : Tendsto g (𝓝 x) (𝓝[{y | 0 ≤ l y}] x) := by
      rw [nhdsWithin, tendsto_inf]
      refine ⟨?_, tendsto_principal.mpr (Eventually.of_forall hgl)⟩
      have h : Tendsto g (𝓝 x) (𝓝 (g x)) := hg.continuousAt
      rwa [hgx] at h
    exact ht.eventually hs
  have hzx : flat l v x = x := by simp [flat_apply, hx]
  obtain ⟨_, ha⟩ := above_lipschitz l v
  obtain ⟨_, hr⟩ := reflect_lipschitz l v
  have hnA := hn (above l v) ha.continuous (by simp [above, hx, hzx]) (above_mem l v hv)
  have hnR := hn (reflect l v) hr.continuous (by simp [reflect, hx, hzx]) (reflect_mem l v hv)
  have hnZ := hn (flat l v) (flat l v).continuous hzx (fun y => (flat_mem l v hv y).ge)
  filter_upwards [hnA, hnR, hnZ] with y hA hR hZ
  by_cases hy : 0 ≤ l y
  · have h : above l v y = y := by
      simp only [above, max_eq_left hy]
      change y - l y • v + l y • v = y
      abel
    rw [h] at hA
    exact iff_of_true (extendHalf_eq l v f hy ▸ hA.1) hy
  · have hA' : above l v y = flat l v y := by simp [above, max_eq_right (le_of_not_ge hy)]
    have hR' : l (reflect l v y) = -l y := by
      change l (flat l v y + max (-l y) 0 • v) = -l y
      simp [flat_mem l v hv, hv, max_eq_left (by linarith [lt_of_not_ge hy] : 0 ≤ -l y)]
    have hZ' := hZ.2.mpr (flat_mem l v hv y)
    have hnR : m (f (reflect l v y)) ≠ 0 := by
      intro h
      have h' := hR.2.mp h
      rw [hR'] at h'
      linarith [lt_of_not_ge hy]
    have hr' := lt_of_le_of_ne hR.1 (Ne.symm hnR)
    suffices m (extendHalf l v f y) < 0 from iff_of_false (not_le_of_gt this) hy
    simp only [extendHalf, map_sub, map_add, hA', hZ']
    linarith

theorem local_halfspace_inverse [CompleteSpace E]
    (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) (m : F →L[ℝ] ℝ)
    {f : E → F} {x : E} (hx : l x = 0) {L : E ≃L[ℝ] F}
    (hf : ContDiffWithinAt ℝ 1 f {y | 0 ≤ l y} x)
    (hL : fderivWithin ℝ f {y | 0 ≤ l y} x = L.toContinuousLinearMap)
    (hdiff : UniqueDiffOn ℝ {y | 0 ≤ l y})
    (hs : ∀ᶠ y in 𝓝[{y | 0 ≤ l y}] x, 0 ≤ m (f y) ∧ (m (f y) = 0 ↔ l y = 0)) :
    ∃ e : OpenPartialHomeomorph E F, x ∈ e.source ∧
      (∀ y ∈ e.source, 0 ≤ m (e y) ↔ 0 ≤ l y) ∧
      EqOn e f (e.source ∩ {y | 0 ≤ l y}) := by
  have hc := hf.continuousWithinAt_fderivWithin hdiff (by simp) (show 0 ≤ l x by rw [hx])
  have hx' : x ∈ {y | 0 ≤ l y} := by exact hx.ge
  obtain ⟨T, hT, hxT, hTf⟩ := hf.contDiffOn' le_rfl (by simp)
  rw [insert_eq_of_mem hx'] at hTf
  have ht : ∀ᶠ y in 𝓝[{y | 0 ≤ l y}] x,
      HasFDerivWithinAt f (fderivWithin ℝ f {y | 0 ≤ l y} y) {y | 0 ≤ l y} y := by
    have hn : {y | 0 ≤ l y} ∩ T ∈ 𝓝[{y | 0 ≤ l y}] x :=
      inter_mem_nhdsWithin _ (hT.mem_nhds hxT)
    filter_upwards [hn] with y hy
    exact ((hTf y hy).differentiableWithinAt (by simp) |>.mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (hT.mem_nhds hy.2))).hasFDerivWithinAt
  have hstrict := extendHalf_strict l v hv hx ht hc
  rw [hL] at hstrict
  let e := hstrict.toOpenPartialHomeomorph (extendHalf l v f)
  obtain ⟨S, hSign, hS, hxS⟩ := eventually_nhds_iff.mp (halfspace_sign l v hv m hx hs)
  refine ⟨e.restrOpen S hS, ⟨hstrict.mem_toOpenPartialHomeomorph_source, hxS⟩, ?_, ?_⟩
  · intro y hy
    exact hSign y hy.2
  · intro y hy
    exact extendHalf_eq l v f hy.2

end

end OMA.P_mo_320319_R1_H2_R1_H1

namespace OMA.P_mo_320319_R1_H2_R1_H1

open Set Filter Function Topology Manifold WithLp
open scoped Manifold ContDiff NNReal Topology

noncomputable section

private abbrev I := (𝓡∂ 4)
private abbrev M4 := EuclideanHalfSpace 4
private abbrev V := R 3 × ℝ
private abbrev l0 : R 4 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0
private abbrev m0 : V →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (R 3) ℝ

private theorem halfRange : range I = {y : R 4 | 0 ≤ l0 y} :=
  range_modelWithCornersEuclideanHalfSpace 4

private theorem l0_const : l0 (toLp 2 (fun _ : Fin 4 => (1 : ℝ))) = 1 := rfl

private def halfChart (e : OpenPartialHomeomorph (R 4) V)
    (he : ∀ y ∈ e.source, 0 ≤ (e y).2 ↔ 0 ≤ l0 y) :
    OpenPartialHomeomorph M4 (R 3 × ℝ≥0) where
  toFun y := restrictRay (e (I y))
  invFun p := I.symm (e.symm (includeRay p))
  source := I ⁻¹' e.source
  target := includeRay ⁻¹' e.target
  map_source' y hy := by
    change includeRay (restrictRay (e (I y))) ∈ e.target
    rw [include_restrict ((he _ hy).mpr y.property)]
    exact e.map_source hy
  map_target' p hp := by
    change I (I.symm (e.symm (includeRay p))) ∈ e.source
    have hx := e.map_target hp
    have h0 : 0 ≤ l0 (e.symm (includeRay p)) := (he _ hx).mp (by
      rw [e.right_inv hp]
      exact p.2.coe_nonneg)
    rw [I.right_inv (halfRange.symm ▸ h0)]
    exact hx
  left_inv' y hy := by
    change I.symm (e.symm (includeRay (restrictRay (e (I y))))) = y
    rw [include_restrict ((he _ hy).mpr y.property), e.left_inv hy, I.left_inv]
  right_inv' p hp := by
    change restrictRay (e (I (I.symm (e.symm (includeRay p))))) = p
    have h0 : 0 ≤ l0 (e.symm (includeRay p)) := (he _ (e.map_target hp)).mp (by
      rw [e.right_inv hp]
      exact p.2.coe_nonneg)
    rw [I.right_inv (halfRange.symm ▸ h0), e.right_inv hp, restrict_include]
  open_source := e.open_source.preimage I.continuous
  open_target := e.open_target.preimage (continuous_fst.prodMk (NNReal.continuous_coe.comp continuous_snd))
  continuousOn_toFun :=
    (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)).comp_continuousOn
      (e.continuousOn.comp I.continuous.continuousOn (fun _ h => h))
  continuousOn_invFun := by
    apply I.continuousOn_symm.comp (e.continuousOn_symm.comp
      (continuous_fst.prodMk (NNReal.continuous_coe.comp continuous_snd)).continuousOn (fun _ h => h))
    intro p hp
    change e.symm (includeRay p) ∈ range I
    rw [halfRange]
    exact (he _ (e.map_target hp)).mp (by rw [e.right_inv hp]; exact p.2.coe_nonneg)

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    [ChartedSpace M4 X] [IsManifold I ∞ X]
    [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]

private def baseChart (z : B) : OpenPartialHomeomorph (B × ℝ≥0) (R 3 × ℝ≥0) :=
  (chartAt (R 3) z).prod (OpenPartialHomeomorph.refl ℝ≥0)

private theorem written_chart {F : X → B × ℝ} {x y : X} (hy : y ∈ (chartAt M4 x).source) :
    writtenInExtChartAt I J x F (I (chartAt M4 x y)) =
      ((chartAt (R 3) (F x).1) (F y).1, (F y).2) := by
  have h := (extChartAt I x).left_inv (show y ∈ (extChartAt I x).source by
    rwa [extChartAt_source])
  change (extChartAt J (F x)) (F ((extChartAt I x).symm (extChartAt I x y))) = _
  rw [h]
  rfl

theorem boundary_local_collar {F : X → B × ℝ} {x : X} (hx : I.IsBoundaryPoint x)
    (hf : ContMDiffAt I J ∞ F x) (hfd : Injective (mfderiv I J F x))
    (hs : ∀ᶠ y in 𝓝 x, 0 ≤ (F y).2 ∧ ((F y).2 = 0 ↔ I.IsBoundaryPoint y)) :
    ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ IsOpenEmbedding (U.domRestrict (restrictRay ∘ F)) := by
  let ξ := extChartAt I x x
  let G := writtenInExtChartAt I J x F
  have hξ : l0 ξ = 0 := by
    change ξ ∈ frontier (range I) at hx
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hx
    exact hx.symm
  have hG : ContDiffWithinAt ℝ ∞ G {y | 0 ≤ l0 y} ξ := by
    rw [← halfRange]
    exact (contMDiffAt_iff.mp hf).2
  let D : R 4 →L[ℝ] V := mfderiv I J F x
  let L := (LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap hfd (by
    simp [V, R, Module.finrank_prod, finrank_euclideanSpace])).toContinuousLinearEquiv
  have hL : fderivWithin ℝ G {y | 0 ≤ l0 y} ξ = L.toContinuousLinearMap := by
    rw [← halfRange]
    exact (if_pos (hf.mdifferentiableAt (by simp))).symm
  have hsg : ∀ᶠ y in 𝓝[{y | 0 ≤ l0 y}] ξ, 0 ≤ m0 (G y) ∧ (m0 (G y) = 0 ↔ l0 y = 0) := by
    rw [← halfRange]
    have hT : Tendsto (extChartAt I x).symm (𝓝[range I] ξ) (𝓝 x) :=
      by
        have h := (continuousAt_extChartAt_symm (I := I) x).continuousWithinAt (s := range I)
        change Tendsto (extChartAt I x).symm (𝓝[range I] ξ)
          (𝓝 ((extChartAt I x).symm ξ)) at h
        rwa [(extChartAt I x).left_inv (mem_extChartAt_source x)] at h
    have ht := hT.eventually hs
    have hmem : ∀ᶠ y in 𝓝[range I] ξ, y ∈ (extChartAt I x).target :=
      extChartAt_target_mem_nhdsWithin (I := I) x
    filter_upwards [ht, hmem] with y hy ht'
    let u := (extChartAt I x).symm y
    have hu : u ∈ (chartAt M4 x).source := by
      rw [← extChartAt_source (I := I)]
      exact (extChartAt I x).map_target ht'
    have he : extChartAt I x u = y := (extChartAt I x).right_inv ht'
    have hg : G y = ((chartAt (R 3) (F x).1) (F u).1, (F u).2) := by
      rw [← he]
      exact written_chart hu
    have hb : I.IsBoundaryPoint u ↔ l0 y = 0 := by
      rw [I.isBoundaryPoint_iff_of_mem_atlas (n := (∞ : ℕ∞ω)) (by simp) (chart_mem_atlas M4 x) hu]
      change extChartAt I x u ∈ frontier (extChartAt I x).target ↔ _
      have hq : (extChartAt I x).target =ᶠ[𝓝 (extChartAt I x u)] range I :=
        (chartAt M4 x).extend_target_eventuallyEq (I := I) hu
      have ht : extChartAt I x u ∈ (extChartAt I x).target := he.symm ▸ ht'
      have hr : extChartAt I x u ∈ range I := extChartAt_target_subset_range x ht
      rw [mem_frontier_iff_notMem_interior ht, hq.mem_interior_iff,
        ← mem_frontier_iff_notMem_interior hr, he, frontier_range_modelWithCornersEuclideanHalfSpace]
      exact eq_comm
    rw [hg]
    change 0 ≤ (F u).2 ∧ ((F u).2 = 0 ↔ l0 y = 0)
    exact ⟨hy.1, hy.2.trans hb⟩
  obtain ⟨p, hp, hpSign, hpEq⟩ := local_halfspace_inverse l0 _ l0_const m0 hξ
    (hG.of_le (by norm_num)) hL (halfRange ▸ I.uniqueDiffOn) hsg
  let u := halfChart p hpSign
  let a := baseChart (F x).1
  let c := (chartAt M4 x).trans (u.trans a.symm)
  have hF0 : 0 ≤ (F x).2 := (hs.self_of_nhds).1
  have heq (y : X) (hy : y ∈ (chartAt M4 x).source)
      (hpy : I (chartAt M4 x y) ∈ p.source) :
      u (chartAt M4 x y) = a (restrictRay (F y)) := by
    change restrictRay (p (I (chartAt M4 x y))) = _
    rw [hpEq ⟨hpy, (chartAt M4 x y).property⟩]
    change restrictRay (writtenInExtChartAt I J x F (I (chartAt M4 x y))) = _
    rw [written_chart hy]
    rfl
  have ha_x : restrictRay (F x) ∈ a.source := ⟨mem_chart_source _ _, mem_univ _⟩
  have hxC : x ∈ c.source := by
    refine ⟨mem_chart_source M4 x, hp, ?_⟩
    change u (chartAt M4 x x) ∈ a.target
    rw [heq x (mem_chart_source M4 x) hp]
    exact a.map_source ha_x
  have hh : (a.source : Set (B × ℝ≥0)) ∈ 𝓝 (restrictRay (F x)) := a.open_source.mem_nhds ha_x
  have hr : ContinuousAt (restrictRay ∘ F) x :=
    (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)).continuousAt.comp hf.continuousAt
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.mp (hr.tendsto.eventually hh)
  let U := c.source ∩ W
  have hU : IsOpen U := c.open_source.inter hWo
  refine ⟨U, ⟨hxC, hxW⟩, hU, ?_⟩
  have hce : IsOpenEmbedding (U.domRestrict c) :=
    c.isOpenEmbedding_restrict.comp (IsOpenEmbedding.inclusion inter_subset_left
      (hU.preimage continuous_subtype_val))
  convert hce using 1
  funext y
  have hy := y.property
  change restrictRay (F y.val) = a.symm (u (chartAt M4 x y.val))
  rw [heq y.val hy.1.1 hy.1.2.1]
  exact (a.left_inv (hW _ hy.2)).symm

private theorem chart_target_eventually {F : X → B × ℝ} {x : X}
    (hF : ContinuousAt F x) (hI : I.IsInteriorPoint x) :
    ∀ᶠ y in 𝓝 (extChartAt I x x), y ∈ (extChartAt I x).target ∧
      F ((extChartAt I x).symm y) ∈ (extChartAt J (F x)).source := by
  have hξ : extChartAt I x x ∈ interior (extChartAt I x).target :=
    (I.isInteriorPoint_iff_of_mem_atlas (n := (∞ : ℕ∞ω)) (by simp) (chart_mem_atlas M4 x)
      (mem_chart_source M4 x)).mp hI
  have h₁ : ∀ᶠ y in 𝓝 (extChartAt I x x), y ∈ (extChartAt I x).target :=
    mem_of_superset (isOpen_interior.mem_nhds hξ) interior_subset
  have h₂ : ContinuousAt (F ∘ (extChartAt I x).symm) (extChartAt I x x) := by
    apply ContinuousAt.comp _ (continuousAt_extChartAt_symm x)
    rwa [(extChartAt I x).left_inv (mem_extChartAt_source x)]
  have hp : (F ∘ (extChartAt I x).symm) (extChartAt I x x) ∈ (extChartAt J (F x)).source := by
    rw [comp_apply, (extChartAt I x).left_inv (mem_extChartAt_source x)]
    exact mem_extChartAt_source (F x)
  exact h₁.and (h₂.tendsto.eventually ((isOpen_extChartAt_source (F x)).mem_nhds hp))

private theorem smooth_inverse_collar {b : B → X} (hb : range b = I.boundary X)
    (e : OpenPartialHomeomorph X (B × ℝ≥0)) (he : ∀ z, b z ∈ e.source)
    (hb0 : ∀ z, e (b z) = (z, 0))
    (hf : ∀ x ∈ e.source, ContMDiffAt I J ∞ (includeRay ∘ e) x ∧
      Injective (mfderiv I J (includeRay ∘ e) x)) :
    ContMDiffOn J I ∞ (e.symm ∘ restrictRay) {p | 0 < p.2 ∧ restrictRay p ∈ e.target} := by
  intro p hp
  rcases hp with ⟨hp, hpT⟩
  let g := e.symm ∘ restrictRay
  let F := includeRay ∘ e
  let x := g p
  have hx : x ∈ e.source := e.map_target hpT
  have hFx : F x = p := by
    change includeRay (e (e.symm (restrictRay p))) = p
    rw [e.right_inv hpT, include_restrict hp.le]
  have hxI : I.IsInteriorPoint x := by
    rw [I.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hn
    obtain ⟨z, hz⟩ : x ∈ range b := hb.symm ▸ hn
    rw [← hFx, ← hz, show F (b z) = (z, 0) by simp [F, hb0, includeRay]] at hp
    exact (lt_irrefl 0 hp)
  have hfc := (hf x hx).1
  have hfd := (hf x hx).2
  let P := extChartAt I x
  let Q := extChartAt J (F x)
  let ξ := P x
  let G := writtenInExtChartAt I J x F
  let H := writtenInExtChartAt J I p g
  have hξ : ξ ∈ interior (range I) := hxI
  have hG₀ : ContDiffAt ℝ ∞ G ξ :=
    (contMDiffAt_iff.mp hfc).2.contDiffAt (mem_interior_iff_mem_nhds.mp hξ)
  let D : R 4 →L[ℝ] V := mfderiv I J F x
  let L := (LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap hfd (by
    simp [V, R, Module.finrank_prod, finrank_euclideanSpace])).toContinuousLinearEquiv
  have hL : HasFDerivAt G L.toContinuousLinearMap ξ := by
    have hd : fderivWithin ℝ G (range I) ξ = L.toContinuousLinearMap :=
      (if_pos (hfc.mdifferentiableAt (by simp))).symm
    rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hξ)] at hd
    rw [← hd]
    exact hG₀.differentiableAt (by simp) |>.hasFDerivAt
  have hstrict := hG₀.hasStrictFDerivAt' hL (by simp)
  let inv := hG₀.localInverse hL (by simp)
  have hId : H ∘ G =ᶠ[𝓝 ξ] id := by
    have hE : ∀ᶠ y in 𝓝 ξ, P.symm y ∈ e.source := (continuousAt_extChartAt_symm x).tendsto.eventually
      (by
        change e.source ∈ 𝓝 (P.symm (P x))
        rw [P.left_inv (mem_extChartAt_source x)]
        exact e.open_source.mem_nhds hx)
    filter_upwards [chart_target_eventually hfc.continuousAt hxI, hE] with y hy hyE
    have hw : Q.symm (G y) = F (P.symm y) := Q.left_inv hy.2
    have hw' : (extChartAt J p).symm (G y) = F (P.symm y) := by
      rw [← hFx]
      exact hw
    change P (e.symm (restrictRay ((extChartAt J p).symm (G y)))) = y
    rw [hw', show F (P.symm y) = includeRay (e (P.symm y)) from rfl, restrict_include,
      e.left_inv hyE, P.right_inv hy.1]
  have hInvId : inv ∘ G =ᶠ[𝓝 ξ] id := by
    have ht := hstrict.mem_toOpenPartialHomeomorph_source
    filter_upwards [(hstrict.toOpenPartialHomeomorph G).open_source.mem_nhds ht] with y hy
    exact (hstrict.toOpenPartialHomeomorph G).left_inv hy
  have hq : G ξ = extChartAt J p p := by
    change Q (F (P.symm (P x))) = _
    rw [P.left_inv (mem_extChartAt_source x)]
    simp [Q, hFx]
  have hinvSmooth := hG₀.to_localInverse hL (by simp)
  have hLoc : H =ᶠ[𝓝 (extChartAt J p p)] inv := by
    rw [← hq, ← hstrict.map_nhds_eq_of_equiv]
    exact hId.trans hInvId.symm
  have hcont : ContinuousAt g p := (e.continuousAt_symm hpT).comp
    (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)).continuousAt
  have hCD : ContDiffAt ℝ ∞ H (G ξ) := hinvSmooth.congr_of_eventuallyEq (hq.symm ▸ hLoc)
  rw [hq] at hCD
  have hg : ContMDiffAt J I ∞ g p := contMDiffAt_iff.mpr ⟨hcont, hCD.contDiffWithinAt⟩
  exact hg.contMDiffWithinAt

theorem collar_of_smooth_data {X B : Type} [TopologicalSpace X] [Nonempty X]
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [ChartedSpace M4 X] [IsManifold I ∞ X]
    [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]
    (b : B → X) (hb : Continuous b) (hbR : range b = I.boundary X)
    (F : X → B × ℝ) (S : Set X) (hS : IsOpen S)
    (hbS : ∀ z, b z ∈ S) (hbF : ∀ z, F (b z) = (z, 0))
    (hFs : ∀ x ∈ S, 0 ≤ (F x).2 ∧ ((F x).2 = 0 ↔ I.IsBoundaryPoint x))
    (hF : ∀ x ∈ S, ContMDiffAt I J ∞ F x ∧ Injective (mfderiv I J F x)) :
    ∃ c : OpenPartialHomeomorph X (B × ℝ≥0),
      c.target = univ ∧ (∀ z, b z ∈ c.source) ∧ (∀ z, c (b z) = (z, 0)) ∧
      (∀ x ∈ c.source, ContMDiffAt I J ∞ (includeRay ∘ c) x ∧
        Injective (mfderiv I J (includeRay ∘ c) x)) ∧
      ContMDiffOn J I ∞ (c.symm ∘ restrictRay) {p | 0 < p.2} := by
  have hbF' (z : B) : (restrictRay ∘ F) (b z) = (z, 0) := by
    simp [Function.comp_def, hbF z, restrictRay]
  have hl (z : B) : ∃ U : Set X, b z ∈ U ∧ IsOpen U ∧
      IsOpenEmbedding (U.domRestrict (restrictRay ∘ F)) := by
    have hz : b z ∈ range b := mem_range_self z
    rw [hbR] at hz
    have hSn : ∀ᶠ x in 𝓝 (b z), x ∈ S := hS.mem_nhds (hbS z)
    exact boundary_local_collar hz (hF _ (hbS z)).1 (hF _ (hbS z)).2 (hSn.mono hFs)
  obtain ⟨e, he, heq⟩ := globalize_collar b hb _ hbF' hl
  let c := e.restrOpen S hS
  have hc : ∀ z, b z ∈ c.source := fun z => ⟨he z, hbS z⟩
  have hzc (z : B) : c (b z) = (z, 0) := (heq (he z)).trans (hbF' z)
  have hcf (x : X) (hx : x ∈ c.source) : ContMDiffAt I J ∞ (includeRay ∘ c) x ∧
      Injective (mfderiv I J (includeRay ∘ c) x) := by
    have heq' : includeRay ∘ c =ᶠ[𝓝 x] F := by
      filter_upwards [c.open_source.mem_nhds hx] with y hy
      change includeRay (e y) = F y
      rw [heq hy.1]
      exact include_restrict (hFs y hy.2).1
    exact ⟨(hF x hx.2).1.congr_of_eventuallyEq heq', by rw [heq'.mfderiv_eq]; exact (hF x hx.2).2⟩
  exact normalize_collar c hc hzc hcf (smooth_inverse_collar hbR c hc hzc hcf)

end

end OMA.P_mo_320319_R1_H2_R1_H1

namespace OMA.P_mo_320319_R1_H2_R1_H1

open Set Filter Function Topology Manifold
open scoped Manifold ContDiff NNReal Topology

noncomputable section

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    [ChartedSpace M4 X] [IsManifold I ∞ X]
    [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]

theorem eventually_injective_mfderiv {F : X → B × ℝ} {x : X}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I J ∞ F y)
    (hd : Injective (mfderiv I J F x)) :
    ∀ᶠ y in 𝓝 x, Injective (mfderiv I J F y) := by
  let P := extChartAt I x
  let Q := extChartAt J (F x)
  let G := writtenInExtChartAt I J x F
  have H : ContDiffWithinAt ℝ ∞ G (range I) (P x) := (contMDiffAt_iff.mp hf.self_of_nhds).2
  have hCu := H.continuousWithinAt_fderivWithin I.uniqueDiffOn (by simp) (mem_range_self _)
  have hdx : Injective (fderivWithin ℝ G (range I) (P x)) := by
    have hD : MDifferentiableAt I J F x := hf.self_of_nhds.mdifferentiableAt (by simp)
    have heq : mfderiv I J F x = fderivWithin ℝ G (range I) (P x) := if_pos hD
    exact heq ▸ hd
  have hnear : ∀ᶠ p in 𝓝[range I] (P x), Injective (fderivWithin ℝ G (range I) p) :=
    hCu.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hdx)
  have hP : Tendsto P (𝓝 x) (𝓝[range I] (P x)) := (map_extChartAt_nhds (I := I) x).le
  have hQ : ∀ᶠ y in 𝓝 x, F y ∈ Q.source :=
    hf.self_of_nhds.continuousAt.tendsto.eventually ((isOpen_extChartAt_source (F x)).mem_nhds
      (mem_extChartAt_source (F x)))
  filter_upwards [hP.eventually hnear, hQ, hf, (isOpen_extChartAt_source (I := I) x).mem_nhds
    (mem_extChartAt_source (I := I) x)] with y hGy hQy hFy hPy
  have hleft : P.symm (P y) = y := P.left_inv hPy
  have hmem : P y ∈ P.target := P.map_source hPy
  have hQ' : F (P.symm (P y)) ∈ Q.source := by rwa [hleft]
  have hF' : MDifferentiableAt I J F (P.symm (P y)) := by
    rw [hleft]
    exact hFy.mdifferentiableAt (by simp)
  have hz := mdifferentiableWithinAt_extChartAt_symm hmem
  have hQd : MDifferentiableAt J 𝓘(ℝ, V) Q (F (P.symm (P y))) :=
    mdifferentiableAt_extChartAt (by
      change F (P.symm (P y)) ∈ (extChartAt J (F x)).source at hQ'
      rwa [extChartAt_source] at hQ')
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, R 4) (range I) (P y) :=
    (I.uniqueDiffOn _ ⟨chartAt M4 x y, rfl⟩).uniqueMDiffWithinAt
  have hcomp : mfderivWithin 𝓘(ℝ, R 4) 𝓘(ℝ, V) (Q ∘ F ∘ P.symm) (range I) (P y) =
      (mfderiv J 𝓘(ℝ, V) Q (F (P.symm (P y)))).comp
        ((mfderiv I J F (P.symm (P y))).comp
          (mfderivWithin 𝓘(ℝ, R 4) I P.symm (range I) (P y))) := by
    rw [mfderiv_comp_mfderivWithin (P y) hQd (hF'.comp_mdifferentiableWithinAt _ hz) hU,
      mfderiv_comp_mfderivWithin (P y) hF' hz hU]
    rfl
  rw [mfderivWithin_eq_fderivWithin] at hcomp
  change fderivWithin ℝ G (range I) (P y) = _ at hcomp
  rw [hleft] at hcomp
  have hinv := isInvertible_mfderivWithin_extChartAt_symm (I := I) hmem
  have hsur : Surjective (mfderivWithin 𝓘(ℝ, R 4) I P.symm (range I) (P y)) := hinv.surjective
  intro v w hvw
  obtain ⟨v', hv'⟩ := hsur v
  obtain ⟨w', hw'⟩ := hsur w
  have he : v' = w' := hGy (by
    rw [hcomp]
    change (mfderiv J 𝓘(ℝ, V) Q (F y))
      ((mfderiv I J F y) ((mfderivWithin 𝓘(ℝ, R 4) I P.symm (range I) (P y)) v')) =
      (mfderiv J 𝓘(ℝ, V) Q (F y))
      ((mfderiv I J F y) ((mfderivWithin 𝓘(ℝ, R 4) I P.symm (range I) (P y)) w'))
    rw [hv', hw', hvw])
  exact hv'.symm.trans (he.symm ▸ hw')

end

end OMA.P_mo_320319_R1_H2_R1_H1

namespace OMA.P_mo_320319_R1_H2_R1_H1

open Set Filter Function Topology Manifold
open scoped Manifold ContDiff NNReal Topology

noncomputable section

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    [ChartedSpace M4 X] [IsManifold I ∞ X]
    [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]

private theorem transverse_retraction (b : B → X) (r : X → B) (ρ : X → ℝ) (z : B)
    (hr : ∀ z, r (b z) = z) (hρ : ∀ z, ρ (b z) = 0)
    (hb : MDifferentiableAt (𝓡 3) I b z)
    (hrd : MDifferentiableAt I (𝓡 3) r (b z))
    (hρd : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ (b z))
    (hne : mfderiv I 𝓘(ℝ, ℝ) ρ (b z) ≠ 0) :
    Injective (mfderiv I J (fun x => (r x, ρ x)) (b z)) := by
  let A : R 4 →L[ℝ] R 3 := mfderiv I (𝓡 3) r (b z)
  let j : R 3 →L[ℝ] R 4 := mfderiv (𝓡 3) I b z
  let d : R 4 →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) ρ (b z)
  have hAj : A.comp j = ContinuousLinearMap.id ℝ (R 3) := by
    have h := mfderiv_comp z hrd hb
    have he : r ∘ b = id := funext hr
    rw [he, mfderiv_id] at h
    exact h.symm
  have hdj : d.comp j = 0 := by
    have h := mfderiv_comp z hρd hb
    have he : ρ ∘ b = fun _ => 0 := funext hρ
    rw [he, mfderiv_const] at h
    exact h.symm
  have hA (w : R 3) : A (j w) = w :=
    congrArg (fun f : R 3 →L[ℝ] R 3 => f w) hAj
  have hD (w : R 3) : d (j w) = 0 :=
    congrArg (fun f : R 3 →L[ℝ] ℝ => f w) hdj
  obtain ⟨v, hv⟩ : ∃ v, d v ≠ 0 := by
    by_contra! h
    apply hne
    exact ContinuousLinearMap.ext h
  let u : R 4 := (d v)⁻¹ • v
  have hu : d u = 1 := by simp [u, hv]
  have hsur : Surjective (A.prod d) := by
    rintro ⟨w, t⟩
    refine ⟨j (w - t • A u) + t • u, Prod.ext ?_ ?_⟩
    · change A (j (w - t • A u) + t • u) = w
      simp only [map_add, hA, map_smul, sub_add_cancel]
    · change d (j (w - t • A u) + t • u) = t
      simp [hD, hu]
  have hf : Module.finrank ℝ (R 4) = Module.finrank ℝ V := by
    simp [R, V, Module.finrank_prod, finrank_euclideanSpace]
  rw [mfderiv_prodMk hrd hρd]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).mpr hsur

theorem collar_of_retraction [Nonempty X] [T2Space B] [SecondCountableTopology B]
    (b : B → X) (hb : ContMDiff (𝓡 3) I ∞ b) (hbR : range b = I.boundary X)
    (r : X → B) (hr : ∀ z, r (b z) = z)
    (hrs : ∀ z, ∀ᶠ y in 𝓝 (b z), ContMDiffAt I (𝓡 3) ∞ r y)
    (ρ : X → ℝ) (hρs : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) (hρn : ∀ x, 0 ≤ ρ x)
    (hρz : ∀ x ∈ I.boundary X, ρ x = 0)
    (hρr : ∀ x ∈ I.boundary X, mfderiv I 𝓘(ℝ, ℝ) ρ x ≠ 0)
    (hρp : ∀ x ∈ I.boundary X, ∀ᶠ y in 𝓝 x, ρ y = 0 ↔ I.IsBoundaryPoint y) :
    ∃ c : OpenPartialHomeomorph X (B × ℝ≥0),
      c.target = univ ∧ (∀ z, b z ∈ c.source) ∧ (∀ z, c (b z) = (z, 0)) ∧
      (∀ x ∈ c.source, ContMDiffAt I J ∞ (includeRay ∘ c) x ∧
        Injective (mfderiv I J (includeRay ∘ c) x)) ∧
      ContMDiffOn J I ∞ (c.symm ∘ restrictRay) {p | 0 < p.2} := by
  let F (x : X) := (r x, ρ x)
  have hbB (z : B) : b z ∈ I.boundary X := hbR ▸ (mem_range_self z : b z ∈ range b)
  have hz (z : B) : ρ (b z) = 0 := hρz _ (hbB z)
  have hF (z : B) : ∀ᶠ x in 𝓝 (b z), ContMDiffAt I J ∞ F x :=
    (hrs z).mono (fun y hy => hy.prodMk (hρs y))
  have hD (z : B) : Injective (mfderiv I J F (b z)) :=
    transverse_retraction b r ρ z hr hz ((hb z).mdifferentiableAt (by simp))
      ((hrs z).self_of_nhds.mdifferentiableAt (by simp)) ((hρs _).mdifferentiableAt (by simp))
      (hρr _ (hbB z))
  let ok : Set X := {x | (ρ x = 0 ↔ I.IsBoundaryPoint x) ∧
    ContMDiffAt I J ∞ F x ∧ Injective (mfderiv I J F x)}
  have hS (z : B) : b z ∈ interior ok := mem_interior_iff_mem_nhds.mpr
    ((hρp _ (hbB z)).and ((hF z).and (eventually_injective_mfderiv (hF z) (hD z))))
  exact collar_of_smooth_data b hb.continuous hbR F _ isOpen_interior hS
    (fun z => Prod.ext (hr z) (hz z))
    (fun y hy => ⟨hρn y, (interior_subset hy : y ∈ ok).1⟩)
    (fun y hy => (interior_subset hy : y ∈ ok).2)

end

end OMA.P_mo_320319_R1_H2_R1_H1

namespace OMA.R_mo_320319_R1_H2_R1_H1_R1

open Set Filter Manifold OMA.S_mo_320319
open scoped Manifold ContDiff Topology

/-- A smooth retraction near the represented boundary. The map fixes the boundary and
requires smoothness only on a neighborhood. Local bijectivity, a transverse coordinate,
and an inverse are all supplied by the other arguments. -/
def H1 : Prop :=
  ∀ (X B : Type)
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace HalfSpace X] [IsManifold (𝓡∂ 4) ∞ X]
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]
    [Nonempty B] (b : B → X), IsBoundaryRealization b →
    ∃ r : X → B, (∀ z, r (b z) = z) ∧
      ∀ z, ∀ᶠ y in 𝓝 (b z), ContMDiffAt (𝓡∂ 4) (𝓡 3) ∞ r y

/-- A nonnegative smooth defining function with nonzero boundary differential. -/
def H2 : Prop :=
  ∀ (X : Type)
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace HalfSpace X] [IsManifold (𝓡∂ 4) ∞ X],
    ∃ ρ : X → ℝ, ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ x, 0 ≤ ρ x) ∧ (∀ x ∈ (𝓡∂ 4).boundary X, ρ x = 0) ∧
      (∀ x ∈ (𝓡∂ 4).boundary X, mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) ρ x ≠ 0) ∧
      ∀ x ∈ (𝓡∂ 4).boundary X, ∀ᶠ y in 𝓝 x, ρ y = 0 ↔ (𝓡∂ 4).IsBoundaryPoint y

theorem main : H1 → H2 → OMA.R_mo_320319_R1_H2_R1.H1 := by
  intro hretract hscalar X B _ _ _ _ _ _ _ _ _ _ _ b hb
  have : Nonempty X := Nonempty.map b inferInstance
  obtain ⟨r, hr, hrs⟩ := hretract X B b hb
  obtain ⟨ρ, hρs, hρn, hρz, hρr, hρp⟩ := hscalar X
  exact OMA.P_mo_320319_R1_H2_R1_H1.collar_of_retraction b hb.2.1 hb.2.2.2 r hr hrs
    ρ hρs hρn hρz hρr hρp

end OMA.R_mo_320319_R1_H2_R1_H1_R1
