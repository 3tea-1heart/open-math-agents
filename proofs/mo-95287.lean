import OMAStatements.S_mo_95287
/-
证明分为三个部分。
一、在球面上证明 Brown 的拉直结论。把嵌入球面两侧的余部各压缩到一点，
    再分别消去这两个非单点原像，得到保留赤道与两侧对应关系的同胚。
二、用重心坐标识别并集的拓扑边界。边界在每一点附近都是球面截面的锥。
    二维区域不变性先排除截面上的端点与分叉，再排除额外的连通分支。
三、在二维球面上拉直截面，沿半径延伸得到局部双侧坐标。
    在三维球面上再拉直一次，得到并集到闭半球的同胚。

下列标有 TauCeti 模块名的引理经裁剪、合并及修改，Apache 2.0 许可全文附于文件末尾。
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
https://github.com/TauCetiProject/TauCeti/tree/cd41bffcb343151b3e58c89392e206b11fe78c1c
-/

-- TauCeti.Topology.Separation.InvFunOn
noncomputable section
open Function Set Filter Topology
variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
theorem ContinuousOn.continuousOn_invFunOn_image_of_isCompact [Nonempty α] [T2Space β]
    {f : α → β} {K U : Set α} (hf : ContinuousOn f K) (hK : IsCompact K) (hUK : U ⊆ K)
    (hinj : InjOn f U) (hdisj : Disjoint (f '' (K \ U)) (f '' U)) :
    ContinuousOn (invFunOn f U) (f '' U) := by
  refine continuousOn_iff_isClosed.2 fun C hC ↦
    ⟨f '' (C ∩ K), ((hK.inter_left hC).image_of_continuousOn (hf.mono inter_subset_right)).isClosed,
      ?_⟩
  ext y
  simp only [mem_inter_iff, mem_preimage]
  refine ⟨fun ⟨hyC, hy⟩ ↦ ⟨?_, hy⟩, fun ⟨⟨k, ⟨hkC, hkK⟩, hky⟩, hy⟩ ↦ ⟨?_, hy⟩⟩
  · exact ⟨invFunOn f U y, ⟨hyC, hUK (invFunOn_mem hy)⟩, invFunOn_eq hy⟩
  · 
    have hkU : k ∈ U := by
      by_contra hkU
      exact disjoint_left.1 hdisj ⟨k, ⟨hkK, hkU⟩, hky⟩ hy
    rwa [← hky, hinj.leftInvOn_invFunOn hkU]
theorem IsCompact.exists_tendsto_of_tendsto_comp [Nonempty α] [T2Space β] {K : Set α}
    (hK : IsCompact K) {f : α → β} (hf : ContinuousOn f K) (hinj : InjOn f K) {T : Type*}
    [TopologicalSpace T] {Ω : Set T} {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → T → α}
    (hxK : ∀ i, MapsTo (x i) Ω K) {g : T → β} (hg : ContinuousOn g Ω)
    (hlim : ∀ t ∈ Ω, Tendsto (fun i ↦ f (x i t)) l (𝓝 (g t))) :
    ∃ y : T → α, ContinuousOn y Ω ∧ MapsTo y Ω K ∧ EqOn (f ∘ y) g Ω ∧
      ∀ t ∈ Ω, Tendsto (fun i ↦ x i t) l (𝓝 (y t)) := by
  have hinv := hf.continuousOn_invFunOn_image_of_isCompact hK subset_rfl hinj (by simp)
  have hgK : MapsTo g Ω (f '' K) := fun t ht ↦
    (hK.image_of_continuousOn hf).isClosed.mem_of_tendsto (hlim t ht)
      (Eventually.of_forall fun i ↦ mem_image_of_mem f (hxK i ht))
  refine ⟨invFunOn f K ∘ g, hinv.comp hg hgK, fun t ht ↦ invFunOn_mem (hgK ht),
    fun t ht ↦ invFunOn_eq (hgK ht), fun t ht ↦ ?_⟩
  refine ((hinv _ (hgK ht)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim t ht,
    Eventually.of_forall fun i ↦ mem_image_of_mem f (hxK i ht)⟩)).congr fun i ↦ ?_
  exact hinj.leftInvOn_invFunOn (hxK i ht)
theorem ContinuousOn.exists_continuousOn_injOn_lift [Nonempty α] [T1Space β] {f : α → β}
    {Q P : Set α} {y : β} {k : β → β} (hf : ContinuousOn f Q)
    (hinv : ContinuousOn (invFunOn f P) (f '' P)) (hinj : InjOn f P)
    (hQP : ∀ x ∈ Q, f x ≠ y → f x ∈ f '' P → x ∈ P) (hkc : ContinuousOn k (f '' Q))
    (hkid : k =ᶠ[𝓝[f '' Q] y] id) (hkP : ∀ x ∈ Q, f x ≠ y → k (f x) ∈ f '' P) :
    ∃ g : α → α, ContinuousOn g Q ∧ (∀ x ∈ Q, f (g x) = k (f x)) ∧
      (∀ x ∈ Q, f x = y → g x = x) ∧ (∀ x ∈ Q, f x ≠ y → g x ∈ P) ∧
      ∀ R ⊆ Q, InjOn k (f '' R) → InjOn f (R \ f ⁻¹' {y}) → InjOn g R := by
  classical
  set g : α → α := fun x ↦ if f x = y then x else invFunOn f P (k (f x))
  have hgy {x : α} (hx : f x = y) : g x = x := by simp [g, hx]
  have hg {x : α} (hx : f x ≠ y) : g x = invFunOn f P (k (f x)) := by simp [g, hx]
  have hgP {x : α} (hx : x ∈ Q) (hxy : f x ≠ y) : g x ∈ P ∧ f (g x) = k (f x) := by
    rw [hg hxy]
    exact ⟨invFunOn_mem (hkP x hx hxy), invFunOn_eq (hkP x hx hxy)⟩
  have hfg {x : α} (hx : x ∈ Q) : f (g x) = k (f x) := by
    by_cases hxy : f x = y
    · rw [hgy hxy, hxy]
      exact (hkid.eq_of_nhdsWithin ⟨x, hx, hxy⟩).symm
    · exact (hgP hx hxy).2
  refine ⟨g, fun x hx ↦ ?_, fun x hx ↦ hfg hx, fun x _ ↦ hgy, fun x hx hxy ↦ (hgP hx hxy).1,
    fun R hRQ hki hfR x hx x' hx' h ↦ ?_⟩
  · by_cases hxy : f x = y
    · 
      have hid : g =ᶠ[𝓝[Q] x] id := by
        filter_upwards [self_mem_nhdsWithin, (hf x hx).tendsto_nhdsWithin_image.eventually
          (p := fun z ↦ k z = z) (by rw [hxy]; exact hkid)] with x' hx' hk
        by_cases hx'y : f x' = y
        · exact hgy hx'y
        · rw [hg hx'y, hk, id]
          exact hinj.leftInvOn_invFunOn (hQP x' hx' hx'y (hk ▸ hkP x' hx' hx'y))
      exact continuousWithinAt_id.congr_of_eventuallyEq_of_mem hid hx
    · 
      have hcont : ContinuousWithinAt (fun x ↦ invFunOn f P (k (f x))) (Q ∩ {x | f x ≠ y}) x :=
        (hinv _ (hkP x hx hxy)).comp (f := fun x ↦ k (f x))
          ((hkc (f x) (mem_image_of_mem f hx)).comp ((hf x hx).mono inter_subset_left)
            fun x' hx' ↦ mem_image_of_mem f hx'.1)
          fun x' hx' ↦ hkP x' hx'.1 hx'.2
      exact (hcont.congr (fun x' hx' ↦ hg hx'.2) (hg hxy)).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin
          ((hf x hx).preimage_mem_nhdsWithin (isOpen_compl_singleton.mem_nhds hxy)))
  · 
    have hfx : f x = f x' := hki (mem_image_of_mem f hx) (mem_image_of_mem f hx')
      (by rw [← hfg (hRQ hx), ← hfg (hRQ hx'), h])
    by_cases hxy : f x = y
    · rwa [hgy hxy, hgy (hfx ▸ hxy)] at h
    · exact hfR ⟨hx, hxy⟩ ⟨hx', fun h ↦ hxy (hfx.trans h)⟩ hfx
theorem ContinuousOn.exists_continuousOn_injOn_mapsTo_of_mapsTo_image [T2Space β] {f : α → β}
    {K : Set α} {y : β} (hf : ContinuousOn f K) (hK : IsCompact K)
    (hinj : InjOn f (K \ f ⁻¹' {y})) {U : Set α} (hXU : K ∩ f ⁻¹' {y} ⊆ U) {k : β → β}
    (hkc : ContinuousOn k (f '' K)) (hki : InjOn k (f '' K)) (hkid : k =ᶠ[𝓝[f '' K] y] id)
    (hkN : MapsTo k (f '' K) (f '' (K ∩ U))) :
    ∃ g : α → α, ContinuousOn g K ∧ InjOn g K ∧ MapsTo g K (K ∩ U) ∧
      (∀ x ∈ K, f (g x) = k (f x)) ∧ ∀ x ∈ K, k (f x) = f x → g x = x := by
  rcases isEmpty_or_nonempty α with hα | hα
  · exact ⟨id, fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x,
      fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
  set P := K \ f ⁻¹' {y}
  have hkP (x : α) (hx : x ∈ K) (hxy : f x ≠ y) : k (f x) ∈ f '' P := by
    obtain ⟨x', hx', hx'k⟩ := hkN (mem_image_of_mem f hx)
    refine ⟨x', ⟨hx'.1, fun h ↦ hxy ?_⟩, hx'k⟩
    have hfx' : f x' = y := mem_singleton_iff.1 h
    exact hki (mem_image_of_mem f hx) (hfx' ▸ mem_image_of_mem f hx'.1)
      (hx'k.symm.trans hfx' ▸ (hkid.eq_of_nhdsWithin ⟨x', hx'.1, hfx'⟩).symm)
  have hinv : ContinuousOn (invFunOn f P) (f '' P) :=
    hf.continuousOn_invFunOn_image_of_isCompact hK sdiff_subset hinj
      (disjoint_left.2 fun _ ⟨a, ha, haz⟩ ⟨b, hb, hbz⟩ ↦
        hb.2 (hbz.trans (haz.symm.trans (not_not.1 fun h ↦ ha.2 ⟨ha.1, h⟩))))
  obtain ⟨g, hgc, hfg, hgy, hgP, hgi⟩ := hf.exists_continuousOn_injOn_lift hinv hinj
    (fun x hx hxy _ ↦ ⟨hx, hxy⟩) hkc hkid hkP
  refine ⟨g, hgc, hgi K subset_rfl hki hinj, fun x hx ↦ ?_, hfg, fun x hx hkx ↦ ?_⟩
  · by_cases hxy : f x = y
    · rw [hgy x hx hxy]
      exact ⟨hx, hXU ⟨hx, hxy⟩⟩
    obtain ⟨x', hx', hx'k⟩ := hkN (mem_image_of_mem f hx)
    have hgx := hgP x hx hxy
    have hfx' : f (g x) = f x' := (hfg x hx).trans hx'k.symm
    rw [hinj hgx ⟨hx'.1, fun h ↦ hgx.2 (by rwa [mem_preimage, hfx'])⟩ hfx']
    exact hx'
  · by_cases hxy : f x = y
    · exact hgy x hx hxy
    · exact hinj (hgP x hx hxy) ⟨hx, hxy⟩ ((hfg x hx).trans hkx)
end

-- TauCeti.Topology.Instances.Real.IcoScale
noncomputable section
open Set
namespace TauCeti
variable {ε : ℝ}
noncomputable def icoScale (hε : 0 < ε) : ↥(Ico (0 : ℝ) 1) ≃ₜ ↥(Ico (0 : ℝ) ε) where
  toFun t := ⟨ε * t, mul_nonneg hε.le t.2.1, mul_lt_of_lt_one_right hε t.2.2⟩
  invFun s := ⟨s / ε, div_nonneg s.2.1 hε.le, (div_lt_one hε).2 s.2.2⟩
  left_inv t := Subtype.ext (mul_div_cancel_left₀ _ hε.ne')
  right_inv s := Subtype.ext (mul_div_cancel₀ _ hε.ne')
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
@[simp]
theorem coe_icoScale (hε : 0 < ε) (t : ↥(Ico (0 : ℝ) 1)) : (icoScale hε t : ℝ) = ε * t :=
  (rfl)
@[simp]
theorem coe_icoScale_symm (hε : 0 < ε) (s : ↥(Ico (0 : ℝ) ε)) :
    ((icoScale hε).symm s : ℝ) = s / ε :=
  (rfl)
end TauCeti
end

-- TauCeti.Geometry.Manifold.Boundary.Collar.Global
noncomputable section
namespace TauCeti
open Set Topology
variable {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  {f : N → M} {c : N × Ico (0 : ℝ) 1 → M}
structure IsCollar (f : N → M) (c : N × Ico (0 : ℝ) 1 → M) : Prop where
  isOpenEmbedding : IsOpenEmbedding c
  apply_zero : ∀ x, c (x, ⟨0, by norm_num⟩) = f x
def IsCollared (f : N → M) : Prop := ∃ c, IsCollar f c
theorem isCollar_prodMkLeft :
    IsCollar ((fun x : N => (x, ⟨0, by norm_num⟩)) : N → N × Ico (0 : ℝ) 1)
      (id : N × Ico (0 : ℝ) 1 → N × Ico (0 : ℝ) 1) :=
  ⟨.id, fun _ => rfl⟩
theorem isCollared_prodMkLeft :
    IsCollared ((fun x : N => (x, ⟨0, by norm_num⟩)) : N → N × Ico (0 : ℝ) 1) :=
  ⟨_, isCollar_prodMkLeft⟩
theorem isCollared_iff : IsCollared f ↔ ∃ c, IsCollar f c := Iff.rfl
namespace IsCollar
variable (h : IsCollar f c)
include h
theorem isCollared : IsCollared f := ⟨c, h⟩
theorem isEmbedding : IsEmbedding f :=
  funext h.apply_zero ▸ h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft _)
theorem injective : Function.Injective f := h.isEmbedding.injective
theorem continuous : Continuous f := h.isEmbedding.continuous
theorem range_subset_range : range f ⊆ range c := by
  rintro _ ⟨x, rfl⟩
  exact ⟨(x, ⟨0, by norm_num⟩), h.apply_zero x⟩
theorem image_prod_singleton_zero :
    c '' (univ ×ˢ ({⟨0, by norm_num⟩} : Set (Ico (0 : ℝ) 1))) = range f := by
  rw [Set.prod_singleton, Set.image_image, Set.image_univ]
  exact congrArg Set.range (funext h.apply_zero)
@[simp] theorem preimage_range :
    c ⁻¹' range f = univ ×ˢ ({⟨0, by norm_num⟩} : Set (Ico (0 : ℝ) 1)) := by
  rw [← h.image_prod_singleton_zero, h.isOpenEmbedding.injective.preimage_image]
theorem comp_isOpenEmbedding {e : P → N} (he : IsOpenEmbedding e) :
    IsCollar (f ∘ e) (c ∘ Prod.map e id) :=
  ⟨h.isOpenEmbedding.comp (he.prodMap .id), fun x => h.apply_zero (e x)⟩
theorem reparam_isOpenEmbedding {e : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1}
    (he : IsOpenEmbedding e) (he_zero : e ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩) :
    IsCollar f (c ∘ Prod.map id e) :=
  ⟨h.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap he), fun x => by
    simp only [Function.comp_apply, Prod.map_apply, id_eq, he_zero, h.apply_zero]⟩
theorem scale (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
    IsCollar f (c ∘ Prod.map id fun t : Ico (0 : ℝ) 1 =>
      ⟨r * t, mul_nonneg hr.1.le t.2.1,
        (mul_le_of_le_one_left t.2.1 hr.2).trans_lt t.2.2⟩) := by
  have hincl :
      IsOpenEmbedding (inclusion (Ico_subset_Ico_right hr.2 : Ico (0 : ℝ) r ⊆ Ico 0 1)) := by
    refine ⟨.inclusion _, ?_⟩
    rw [range_inclusion]
    convert (isOpen_Iio (a := r)).preimage continuous_subtype_val using 1
    ext y
    exact and_iff_right y.2.1
  refine h.reparam_isOpenEmbedding ?_ (Subtype.ext (mul_zero r))
  convert hincl.comp (icoScale hr.1).isOpenEmbedding with t
  exact Subtype.ext (coe_icoScale hr.1 t).symm
theorem comp_homeomorph (e : P ≃ₜ N) :
    IsCollar (f ∘ e) (c ∘ Prod.map e id) :=
  h.comp_isOpenEmbedding e.isOpenEmbedding
theorem isOpenEmbedding_comp {g : M → P} (hg : IsOpenEmbedding g) :
    IsCollar (g ∘ f) (g ∘ c) :=
  ⟨hg.comp h.isOpenEmbedding, fun x => congrArg g (h.apply_zero x)⟩
theorem restrict {U : Set N} (hU : IsOpen U) :
    IsCollar (f ∘ ((↑) : U → N))
      (c ∘ Prod.map ((↑) : U → N) id) :=
  h.comp_isOpenEmbedding hU.isOpenEmbedding_subtypeVal
end IsCollar
namespace IsCollared
theorem isEmbedding (h : IsCollared f) : IsEmbedding f :=
  let ⟨_, hc⟩ := h; hc.isEmbedding
theorem comp_isOpenEmbedding (h : IsCollared f) {e : P → N} (he : IsOpenEmbedding e) :
    IsCollared (f ∘ e) :=
  let ⟨_, hc⟩ := h; (hc.comp_isOpenEmbedding he).isCollared
theorem restrict (h : IsCollared f) {U : Set N} (hU : IsOpen U) :
    IsCollared (f ∘ ((↑) : U → N)) :=
  h.comp_isOpenEmbedding hU.isOpenEmbedding_subtypeVal
theorem isOpenEmbedding_comp {g : M → P} (h : IsCollared f) (hg : IsOpenEmbedding g) :
    IsCollared (g ∘ f) :=
  let ⟨_, hc⟩ := h; (hc.isOpenEmbedding_comp hg).isCollared
theorem comp_homeomorph (h : IsCollared f) (e : P ≃ₜ N) : IsCollared (f ∘ e) :=
  h.comp_isOpenEmbedding e.isOpenEmbedding
theorem subtypeVal_range (h : IsCollared f) : IsCollared (Subtype.val : range f → M) := by
  have hf : f ∘ h.isEmbedding.toHomeomorph.symm = Subtype.val :=
    funext fun y ↦ congrArg Subtype.val (h.isEmbedding.toHomeomorph.apply_symm_apply y)
  exact hf ▸ h.comp_homeomorph h.isEmbedding.toHomeomorph.symm
end IsCollared
def IsLocallyCollared (f : N → M) : Prop :=
  ∀ x, ∃ U : Set N, IsOpen U ∧ x ∈ U ∧ ∃ c : U × Ico (0 : ℝ) 1 → M,
    IsCollar (f ∘ ((↑) : U → N)) c ∧ ∀ p, c p ∈ range f → (p.2 : ℝ) = 0
theorem isLocallyCollared_iff : IsLocallyCollared f ↔
    ∀ x, ∃ U : Set N, IsOpen U ∧ x ∈ U ∧ ∃ c : U × Ico (0 : ℝ) 1 → M,
      IsCollar (f ∘ ((↑) : U → N)) c ∧ ∀ p, c p ∈ range f → (p.2 : ℝ) = 0 :=
  Iff.rfl
theorem IsCollared.isLocallyCollared (h : IsCollared f) : IsLocallyCollared f := by
  obtain ⟨c, hc⟩ := h
  exact fun x => ⟨univ, isOpen_univ, mem_univ x, _, hc.restrict isOpen_univ,
    fun p hp => congrArg Subtype.val (hc.preimage_range.subset hp).2⟩
theorem IsLocallyCollared.continuous (h : IsLocallyCollared f) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨U, hU, hxU, c, hc, -⟩ := h x
  exact (continuousOn_iff_continuous_domRestrict.2 hc.continuous).continuousAt (hU.mem_nhds hxU)
namespace IsLocallyCollared
theorem comp_isOpenEmbedding (h : IsLocallyCollared f) {e : P → N} (he : IsOpenEmbedding e) :
    IsLocallyCollared (f ∘ e) := by
  intro x
  obtain ⟨U, hU, hxU, c, hc, hc0⟩ := h (e x)
  exact ⟨e ⁻¹' U, hU.preimage he.continuous, hxU, _,
    hc.comp_isOpenEmbedding (U.restrictPreimage_isOpenEmbedding he),
    fun p ⟨y, hy⟩ => hc0 _ ⟨e y, hy⟩⟩
theorem restrict (h : IsLocallyCollared f) {U : Set N} (hU : IsOpen U) :
    IsLocallyCollared (f ∘ ((↑) : U → N)) :=
  h.comp_isOpenEmbedding hU.isOpenEmbedding_subtypeVal
theorem comp_homeomorph (h : IsLocallyCollared f) (e : P ≃ₜ N) :
    IsLocallyCollared (f ∘ e) :=
  h.comp_isOpenEmbedding e.isOpenEmbedding
theorem isOpenEmbedding_comp {g : M → P} (h : IsLocallyCollared f) (hg : IsOpenEmbedding g) :
    IsLocallyCollared (g ∘ f) := by
  intro x
  obtain ⟨U, hU, hxU, c, hc, hc0⟩ := h x
  exact ⟨U, hU, hxU, g ∘ c, hc.isOpenEmbedding_comp hg,
    fun p ⟨y, hy⟩ => hc0 p ⟨y, hg.injective hy⟩⟩
end IsLocallyCollared
end TauCeti
end

-- TauCeti.Topology.Homeomorph.Extend
noncomputable section
open Set Filter Topology
namespace Topology.IsOpenEmbedding
theorem exists_continuousMap_extend_id {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {j : Y → X} (hj : IsOpenEmbedding j) {Z : Type*} [TopologicalSpace Z]
    {V : Set X} (hV : IsOpen V) (hjV : (range j)ᶜ ⊆ V) (G : C(Z × Y, Y))
    (hG : ∀ z y, j y ∈ V → G (z, y) = y) :
    ∃ Φ : C(Z × X, X), (∀ z y, Φ (z, j y) = j (G (z, y))) ∧ ∀ z, ∀ x ∈ V, Φ (z, x) = x := by
  let Φ : Z × X → X := fun p ↦ Function.extend j (fun y ↦ j (G (p.1, y))) id p.2
  have hΦj (z : Z) (y : Y) : Φ (z, j y) = j (G (z, y)) := hj.injective.extend_apply _ _ y
  have hΦV (z : Z) (x : X) (hx : x ∈ V) : Φ (z, x) = x := by
    by_cases hxj : x ∈ range j
    · obtain ⟨y, rfl⟩ := hxj
      rw [hΦj, hG z y hx]
    · exact Function.extend_apply' _ _ _ hxj
  refine ⟨⟨Φ, continuous_iff_continuousAt.2 fun ⟨z, x⟩ ↦ ?_⟩, hΦj, hΦV⟩
  by_cases hxj : x ∈ range j
  · 
    obtain ⟨y, rfl⟩ := hxj
    have hcomp : Φ ∘ Prod.map id j = j ∘ G := funext fun q ↦ hΦj q.1 q.2
    refine ((IsOpenEmbedding.id.prodMap hj).continuousAt_iff (x := (z, y))).1 ?_
    rw [hcomp]
    exact (hj.continuous.comp G.continuous).continuousAt
  · 
    exact continuousAt_snd.congr (Filter.eventually_of_mem
      ((hV.preimage continuous_snd).mem_nhds (hjV hxj)) fun q hq ↦ (hΦV q.1 q.2 hq).symm)
variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {χ : Z → Y} {C : Set Y}
theorem exists_homeomorph_extend (hχ : IsOpenEmbedding χ) (Λ : Z ≃ₜ Z) (hC : IsClosed C)
    (hCχ : C ⊆ range χ) (hΛ : ∀ z, χ z ∉ C → Λ z = z) :
    ∃ H : Y ≃ₜ Y, (∀ z, H (χ z) = χ (Λ z)) ∧ ∀ y ∉ C, H y = y := by
  have hΛs : ∀ z, χ z ∉ C → Λ.symm z = z := fun z hz => by
    rw [Λ.symm_apply_eq, hΛ z hz]
  have hext (Φ : Z ≃ₜ Z) (hΦ : ∀ z, χ z ∉ C → Φ z = z) :
      ∃ f : C(Y, Y), (∀ z, f (χ z) = χ (Φ z)) ∧ ∀ y ∉ C, f y = y := by
    obtain ⟨F, hFχ, hF⟩ := hχ.exists_continuousMap_extend_id hC.isOpen_compl
      (fun _ hy h => hy (hCχ h)) ⟨fun p : Unit × Z => Φ p.2, Φ.continuous.comp continuous_snd⟩
      fun _ => hΦ
    exact ⟨⟨fun y => F ((), y), F.continuous.comp (.prodMk continuous_const continuous_id)⟩,
      hFχ (), hF ()⟩
  obtain ⟨f, hfχ, hf⟩ := hext Λ hΛ
  obtain ⟨g, hgχ, hg⟩ := hext Λ.symm hΛs
  have hinv : ∀ (u v : C(Y, Y)) (Φ Ψ : Z → Z), (∀ z, Ψ (Φ z) = z) → (∀ z, u (χ z) = χ (Φ z)) →
      (∀ z, v (χ z) = χ (Ψ z)) → (∀ y ∉ C, u y = y) → (∀ y ∉ C, v y = y) → ∀ y, v (u y) = y := by
    intro u v Φ Ψ hΨΦ hu hv hu' hv' y
    by_cases hyχ : y ∈ range χ
    · obtain ⟨z, rfl⟩ := hyχ
      rw [hu, hv, hΨΦ]
    · have hyC : y ∉ C := fun h => hyχ (hCχ h)
      rw [hu' y hyC, hv' y hyC]
  exact ⟨{ toFun := f
           invFun := g
           left_inv := hinv f g Λ Λ.symm Λ.symm_apply_apply hfχ hgχ hf hg
           right_inv := hinv g f Λ.symm Λ Λ.apply_symm_apply hgχ hfχ hg hf
           continuous_toFun := f.continuous
           continuous_invFun := g.continuous }, hfχ, hf⟩
end Topology.IsOpenEmbedding
end

-- TauCeti.Geometry.Manifold.Boundary.Collar.Brown
noncomputable section
open Set Topology Function
namespace TauCeti
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {f : N → M}
section Brown
private def push (a s : ℝ) : ℝ := max (min (s + a) (a + (1 - 2 * a) * s)) s
private noncomputable def unpush (a y : ℝ) : ℝ := min (max (y - a) ((y - a) / (1 - 2 * a))) y
variable {a s y : ℝ}
private theorem push_of_nonpos (ha : 0 ≤ a) (hs : s ≤ 0) : push a s = s + a := by
  rw [push, min_eq_left (by nlinarith), max_eq_left (by linarith)]
private theorem push_of_mem_Icc (ha : 0 ≤ a) (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) :
    push a s = a + (1 - 2 * a) * s := by
  rw [push, min_eq_right (by nlinarith), max_eq_left (by nlinarith)]
private theorem push_of_half_le (ha : 0 ≤ a) (hs : 1 / 2 ≤ s) : push a s = s := by
  rw [push, min_eq_right (by nlinarith), max_eq_right (by nlinarith)]
private theorem push_zero_left (s : ℝ) : push 0 s = s := by
  simp [push]
private theorem push_lt_one (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 4) (hs : s < 1) : push a s < 1 := by
  refine max_lt ?_ hs
  rcases le_total s (1 / 2) with h | h
  · exact (min_le_left _ _).trans_lt (by linarith)
  · exact (min_le_right _ _).trans_lt (by nlinarith)
private theorem unpush_le (a y : ℝ) : unpush a y ≤ y := min_le_right _ _
private theorem unpush_push (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 4) (s : ℝ) : unpush a (push a s) = s := by
  have hd : 0 < 1 - 2 * a := by linarith
  rcases le_total s 0 with hs | hs
  · rw [push_of_nonpos ha0 hs, unpush, add_sub_cancel_right,
      max_eq_left ((div_le_iff₀ hd).2 (by nlinarith)), min_eq_left (by linarith)]
  rcases le_total s (1 / 2) with hs' | hs'
  · have h : a + (1 - 2 * a) * s - a = (1 - 2 * a) * s := by ring
    rw [push_of_mem_Icc ha0 hs hs', unpush, h, mul_div_cancel_left₀ _ hd.ne',
      max_eq_right (by nlinarith), min_eq_left (by nlinarith)]
  · rw [push_of_half_le ha0 hs', unpush,
      min_eq_right (le_max_of_le_right ((le_div_iff₀ hd).2 (by nlinarith)))]
private theorem push_unpush (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 4) (y : ℝ) : push a (unpush a y) = y := by
  have hd : 0 < 1 - 2 * a := by linarith
  rcases le_total y a with hy | hy
  · rw [unpush, max_eq_left ((div_le_iff₀ hd).2 (by nlinarith)), min_eq_left (by linarith),
      push_of_nonpos ha0 (by linarith), sub_add_cancel]
  rcases le_total y (1 / 2) with hy' | hy'
  · have h0 : 0 ≤ (y - a) / (1 - 2 * a) := div_nonneg (by linarith) hd.le
    have h1 : (y - a) / (1 - 2 * a) ≤ 1 / 2 := (div_le_iff₀ hd).2 (by nlinarith)
    rw [unpush, max_eq_right ((le_div_iff₀ hd).2 (by nlinarith)),
      min_eq_left ((div_le_iff₀ hd).2 (by nlinarith)), push_of_mem_Icc ha0 h0 h1,
      mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  · rw [unpush, min_eq_right (le_max_of_le_right ((le_div_iff₀ hd).2 (by nlinarith))),
      push_of_half_le ha0 hy']
private theorem continuous_push : Continuous fun p : ℝ × ℝ => push p.1 p.2 := by
  unfold push
  fun_prop
variable (f) in
private def extended : Set (M × ℝ) := {p | p.2 ≤ 0 ∧ (p.2 = 0 ∨ p.1 ∈ range f)}
omit [TopologicalSpace M] [TopologicalSpace N] in
private theorem mk_mem_extended {x : N} {t : ℝ} (ht : t ≤ 0) : (f x, t) ∈ extended f :=
  ⟨ht, Or.inr ⟨x, rfl⟩⟩
variable (f) in
private def PushesBy (G : extended f ≃ₜ extended f) (b : N → ℝ) : Prop :=
  ∀ x t (h : (f x, t) ∈ extended f), t + b x ≤ 0 →
    ((G ⟨(f x, t), h⟩ : extended f) : M × ℝ) = (f x, t + b x)
omit [TopologicalSpace N] in
private theorem PushesBy.trans {G H : extended f ≃ₜ extended f} {b a : N → ℝ}
    (hG : PushesBy f G b) (hH : PushesBy f H a) (ha : ∀ x, 0 ≤ a x) :
    PushesBy f (G.trans H) (b + a) := by
  intro x t h hle
  have hle' : t + (b x + a x) ≤ 0 := hle
  have h1 : t + b x ≤ 0 := by linarith [ha x]
  have hG' : G ⟨(f x, t), h⟩ = ⟨(f x, t + b x), mk_mem_extended h1⟩ := Subtype.ext (hG x t h h1)
  rw [Homeomorph.trans_apply, hG', hH x _ _ (by simpa only [Pi.add_apply, add_assoc] using hle),
    Pi.add_apply, add_assoc]
variable {U : Set N} {c : U × Ico (0 : ℝ) 1 → M}
private def depth (s : Iio (1 : ℝ)) : Ico (0 : ℝ) 1 :=
  ⟨max (s : ℝ) 0, le_max_right _ _, max_lt s.2 one_pos⟩
private theorem depth_eq_zero {s : Iio (1 : ℝ)} (hs : (s : ℝ) ≤ 0) :
    depth s = ⟨0, by norm_num⟩ :=
  Subtype.ext (max_eq_right hs)
private theorem continuous_depth : Continuous depth :=
  (continuous_subtype_val.max continuous_const).subtype_mk _
private def chart (hc : IsCollar (f ∘ ((↑) : U → N)) c) (z : U × Iio (1 : ℝ)) : extended f :=
  ⟨(c (z.1, depth z.2), min (z.2 : ℝ) 0), min_le_right _ _, by
    rcases le_total (z.2 : ℝ) 0 with h | h
    · refine Or.inr ⟨z.1, ?_⟩
      rw [depth_eq_zero h, hc.apply_zero]
      rfl
    · exact Or.inl (min_eq_right h)⟩
private theorem coe_chart (hc : IsCollar (f ∘ ((↑) : U → N)) c) (z : U × Iio (1 : ℝ)) :
    (chart hc z : M × ℝ) = (c (z.1, depth z.2), min (z.2 : ℝ) 0) :=
  rfl
private theorem coe_chart_of_nonpos (hc : IsCollar (f ∘ ((↑) : U → N)) c) (u : U)
    {s : Iio (1 : ℝ)} (hs : (s : ℝ) ≤ 0) : (chart hc (u, s) : M × ℝ) = (f u, (s : ℝ)) := by
  rw [coe_chart, depth_eq_zero hs, hc.apply_zero, min_eq_left hs]
  rfl
private theorem continuous_chart (hc : IsCollar (f ∘ ((↑) : U → N)) c) :
    Continuous (chart hc) :=
  ((hc.isOpenEmbedding.continuous.comp (continuous_fst.prodMk
    (continuous_depth.comp continuous_snd))).prodMk
    ((continuous_subtype_val.comp continuous_snd).min continuous_const)).subtype_mk _
private theorem coe_chart_add (hc : IsCollar (f ∘ ((↑) : U → N)) c) (q : U × Ico (0 : ℝ) 1)
    {t : ℝ} (ht : t ≤ 0) (hqt : t = 0 ∨ (q.2 : ℝ) = 0) (h : (q.2 : ℝ) + t ∈ Iio 1) :
    (chart hc (q.1, ⟨(q.2 : ℝ) + t, h⟩) : M × ℝ) = (c q, t) := by
  rcases hqt with rfl | hq0
  · refine Prod.ext (congrArg c (Prod.ext rfl (Subtype.ext ?_))) ?_
    · simp [depth, q.2.2.1]
    · simp [coe_chart, q.2.2.1]
  · have hcq : c q = f q.1 :=
      (congrArg c (Prod.ext rfl (Subtype.ext hq0) : q = (q.1, ⟨0, by norm_num⟩))).trans
        (hc.apply_zero q.1)
    rw [coe_chart_of_nonpos hc _ (by simpa [hq0] using ht), hcq]
    simp [hq0]
private def chartRange (c : U × Ico (0 : ℝ) 1 → M) : Set (extended f) :=
  {y | (y : M × ℝ).1 ∈ range c}
private noncomputable def chartInv (hc : IsCollar (f ∘ ((↑) : U → N)) c)
    (y : chartRange (f := f) c) : U × Iio (1 : ℝ) :=
  let q := hc.isOpenEmbedding.isEmbedding.toHomeomorph.symm ⟨(y : M × ℝ).1, y.2⟩
  (q.1, ⟨(q.2 : ℝ) + (y : M × ℝ).2, by
    have hq := q.2.2.2
    have ht := (y : extended f).2.1
    simp only [mem_Iio]
    linarith⟩)
private theorem isOpenEmbedding_chart (hc : IsCollar (f ∘ ((↑) : U → N)) c)
    (hcf : ∀ p, c p ∈ range f → (p.2 : ℝ) = 0) : IsOpenEmbedding (chart hc) := by
  set e := hc.isOpenEmbedding.isEmbedding.toHomeomorph
  have hopen : IsOpen (chartRange (f := f) c) :=
    hc.isOpenEmbedding.isOpen_range.preimage (continuous_fst.comp continuous_subtype_val)
  have he : ∀ y : chartRange (f := f) c, c (e.symm ⟨(y : M × ℝ).1, y.2⟩) = (y : M × ℝ).1 :=
    fun y => congrArg Subtype.val (e.apply_symm_apply ⟨(y : M × ℝ).1, y.2⟩)
  let E : U × Iio (1 : ℝ) ≃ₜ chartRange (f := f) c :=
    { toFun := fun z => ⟨chart hc z, (z.1, depth z.2), rfl⟩
      invFun := chartInv hc
      left_inv := fun z => by
        have hq : hc.isOpenEmbedding.isEmbedding.toHomeomorph.symm
            ⟨c (z.1, depth z.2), mem_range_self _⟩ = (z.1, depth z.2) :=
          hc.isOpenEmbedding.isEmbedding.toHomeomorph_symm_apply _
        simp only [chartInv, coe_chart, hq]
        refine Prod.ext rfl (Subtype.ext ?_)
        rcases le_total (z.2 : ℝ) 0 with h | h <;> simp [depth, h]
      right_inv := fun y => by
        obtain ⟨hy0, hy⟩ := (y : extended f).2
        have hqt : (y : M × ℝ).2 = 0 ∨ ((e.symm ⟨(y : M × ℝ).1, y.2⟩).2 : ℝ) = 0 :=
          hy.imp id fun hy => hcf _ (by rw [he y]; exact hy)
        exact Subtype.ext (Subtype.ext ((coe_chart_add hc _ hy0 hqt _).trans
          (Prod.ext (he y) rfl)))
      continuous_toFun := (continuous_chart hc).subtype_mk _
      continuous_invFun := by
        have hq : Continuous fun y : chartRange (f := f) c => e.symm ⟨(y : M × ℝ).1, y.2⟩ :=
          e.symm.continuous.comp ((continuous_fst.comp
            (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
        exact (continuous_fst.comp hq).prodMk
          (((continuous_subtype_val.comp (continuous_snd.comp hq)).add
            (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk
            _) }
  exact hopen.isOpenEmbedding_subtypeVal.comp E.isOpenEmbedding
private noncomputable def pushHomeomorph (a : N → ℝ) (ha : Continuous a) (ha0 : ∀ x, 0 ≤ a x)
    (ha1 : ∀ x, a x ≤ 1 / 4) : (U × Iio (1 : ℝ)) ≃ₜ (U × Iio (1 : ℝ)) where
  toFun z := (z.1, ⟨push (a z.1) z.2, push_lt_one (ha0 _) (ha1 _) z.2.2⟩)
  invFun z := (z.1, ⟨unpush (a z.1) z.2, (unpush_le _ _).trans_lt z.2.2⟩)
  left_inv z := Prod.ext rfl (Subtype.ext (unpush_push (ha0 _) (ha1 _) _))
  right_inv z := Prod.ext rfl (Subtype.ext (push_unpush (ha0 _) (ha1 _) _))
  continuous_toFun := continuous_fst.prodMk ((continuous_push.comp
    ((ha.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
  continuous_invFun := by
    have ha' : Continuous fun z : U × Iio (1 : ℝ) => a z.1 :=
      ha.comp (continuous_subtype_val.comp continuous_fst)
    have hs : Continuous fun z : U × Iio (1 : ℝ) => (z.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    exact ((hs.sub ha').max ((hs.sub ha').div (continuous_const.sub (continuous_const.mul ha'))
      fun z => by dsimp only [Pi.sub_apply, Pi.mul_apply]; linarith [ha1 z.1])).min hs
private theorem isCompact_slab {T : Set N} (hT : IsCompact T) (hTU : T ⊆ U) :
    IsCompact {z : U × Iio (1 : ℝ) | (z.1 : N) ∈ T ∧ (z.2 : ℝ) ∈ Icc 0 (1 / 2)} := by
  refine IsCompact.prod (s := (Subtype.val ⁻¹' T : Set U))
    (t := (Subtype.val ⁻¹' Icc 0 (1 / 2) : Set (Iio (1 : ℝ)))) ?_ ?_
  · rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hTU]
    exact hT
  · rw [Subtype.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 fun r (hr : r ∈ Icc (0 : ℝ) (1 / 2)) =>
        mem_Iio.2 (hr.2.trans_lt (by norm_num))]
    exact isCompact_Icc
private theorem mem_of_coe_chart_eq (hf : Injective f) (hc : IsCollar (f ∘ ((↑) : U → N)) c)
    (hcf : ∀ p, c p ∈ range f → (p.2 : ℝ) = 0) {z : U × Iio (1 : ℝ)} {x : N} {t : ℝ}
    (h : (chart hc z : M × ℝ) = (f x, t)) : x ∈ U := by
  have hcz : c (z.1, depth z.2) = f x := congrArg Prod.fst h
  have hd : depth z.2 = ⟨0, by norm_num⟩ := Subtype.ext (hcf _ ⟨x, hcz.symm⟩)
  rw [hd, hc.apply_zero] at hcz
  exact hf hcz ▸ z.1.2
private theorem exists_pushesBy [T2Space M] [CompactSpace N] (hf : Injective f)
    (hfc : Continuous f) (hc : IsCollar (f ∘ ((↑) : U → N)) c)
    (hcf : ∀ p, c p ∈ range f → (p.2 : ℝ) = 0) {a : N → ℝ} (ha : Continuous a)
    (ha0 : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1 / 4) (hsupp : tsupport a ⊆ U) :
    ∃ G : extended f ≃ₜ extended f, PushesBy f G a := by
  set T := tsupport a
  have hT : IsCompact T := (isClosed_tsupport a).isCompact
  set C : Set (extended f) := {y | (y : M × ℝ) ∈ (f '' T) ×ˢ Iic 0} ∪
    chart hc '' {z | (z.1 : N) ∈ T ∧ (z.2 : ℝ) ∈ Icc 0 (1 / 2)}
  have hC : IsClosed C :=
    (((hT.image hfc).isClosed.prod isClosed_Iic).preimage continuous_subtype_val).union
      ((isCompact_slab hT hsupp).image (continuous_chart hc)).isClosed
  have hCχ : C ⊆ range (chart hc) := by
    rintro y (⟨⟨x, hxT, hx⟩, ht⟩ | ⟨z, -, rfl⟩)
    · have ht' : (y : M × ℝ).2 ≤ 0 := mem_Iic.1 ht
      refine ⟨(⟨x, hsupp hxT⟩, ⟨(y : M × ℝ).2, by simp only [mem_Iio]; linarith⟩), ?_⟩
      exact Subtype.ext ((coe_chart_of_nonpos hc _ ht').trans (Prod.ext hx rfl))
    · exact mem_range_self z
  set Λ := pushHomeomorph (U := U) a ha ha0 ha1
  have hΛ : ∀ z, chart hc z ∉ C → Λ z = z := by
    intro z hz
    by_contra hne
    have hpush : push (a z.1) z.2 ≠ z.2 := fun h => hne (Prod.ext rfl (Subtype.ext h))
    have hzT : (z.1 : N) ∈ T := subset_tsupport a fun h => hpush (by rw [h, push_zero_left])
    rcases le_total (z.2 : ℝ) 0 with h0 | h0
    · have hmem : (chart hc z : M × ℝ) ∈ (f '' T) ×ˢ Iic 0 := by
        rw [coe_chart_of_nonpos hc _ h0]
        exact ⟨mem_image_of_mem f hzT, h0⟩
      exact hz (Or.inl hmem)
    rcases le_total (z.2 : ℝ) (1 / 2) with h1 | h1
    · exact hz (Or.inr (mem_image_of_mem _ ⟨hzT, h0, h1⟩))
    · exact hpush (push_of_half_le (ha0 _) h1)
  obtain ⟨H, hHχ, hHC⟩ :=
    (isOpenEmbedding_chart hc hcf).exists_homeomorph_extend Λ hC hCχ hΛ
  refine ⟨H, fun x t h hle => ?_⟩
  by_cases hxU : x ∈ U
  · 
    have ht : t < 1 := by linarith [h.1]
    have hy : (⟨(f x, t), h⟩ : extended f) = chart hc (⟨x, hxU⟩, ⟨t, ht⟩) :=
      Subtype.ext (coe_chart_of_nonpos hc ⟨x, hxU⟩ (s := ⟨t, ht⟩) h.1).symm
    have hΛz : Λ (⟨x, hxU⟩, ⟨t, ht⟩) =
        (⟨x, hxU⟩, ⟨t + a x, by simp only [mem_Iio]; linarith⟩) :=
      Prod.ext rfl (Subtype.ext (push_of_nonpos (ha0 x) h.1))
    rw [hy, hHχ, hΛz, coe_chart_of_nonpos hc _ hle]
  · 
    have hax : a x = 0 := image_eq_zero_of_notMem_tsupport fun hxT => hxU (hsupp hxT)
    rw [hax, add_zero, hHC]
    rintro (⟨⟨x', hx'T, hx'⟩, -⟩ | ⟨z, -, hz⟩)
    · exact hxU (hf hx' ▸ hsupp hx'T)
    · exact hxU (mem_of_coe_chart_eq hf hc hcf (congrArg Subtype.val hz))
omit [TopologicalSpace N] in
private theorem PushesBy.coe_snd_eq_zero {G : extended f ≃ₜ extended f}
    (hG : PushesBy f G fun _ => 1 / 4) {x : N} {t : ℝ} (h : (f x, t) ∈ extended f)
    (ht : -(1 / 4) ≤ t) : (G ⟨(f x, t), h⟩ : M × ℝ).2 = 0 := by
  obtain ⟨hy0, hy | ⟨x', hx'⟩⟩ := (G ⟨(f x, t), h⟩).2
  · exact hy
  by_contra hne
  have hlt : (G ⟨(f x, t), h⟩ : M × ℝ).2 < 0 := lt_of_le_of_ne hy0 hne
  have hq : G ⟨(f x', (G ⟨(f x, t), h⟩ : M × ℝ).2 - 1 / 4), mk_mem_extended (by linarith)⟩ =
      G ⟨(f x, t), h⟩ :=
    Subtype.ext ((hG x' _ _ (by linarith)).trans (Prod.ext hx' (by ring)))
  have h2 := congrArg (fun y : extended f => (y : M × ℝ).2) (G.injective hq)
  dsimp only at h2
  linarith
omit [TopologicalSpace N] in
private theorem PushesBy.le_coe_snd {G : extended f ≃ₜ extended f}
    (hG : PushesBy f G fun _ => 1 / 4) {y : extended f} (hy : (G y : M × ℝ).2 = 0) :
    -(1 / 4) ≤ (y : M × ℝ).2 := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨x, hx⟩ : (y : M × ℝ).1 ∈ range f := y.2.2.resolve_left (by linarith)
  have hy' : y = ⟨(f x, (y : M × ℝ).2), mk_mem_extended (by linarith)⟩ :=
    Subtype.ext (Prod.ext hx.symm rfl)
  rw [hy', hG x _ _ (by linarith)] at hy
  dsimp only at hy
  linarith
private theorem isCollared_of_pushesBy (hfe : IsEmbedding f) {G : extended f ≃ₜ extended f}
    (hG : PushesBy f G fun _ => 1 / 4) : IsCollared f := by
  let ι : M → extended f := fun m => ⟨(m, 0), le_rfl, Or.inl rfl⟩
  have hι : Continuous ι := (continuous_id.prodMk continuous_const).subtype_mk _
  let e : N × Ico (0 : ℝ) 1 → extended f := fun p =>
    ⟨(f p.1, ((p.2 : ℝ) - 1) / 4), mk_mem_extended (by linarith [p.2.2.2])⟩
  let aff : ℝ ≃ₜ ℝ :=
    { toFun := fun t => (t - 1) / 4
      invFun := fun t => 4 * t + 1
      left_inv := fun t => by ring
      right_inv := fun t => by ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have he : IsEmbedding e :=
    (hfe.prodMap (aff.isEmbedding.comp IsEmbedding.subtypeVal)).codRestrict _ _
  let col : N × Ico (0 : ℝ) 1 → M := fun p => (G (e p) : M × ℝ).1
  have hcomp : ι ∘ col = G ∘ e := funext fun p =>
    Subtype.ext (Prod.ext rfl (hG.coe_snd_eq_zero _ (by linarith [p.2.2.1])).symm)
  have hcol : Continuous col :=
    continuous_fst.comp (continuous_subtype_val.comp (G.continuous.comp he.continuous))
  have hrange : range col = ι ⁻¹' (G '' {y | (y : M × ℝ).2 < 0}) := by
    ext m
    constructor
    · rintro ⟨p, rfl⟩
      have hp : ((p.2 : ℝ) - 1) / 4 < 0 := by linarith [p.2.2.2]
      exact ⟨e p, hp, (congrFun hcomp p).symm⟩
    · rintro ⟨y, hy, hym⟩
      have hy' : (y : M × ℝ).2 < 0 := hy
      have hge := hG.le_coe_snd (y := y) (by rw [hym])
      obtain ⟨x, hx⟩ : (y : M × ℝ).1 ∈ range f := y.2.2.resolve_left hy'.ne
      let p : N × Ico (0 : ℝ) 1 := (x, ⟨4 * (y : M × ℝ).2 + 1, by linarith, by linarith⟩)
      have hey : e p = y := Subtype.ext (Prod.ext hx (by simp only [e, p]; ring))
      have hp : (ι ∘ col) p = ι m := (congrFun hcomp p).trans (by rw [comp_apply, hey, hym])
      exact ⟨p, congrArg (fun z : extended f => (z : M × ℝ).1) hp⟩
  refine isCollared_iff.2 ⟨col, ⟨.of_comp hcol hι (hcomp ▸ G.isEmbedding.comp he), hrange ▸ ?_⟩,
    fun x => ?_⟩
  · exact (G.isOpenMap _ (isOpen_Iio.preimage
      (continuous_snd.comp continuous_subtype_val))).preimage hι
  · 
    have he0 : e (x, ⟨0, by norm_num⟩) = ⟨(f x, -(1 / 4)), mk_mem_extended (by norm_num)⟩ :=
      Subtype.ext (Prod.ext rfl (by norm_num))
    simp only [col, he0, hG x (-(1 / 4)) _ (by norm_num)]
end Brown
theorem IsLocallyCollared.isCollared [CompactSpace N] [T2Space M] (h : IsLocallyCollared f)
    (hf : Injective f) : IsCollared f := by
  have hfc := h.continuous
  have : T2Space N := .of_injective_continuous hf hfc
  choose U hUo hxU c hc hcf using isLocallyCollared_iff.1 h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  let V : Fin t.card → Set N := fun i => U (t.equivFin.symm i)
  have hV : univ ⊆ ⋃ i, V i := by
    intro y hy
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_iUnion.2 ⟨t.equivFin ⟨x, hxt⟩, by simpa [V] using hyx⟩
  obtain ⟨φ, hφU, hφ1, hφ01, -⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun i => hUo _) isCompact_univ hV
  have key : ∀ s : Finset (Fin t.card), ∃ G : extended f ≃ₜ extended f,
      PushesBy f G fun x => ∑ i ∈ s, φ i x / 4 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl _, fun x t h _ => by simp⟩
    | insert i s hi ih =>
      obtain ⟨G, hG⟩ := ih
      obtain ⟨H, hH⟩ := exists_pushesBy hf hfc (hc _) (hcf _) ((φ i).continuous.div_const 4)
        (fun x => by linarith [(hφ01 i x).1]) (fun x => by linarith [(hφ01 i x).2])
        ((tsupport_comp_subset (g := fun r : ℝ => r / 4) (zero_div 4) (φ i)).trans (hφU i))
      refine ⟨G.trans H, ?_⟩
      convert hG.trans hH (fun x => by linarith [(hφ01 i x).1]) using 1
      ext x
      rw [Finset.sum_insert hi, Pi.add_apply, add_comm]
  obtain ⟨G, hG⟩ := key Finset.univ
  refine isCollared_of_pushesBy (hfc.isClosedEmbedding hf).isEmbedding (G := G) ?_
  convert hG using 1
  ext x
  rw [← Finset.sum_div, ← Finset.sum_apply, hφ1 (mem_univ x), Pi.one_apply]
theorem isCollared_iff_injective_and_isLocallyCollared [CompactSpace N] [T2Space M] :
    IsCollared f ↔ Injective f ∧ IsLocallyCollared f :=
  ⟨fun h => ⟨h.isEmbedding.injective, h.isLocallyCollared⟩, fun h => h.2.isCollared h.1⟩
end TauCeti
end

-- TauCeti.Geometry.Manifold.LocallyFlat.Bicollar
noncomputable section
namespace TauCeti
open Set Topology
variable {M N N' P F F' : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace N'] [TopologicalSpace P] [TopologicalSpace F] [TopologicalSpace F']
structure IsBicollar (f : N → M) (b : N × ℝ → M) : Prop where
  isOpenEmbedding : IsOpenEmbedding b
  apply_zero (x : N) : b (x, 0) = f x
def IsBicollared (f : N → M) : Prop := ∃ b : N × ℝ → M, IsBicollar f b
def IsLocallyBicollared (f : N → M) : Prop :=
  ∀ x : N, ∃ U : Set N, IsOpen U ∧ x ∈ U ∧ IsBicollared (f ∘ ((↑) : U → N))
variable {f : N → M} {b : N × ℝ → M}
theorem isBicollared_iff : IsBicollared f ↔ ∃ b : N × ℝ → M, IsBicollar f b := Iff.rfl
theorem isLocallyBicollared_iff : IsLocallyBicollared f ↔
    ∀ x : N, ∃ U : Set N, IsOpen U ∧ x ∈ U ∧ IsBicollared (f ∘ ((↑) : U → N)) := Iff.rfl
namespace IsBicollar
theorem isBicollared (h : IsBicollar f b) : IsBicollared f := ⟨b, h⟩
theorem isEmbedding (h : IsBicollar f b) : IsEmbedding f := by
  have hf : f = b ∘ fun x : N => (x, (0 : ℝ)) := funext fun x => (h.apply_zero x).symm
  rw [hf]
  exact h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)
theorem continuous (h : IsBicollar f b) : Continuous f := h.isEmbedding.continuous
theorem injective (h : IsBicollar f b) : Function.Injective f := h.isEmbedding.injective
theorem range_subset_range (h : IsBicollar f b) : range f ⊆ range b := by
  rintro _ ⟨x, rfl⟩
  exact ⟨(x, 0), h.apply_zero x⟩
theorem image_prod_singleton_zero (h : IsBicollar f b) :
    b '' (univ ×ˢ ({0} : Set ℝ)) = range f := by
  ext m
  constructor
  · rintro ⟨⟨y, t⟩, ⟨-, (rfl : t = 0)⟩, rfl⟩
    exact ⟨y, (h.apply_zero y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(y, 0), ⟨mem_univ _, rfl⟩, h.apply_zero y⟩
@[simp]
theorem preimage_range (h : IsBicollar f b) : b ⁻¹' range f = univ ×ˢ ({0} : Set ℝ) := by
  ext ⟨y, t⟩
  simp only [mem_preimage, mem_range, mem_prod, mem_univ, true_and, mem_singleton_iff]
  refine ⟨fun ⟨z, hz⟩ => ?_, fun ht => ⟨y, ht ▸ (h.apply_zero y).symm⟩⟩
  have hb : b (z, 0) = b (y, t) := by rw [h.apply_zero z, ← hz]
  exact ((Prod.ext_iff.1 (h.isOpenEmbedding.injective hb)).2).symm
theorem range_diff_range_eq_union (h : IsBicollar f b) :
    range b \ range f = b '' (univ ×ˢ Ioi (0 : ℝ)) ∪ b '' (univ ×ˢ Iio (0 : ℝ)) := by
  rw [← h.image_prod_singleton_zero, ← image_univ,
    ← Set.image_sdiff h.isOpenEmbedding.injective, ← image_union, ← prod_union]
  congr 1
  ext ⟨y, t⟩
  simp
theorem disjoint_image_Ioi_Iio (h : IsBicollar f b) :
    Disjoint (b '' (univ ×ˢ Ioi (0 : ℝ))) (b '' (univ ×ˢ Iio (0 : ℝ))) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨⟨y, t⟩, ht, rfl⟩ ⟨⟨y', t'⟩, ht', heq⟩
  have htt : t' = t := (Prod.ext_iff.1 (h.isOpenEmbedding.injective heq)).2
  have hpos : (0 : ℝ) < t := ht.2
  have hneg : t' < 0 := ht'.2
  rw [htt] at hneg
  exact absurd (hpos.trans hneg) (lt_irrefl 0)
theorem apply_mem_closure_image (h : IsBicollar f b) {s : Set ℝ} (hs : (0 : ℝ) ∈ closure s)
    (x : N) : f x ∈ closure (b '' (univ ×ˢ s)) := by
  rw [← h.apply_zero x]
  refine image_closure_subset_closure_image h.isOpenEmbedding.continuous ⟨(x, 0), ?_, rfl⟩
  rw [closure_prod_eq, closure_univ]
  exact ⟨mem_univ _, hs⟩
theorem image_singleton_prod_subset_connectedComponentIn (h : IsBicollar f b) (x : N)
    {s : Set ℝ} (hs : IsPreconnected s) (h0 : (0 : ℝ) ∉ s) {t : ℝ} (ht : t ∈ s) :
    b '' ({x} ×ˢ s) ⊆ connectedComponentIn (range f)ᶜ (b (x, t)) := by
  refine ((isPreconnected_singleton.prod hs).image b
    h.isOpenEmbedding.continuous.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem b ⟨rfl, ht⟩) ?_
  rintro _ ⟨⟨y, r⟩, ⟨-, hr⟩, rfl⟩ hmem
  have : (y, r) ∈ b ⁻¹' range f := hmem
  rw [h.preimage_range] at this
  exact h0 (this.2 ▸ hr)
theorem restrict (h : IsBicollar f b) {U : Set N} (hU : IsOpen U) :
    IsBicollar (f ∘ ((↑) : U → N)) (b ∘ Prod.map ((↑) : U → N) id) where
  isOpenEmbedding :=
    h.isOpenEmbedding.comp (hU.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)
  apply_zero x := h.apply_zero x
theorem isOpenEmbedding_comp {g : M → P} (h : IsBicollar f b) (hg : IsOpenEmbedding g) :
    IsBicollar (g ∘ f) (g ∘ b) where
  isOpenEmbedding := hg.comp h.isOpenEmbedding
  apply_zero x := congrArg g (h.apply_zero x)
theorem comp_homeomorph (h : IsBicollar f b) (e : N' ≃ₜ N) :
    IsBicollar (f ∘ e) (b ∘ Prod.map e id) where
  isOpenEmbedding := h.isOpenEmbedding.comp (e.isOpenEmbedding.prodMap IsOpenEmbedding.id)
  apply_zero x := h.apply_zero (e x)
theorem comp_prodMap_id_neg (h : IsBicollar f b) : IsBicollar f (b ∘ Prod.map id Neg.neg) where
  isOpenEmbedding := h.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap (Homeomorph.neg ℝ).isOpenEmbedding)
  apply_zero x := by simpa using h.apply_zero x
open Function in
theorem sigma {ι : Type*} {N : ι → Type*} [∀ i, TopologicalSpace (N i)] {f : ∀ i, N i → M}
    {b : ∀ i, N i × ℝ → M} (h : ∀ i, IsBicollar (f i) (b i))
    (hb : Pairwise (Disjoint on fun i => range (b i))) :
    IsBicollar (fun x : Σ i, N i => f x.1 x.2) (fun p => b p.1.1 (p.1.2, p.2)) where
  isOpenEmbedding := by
    have hinj : Function.Injective fun q : Σ i, N i × ℝ => b q.1 q.2 := by
      rintro ⟨i, p⟩ ⟨j, q⟩ hpq
      obtain rfl | hij := eq_or_ne i j
      · rw [(h i).isOpenEmbedding.injective (a₁ := p) (a₂ := q) hpq]
      · exact ((hb hij).ne_of_mem (mem_range_self p) (mem_range_self q) hpq).elim
    exact (IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_sigma fun i => (h i).isOpenEmbedding.continuous) hinj
      (isOpenMap_sigma.2 fun i => (h i).isOpenEmbedding.isOpenMap)).comp
      (Homeomorph.sigmaProdDistrib (ι := ι) (X := N) (Y := ℝ)).isOpenEmbedding
  apply_zero x := (h x.1).apply_zero x.2
end IsBicollar
theorem isBicollar_prodMkLeft : IsBicollar (fun x : N => (x, (0 : ℝ))) id where
  isOpenEmbedding := IsOpenEmbedding.id
  apply_zero _ := rfl
namespace IsBicollared
theorem isEmbedding (h : IsBicollared f) : IsEmbedding f :=
  let ⟨_, hb⟩ := h; hb.isEmbedding
theorem restrict (h : IsBicollared f) {U : Set N} (hU : IsOpen U) :
    IsBicollared (f ∘ ((↑) : U → N)) :=
  let ⟨_, hb⟩ := h; ⟨_, hb.restrict hU⟩
theorem isOpenEmbedding_comp {g : M → P} (h : IsBicollared f) (hg : IsOpenEmbedding g) :
    IsBicollared (g ∘ f) :=
  let ⟨_, hb⟩ := h; ⟨_, hb.isOpenEmbedding_comp hg⟩
theorem comp_homeomorph (h : IsBicollared f) (e : N' ≃ₜ N) : IsBicollared (f ∘ e) :=
  let ⟨_, hb⟩ := h; ⟨_, hb.comp_homeomorph e⟩
theorem isLocallyBicollared (h : IsBicollared f) : IsLocallyBicollared f :=
  fun _ => ⟨univ, isOpen_univ, mem_univ _, h.restrict isOpen_univ⟩
theorem exists_isOpen_sdiff_range_eq_union [Nonempty N] (h : IsBicollared f) :
    ∃ U V W : Set M,
      IsOpen U ∧ IsOpen V ∧ IsOpen W ∧ range f ⊆ U ∧ V.Nonempty ∧ W.Nonempty ∧
        Disjoint V W ∧ U \ range f = V ∪ W := by
  obtain ⟨b, hb⟩ := h
  exact ⟨range b, b '' (univ ×ˢ Ioi 0), b '' (univ ×ˢ Iio 0),
    hb.isOpenEmbedding.isOpen_range,
    hb.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioi),
    hb.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Iio),
    hb.range_subset_range,
    ⟨b (Classical.arbitrary N, 1), mem_image_of_mem _ ⟨mem_univ _, mem_Ioi.2 one_pos⟩⟩,
    ⟨b (Classical.arbitrary N, -1), mem_image_of_mem _ ⟨mem_univ _, mem_Iio.2 (by norm_num)⟩⟩,
    hb.disjoint_image_Ioi_Iio, hb.range_diff_range_eq_union⟩
end IsBicollared
namespace IsLocallyBicollared
theorem continuous (h : IsLocallyBicollared f) : Continuous f :=
  continuous_iff_continuousAt.2 fun x =>
    let ⟨_, hU, hxU, hb⟩ := h x
    (continuousOn_iff_continuous_domRestrict.2 hb.isEmbedding.continuous).continuousAt
      (hU.mem_nhds hxU)
theorem restrict (h : IsLocallyBicollared f) {U : Set N} (hU : IsOpen U) :
    IsLocallyBicollared (f ∘ ((↑) : U → N)) := by
  intro x
  obtain ⟨V, hV, hxV, hb⟩ := h x
  let W : Set U := ((↑) : U → N) ⁻¹' V
  let R : Set V := ((↑) : V → N) ⁻¹' U
  have hW : IsOpen W := hV.preimage continuous_subtype_val
  have hR : IsOpen R := hU.preimage continuous_subtype_val
  let e : W ≃ₜ R := {
    toFun y := ⟨⟨y.1.1, y.2⟩, y.1.2⟩
    invFun y := ⟨⟨y.1.1, y.2⟩, y.1.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop
  }
  refine ⟨W, hW, hxV, ?_⟩
  have hcomp : ((f ∘ ((↑) : V → N)) ∘ ((↑) : R → V)) ∘ ⇑e = (f ∘ ((↑) : U → N)) ∘ ((↑) : W → U) :=
    funext fun _ => rfl
  exact hcomp ▸ (hb.restrict hR).comp_homeomorph e
theorem isOpenEmbedding_comp {g : M → P} (h : IsLocallyBicollared f)
    (hg : IsOpenEmbedding g) : IsLocallyBicollared (g ∘ f) := by
  intro x
  obtain ⟨U, hU, hxU, hb⟩ := h x
  exact ⟨U, hU, hxU, by simpa [Function.comp_def] using hb.isOpenEmbedding_comp hg⟩
theorem comp_homeomorph (h : IsLocallyBicollared f) (e : N' ≃ₜ N) :
    IsLocallyBicollared (f ∘ e) := by
  intro x
  obtain ⟨U, hU, hexU, hb⟩ := h (e x)
  let eU : (e ⁻¹' U) ≃ₜ U := e.subtype fun _ => Iff.rfl
  refine ⟨e ⁻¹' U, hU.preimage e.continuous, hexU, ?_⟩
  have hcomp : (f ∘ ((↑) : U → N)) ∘ ⇑eU = (f ∘ ⇑e) ∘ ((↑) : (e ⁻¹' U) → N') :=
    funext fun _ => rfl
  exact hcomp ▸ hb.comp_homeomorph eU
end IsLocallyBicollared
end TauCeti
end

-- TauCeti.Geometry.Manifold.LocallyFlat.TwoSided
noncomputable section
namespace TauCeti
open Function Filter Metric Set Topology
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {f : N → M} {A B : Set M}
  {b : N × ℝ → M}
def IsLocallyBicollaredWithSides (f : N → M) (A B : Set M) : Prop :=
  ∀ x, ∃ U : Set N, IsOpen U ∧ x ∈ U ∧ ∃ b : U × ℝ → M, IsBicollar (f ∘ ((↑) : U → N)) b ∧
    MapsTo b (univ ×ˢ Ioi 0) A ∧ MapsTo b (univ ×ˢ Iio 0) B
theorem isLocallyBicollaredWithSides_iff : IsLocallyBicollaredWithSides f A B ↔
    ∀ x, ∃ U : Set N, IsOpen U ∧ x ∈ U ∧ ∃ b : U × ℝ → M, IsBicollar (f ∘ ((↑) : U → N)) b ∧
      MapsTo b (univ ×ˢ Ioi 0) A ∧ MapsTo b (univ ×ˢ Iio 0) B :=
  Iff.rfl
theorem IsBicollar.isLocallyBicollaredWithSides (h : IsBicollar f b) :
    IsLocallyBicollaredWithSides f (b '' (univ ×ˢ Ioi 0)) (b '' (univ ×ˢ Iio 0)) := by
  refine fun x => ⟨univ, isOpen_univ, mem_univ x, _, h.restrict isOpen_univ, ?_, ?_⟩ <;>
    exact fun p hp => ⟨((p.1 : N), p.2), ⟨mem_univ _, hp.2⟩, rfl⟩
namespace IsLocallyBicollaredWithSides
theorem isLocallyBicollared (h : IsLocallyBicollaredWithSides f A B) :
    IsLocallyBicollared f :=
  isLocallyBicollared_iff.2 fun x =>
    let ⟨U, hU, hxU, _, hb, _⟩ := h x
    ⟨U, hU, hxU, hb.isBicollared⟩
theorem swap (h : IsLocallyBicollaredWithSides f A B) : IsLocallyBicollaredWithSides f B A := by
  intro x
  obtain ⟨U, hU, hxU, b, hb, hbA, hbB⟩ := h x
  refine ⟨U, hU, hxU, _, hb.comp_prodMap_id_neg, ?_, ?_⟩
  · exact fun p hp => hbB ⟨mem_univ _, neg_neg_of_pos (show 0 < p.2 from hp.2)⟩
  · exact fun p hp => hbA ⟨mem_univ _, neg_pos.2 (show p.2 < 0 from hp.2)⟩
theorem mono (h : IsLocallyBicollaredWithSides f A B) {A' B' : Set M} (hA : A ⊆ A')
    (hB : B ⊆ B') : IsLocallyBicollaredWithSides f A' B' := fun x =>
  let ⟨U, hU, hxU, b, hb, hbA, hbB⟩ := h x
  ⟨U, hU, hxU, b, hb, hbA.mono_right hA, hbB.mono_right hB⟩
theorem disjoint_range_left (h : IsLocallyBicollaredWithSides f A B) (hA : IsOpen A)
    (hAB : Disjoint A B) : Disjoint (range f) A := by
  refine disjoint_left.2 ?_
  rintro _ ⟨x, rfl⟩ hx
  obtain ⟨U, -, hxU, b, hb, -, hbB⟩ := h x
  have h0 : b (⟨x, hxU⟩, 0) = f x := hb.apply_zero _
  have hlim : Tendsto (fun t : ℝ => b (⟨x, hxU⟩, t)) (𝓝[<] 0) (𝓝 (f x)) := by
    rw [← h0]
    exact ((hb.isOpenEmbedding.continuous.comp (continuous_const.prodMk continuous_id)).tendsto
      0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, htA, ht⟩ := ((hlim.eventually (hA.mem_nhds hx)).and self_mem_nhdsWithin).exists
  exact disjoint_left.1 hAB htA (hbB ⟨mem_univ _, ht⟩)
theorem disjoint_range_right (h : IsLocallyBicollaredWithSides f A B) (hB : IsOpen B)
    (hAB : Disjoint A B) : Disjoint (range f) B :=
  h.swap.disjoint_range_left hB hAB.symm
theorem isOpen_union_union_range (h : IsLocallyBicollaredWithSides f A B) (hA : IsOpen A)
    (hB : IsOpen B) : IsOpen (A ∪ B ∪ range f) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro p (hp | ⟨x, rfl⟩)
  · exact mem_of_superset ((hA.union hB).mem_nhds hp) subset_union_left
  · obtain ⟨U, -, hxU, b, hb, hbA, hbB⟩ := h x
    refine mem_of_superset
      (hb.isOpenEmbedding.isOpen_range.mem_nhds ⟨(⟨x, hxU⟩, 0), hb.apply_zero _⟩) ?_
    rintro _ ⟨⟨u, t⟩, rfl⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact Or.inl (Or.inr (hbB ⟨mem_univ _, ht⟩))
    · exact Or.inr ⟨u, (hb.apply_zero u).symm⟩
    · exact Or.inl (Or.inl (hbA ⟨mem_univ _, ht⟩))
end IsLocallyBicollaredWithSides
section Brown
private abbrev sideRestrict (f : N → M) (A : Set M) : N → ↥(A ∪ range f) :=
  codRestrict f (A ∪ range f) fun x => mem_union_right _ (mem_range_self x)
private theorem coe_mem_of_isCollar {c : N × Ico (0 : ℝ) 1 → ↥(A ∪ range f)}
    (hc : IsCollar (sideRestrict f A) c) {p : N × Ico (0 : ℝ) 1} (hp : (p.2 : ℝ) ≠ 0) :
    (c p : M) ∈ A := by
  rcases (c p).2 with h | ⟨y, hy⟩
  · exact h
  · refine absurd ?_ hp
    have hp' : p ∈ c ⁻¹' range (sideRestrict f A) := ⟨y, Subtype.ext hy⟩
    rw [hc.preimage_range] at hp'
    exact congrArg Subtype.val hp'.2
private theorem IsLocallyBicollaredWithSides.isLocallyCollared_sideRestrict
    (h : IsLocallyBicollaredWithSides f A B) (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) : IsLocallyCollared (sideRestrict f A) := by
  refine isLocallyCollared_iff.2 fun x => ?_
  obtain ⟨U, hU, hxU, b, hb, hbA, hbB⟩ := h x
  have hmem : ∀ p, (b ∘ Prod.map id ((↑) : Ico (0 : ℝ) 1 → ℝ)) p ∈ A ∪ range f := by
    rintro ⟨u, t, ht0, -⟩
    rcases ht0.eq_or_lt with ht | ht
    · exact Or.inr ⟨u, by simpa [← ht] using (hb.apply_zero u).symm⟩
    · exact Or.inl (hbA ⟨mem_univ _, ht⟩)
  have hrange : range (codRestrict _ _ hmem) =
      (↑) ⁻¹' (b '' (univ ×ˢ Ioo (-1 : ℝ) 1)) := by
    ext ⟨q, hq⟩
    simp only [mem_range, Subtype.ext_iff, val_codRestrict_apply, mem_preimage, mem_image]
    constructor
    · rintro ⟨⟨u, t⟩, rfl⟩
      exact ⟨(u, t), ⟨mem_univ _, by linarith [t.2.1], t.2.2⟩, rfl⟩
    · rintro ⟨⟨u, t⟩, ⟨-, -, ht1⟩, rfl⟩
      have ht0 : 0 ≤ t := by
        by_contra! ht
        exact hq.elim (disjoint_left.1 hAB · (hbB ⟨mem_univ _, ht⟩))
          (disjoint_left.1 (h.disjoint_range_right hB hAB) · (hbB ⟨mem_univ _, ht⟩))
      exact ⟨(u, ⟨t, ht0, ht1⟩), rfl⟩
  refine ⟨U, hU, hxU, codRestrict _ _ hmem, ⟨⟨?_, ?_⟩, fun u => Subtype.ext (hb.apply_zero u)⟩,
    fun ⟨u, t⟩ ⟨y, hy⟩ => ?_⟩
  · exact (hb.isOpenEmbedding.isEmbedding.comp
      (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)).codRestrict _ hmem
  · rw [hrange]
    exact (hb.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).preimage
      continuous_subtype_val
  · by_contra ht
    exact disjoint_left.1 (h.disjoint_range_left hA hAB) ⟨y, congrArg Subtype.val hy⟩
      (hbA ⟨mem_univ _, lt_of_le_of_ne t.2.1 (Ne.symm ht)⟩)
private def biDepth (s : ball (0 : ℝ) 1) : Ico (0 : ℝ) 1 :=
  ⟨|(s : ℝ)|, abs_nonneg _, by
    have hs := mem_ball_zero_iff.1 s.2
    rwa [Real.norm_eq_abs] at hs⟩
private def posBall (t : Ico (0 : ℝ) 1) : ball (0 : ℝ) 1 :=
  ⟨t, by simpa [abs_of_nonneg t.2.1] using t.2.2⟩
private def negBall (t : Ico (0 : ℝ) 1) : ball (0 : ℝ) 1 :=
  ⟨-t, by simpa [abs_of_nonneg t.2.1] using t.2.2⟩
@[simp] private theorem coe_posBall (t : Ico (0 : ℝ) 1) : (posBall t : ℝ) = t := rfl
@[simp] private theorem coe_negBall (t : Ico (0 : ℝ) 1) : (negBall t : ℝ) = -t := rfl
private theorem biDepth_of_coe_eq_zero {s : ball (0 : ℝ) 1} (hs : (s : ℝ) = 0) :
    biDepth s = ⟨0, by norm_num⟩ :=
  Subtype.ext (by simp [biDepth, hs])
private theorem continuous_biDepth : Continuous biDepth :=
  (continuous_abs.comp continuous_subtype_val).subtype_mk _
private theorem continuous_posBall : Continuous posBall :=
  continuous_subtype_val.subtype_mk _
private theorem continuous_negBall : Continuous negBall :=
  continuous_subtype_val.neg.subtype_mk _
private theorem biDepth_posBall (t : Ico (0 : ℝ) 1) : biDepth (posBall t) = t :=
  Subtype.ext (abs_of_nonneg t.2.1)
private theorem biDepth_negBall (t : Ico (0 : ℝ) 1) : biDepth (negBall t) = t :=
  Subtype.ext ((abs_neg _).trans (abs_of_nonneg t.2.1))
private theorem posBall_biDepth {s : ball (0 : ℝ) 1} (hs : 0 ≤ (s : ℝ)) : posBall (biDepth s) = s :=
  Subtype.ext (abs_of_nonneg hs)
private theorem negBall_biDepth {s : ball (0 : ℝ) 1} (hs : (s : ℝ) ≤ 0) : negBall (biDepth s) = s :=
  Subtype.ext (by simp [negBall, biDepth, abs_of_nonpos hs])
private def glue (cA : N × Ico (0 : ℝ) 1 → ↥(A ∪ range f))
    (cB : N × Ico (0 : ℝ) 1 → ↥(B ∪ range f)) (q : N × ball (0 : ℝ) 1) : M :=
  if 0 ≤ (q.2 : ℝ) then cA (q.1, biDepth q.2) else cB (q.1, biDepth q.2)
variable {cA : N × Ico (0 : ℝ) 1 → ↥(A ∪ range f)} {cB : N × Ico (0 : ℝ) 1 → ↥(B ∪ range f)}
private theorem coe_apply_zero_of_isCollar {c : N × Ico (0 : ℝ) 1 → ↥(A ∪ range f)}
    (hc : IsCollar (sideRestrict f A) c) (x : N) : (c (x, ⟨0, by norm_num⟩) : M) = f x :=
  congrArg Subtype.val (hc.apply_zero x)
private theorem glue_of_coe_eq_zero (hcA : IsCollar (sideRestrict f A) cA) (x : N)
    {s : ball (0 : ℝ) 1} (hs : (s : ℝ) = 0) : glue cA cB (x, s) = f x := by
  simp only [glue, hs, le_refl, ↓reduceIte, biDepth_of_coe_eq_zero hs,
    coe_apply_zero_of_isCollar hcA]
private theorem glue_mem_left (hcA : IsCollar (sideRestrict f A) cA) (x : N)
    {s : ball (0 : ℝ) 1} (hs : 0 < (s : ℝ)) : glue cA cB (x, s) ∈ A := by
  simp only [glue, hs.le, ↓reduceIte]
  exact coe_mem_of_isCollar hcA (abs_ne_zero.2 hs.ne')
private theorem glue_mem_right (hcB : IsCollar (sideRestrict f B) cB) (x : N)
    {s : ball (0 : ℝ) 1} (hs : (s : ℝ) < 0) : glue cA cB (x, s) ∈ B := by
  simp only [glue, hs.not_ge, ↓reduceIte]
  exact coe_mem_of_isCollar hcB (abs_ne_zero.2 hs.ne)
omit [TopologicalSpace M] [TopologicalSpace N] in
private theorem glue_posBall (p : N × Ico (0 : ℝ) 1) :
    glue cA cB (p.1, posBall p.2) = cA p := by
  simp only [glue, coe_posBall, p.2.2.1, ↓reduceIte, biDepth_posBall]
private theorem glue_negBall (hcA : IsCollar (sideRestrict f A) cA)
    (hcB : IsCollar (sideRestrict f B) cB) (p : N × Ico (0 : ℝ) 1) :
    glue cA cB (p.1, negBall p.2) = cB p := by
  obtain ⟨x, t⟩ := p
  rcases t.2.1.eq_or_lt with ht | ht
  · have ht' : t = ⟨0, by norm_num⟩ := Subtype.ext ht.symm
    subst ht'
    rw [glue_of_coe_eq_zero hcA x (by simp), coe_apply_zero_of_isCollar hcB]
  · have ht' : ¬ 0 ≤ -(t : ℝ) := by simpa using ht
    simp only [glue, coe_negBall, ht', ↓reduceIte, biDepth_negBall]
private theorem continuous_glue (hcA : IsCollar (sideRestrict f A) cA)
    (hcB : IsCollar (sideRestrict f B) cB) : Continuous (glue cA cB) := by
  refine Continuous.if_le ?_ ?_ continuous_const (continuous_subtype_val.comp continuous_snd) ?_
  · exact continuous_subtype_val.comp (hcA.isOpenEmbedding.continuous.comp
      (continuous_fst.prodMk (continuous_biDepth.comp continuous_snd)))
  · exact continuous_subtype_val.comp (hcB.isOpenEmbedding.continuous.comp
      (continuous_fst.prodMk (continuous_biDepth.comp continuous_snd)))
  · rintro ⟨x, s⟩ hs
    simp only [biDepth_of_coe_eq_zero hs.symm, coe_apply_zero_of_isCollar hcA,
      coe_apply_zero_of_isCollar hcB]
private theorem glue_ne (hcB : IsCollar (sideRestrict f B) cB) (hAB : Disjoint A B)
    (hfB : Disjoint (range f) B) {x y : N} {s t : ball (0 : ℝ) 1} (hs : 0 ≤ (s : ℝ))
    (ht : (t : ℝ) < 0) : glue cA cB (x, s) ≠ glue cA cB (y, t) := by
  intro he
  have hB' := glue_mem_right (cA := cA) hcB y ht
  rw [← he] at hB'
  simp only [glue, hs, ↓reduceIte] at hB'
  exact (cA (x, biDepth s)).2.elim (disjoint_left.1 hAB · hB') (disjoint_left.1 hfB · hB')
private theorem injective_glue (hcA : IsCollar (sideRestrict f A) cA)
    (hcB : IsCollar (sideRestrict f B) cB) (hAB : Disjoint A B) (hfB : Disjoint (range f) B) :
    Injective (glue cA cB) := by
  rintro ⟨x, s⟩ ⟨y, t⟩ hxy
  rcases le_or_gt 0 (s : ℝ) with hs | hs <;> rcases le_or_gt 0 (t : ℝ) with ht | ht
  · simp only [glue, hs, ht, ↓reduceIte] at hxy
    obtain ⟨rfl, hd⟩ := Prod.mk.inj (hcA.isOpenEmbedding.injective (Subtype.ext hxy))
    rw [← posBall_biDepth hs, ← posBall_biDepth ht, hd]
  · exact absurd hxy (glue_ne hcB hAB hfB hs ht)
  · exact absurd hxy.symm (glue_ne hcB hAB hfB ht hs)
  · simp only [glue, hs.not_ge, ht.not_ge, ↓reduceIte] at hxy
    obtain ⟨rfl, hd⟩ := Prod.mk.inj (hcB.isOpenEmbedding.injective (Subtype.ext hxy))
    rw [← negBall_biDepth hs.le, ← negBall_biDepth ht.le, hd]
private theorem image_glue_eq (hcA : IsCollar (sideRestrict f A) cA)
    (hcB : IsCollar (sideRestrict f B) cB) {S : Set (N × ball (0 : ℝ) 1)} {O O' : Set M}
    (hmemA : ∀ p, p ∈ A ∪ range f → p ∈ O → p ∈ glue cA cB '' S)
    (hmemB : ∀ p, p ∈ B → p ∈ O' → p ∈ glue cA cB '' S)
    (hO_of : ∀ x s, (x, s) ∈ S → 0 ≤ (s : ℝ) → glue cA cB (x, s) ∈ O)
    (hO'_of : ∀ x s, (x, s) ∈ S → (s : ℝ) ≤ 0 → glue cA cB (x, s) ∈ O') :
    glue cA cB '' S = O ∩ A ∪ O' ∩ B ∪ O ∩ O' ∩ (A ∪ B ∪ range f) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨x, s⟩, hxs, rfl⟩
    rcases lt_trichotomy (s : ℝ) 0 with hs | hs | hs
    · exact Or.inl (Or.inr ⟨hO'_of x s hxs hs.le, glue_mem_right hcB x hs⟩)
    · exact Or.inr ⟨⟨hO_of x s hxs hs.ge, hO'_of x s hxs hs.le⟩,
        Or.inr ⟨x, (glue_of_coe_eq_zero hcA x hs).symm⟩⟩
    · exact Or.inl (Or.inl ⟨hO_of x s hxs hs.le, glue_mem_left hcA x hs⟩)
  · rintro p ((⟨hpO, hpA⟩ | ⟨hpO', hpB⟩) | ⟨⟨hpO, hpO'⟩, (hpA | hpB) | hpR⟩)
    · exact hmemA p (Or.inl hpA) hpO
    · exact hmemB p hpB hpO'
    · exact hmemA p (Or.inl hpA) hpO
    · exact hmemB p hpB hpO'
    · exact hmemA p (Or.inr hpR) hpO
private theorem isOpenMap_glue (hcA : IsCollar (sideRestrict f A) cA)
    (hcB : IsCollar (sideRestrict f B) cB) (hA : IsOpen A) (hB : IsOpen B)
    (hW : IsOpen (A ∪ B ∪ range f)) : IsOpenMap (glue cA cB) := by
  intro S hS
  obtain ⟨O, hO, hOS⟩ := isOpen_induced_iff.1 (hcA.isOpenEmbedding.isOpenMap _
    (hS.preimage (continuous_fst.prodMk (continuous_posBall.comp continuous_snd))))
  obtain ⟨O', hO', hOS'⟩ := isOpen_induced_iff.1 (hcB.isOpenEmbedding.isOpenMap _
    (hS.preimage (continuous_fst.prodMk (continuous_negBall.comp continuous_snd))))
  have hmemA : ∀ p, p ∈ A ∪ range f → p ∈ O → p ∈ glue cA cB '' S := fun p hp hpO => by
    have hp' : (⟨p, hp⟩ : ↥(A ∪ range f)) ∈ ((↑) : ↥(A ∪ range f) → M) ⁻¹' O := hpO
    rw [hOS] at hp'
    obtain ⟨q, hq, hqp⟩ := hp'
    exact ⟨(q.1, posBall q.2), hq, by rw [glue_posBall, hqp]⟩
  have hmemB : ∀ p, p ∈ B → p ∈ O' → p ∈ glue cA cB '' S := fun p hp hpO => by
    have hp' : (⟨p, Or.inl hp⟩ : ↥(B ∪ range f)) ∈ ((↑) : ↥(B ∪ range f) → M) ⁻¹' O' := hpO
    rw [hOS'] at hp'
    obtain ⟨q, hq, hqp⟩ := hp'
    exact ⟨(q.1, negBall q.2), hq, by rw [glue_negBall hcA hcB, hqp]⟩
  have hO_of : ∀ x s, (x, s) ∈ S → 0 ≤ (s : ℝ) → glue cA cB (x, s) ∈ O := fun x s hxs hs => by
    have hmem : cA (x, biDepth s) ∈ ((↑) : ↥(A ∪ range f) → M) ⁻¹' O :=
      hOS ▸ ⟨(x, biDepth s), by simpa [posBall_biDepth hs] using hxs, rfl⟩
    simpa only [glue, hs, ↓reduceIte, mem_preimage] using hmem
  have hO'_of : ∀ x s, (x, s) ∈ S → (s : ℝ) ≤ 0 → glue cA cB (x, s) ∈ O' := fun x s hxs hs => by
    have hmem : cB (x, biDepth s) ∈ ((↑) : ↥(B ∪ range f) → M) ⁻¹' O' :=
      hOS' ▸ ⟨(x, biDepth s), by simpa [negBall_biDepth hs] using hxs, rfl⟩
    have hglue : glue cA cB (x, s) = cB (x, biDepth s) := by
      simpa only [negBall_biDepth hs] using glue_negBall hcA hcB (x, biDepth s)
    rwa [mem_preimage, ← hglue] at hmem
  rw [image_glue_eq hcA hcB hmemA hmemB hO_of hO'_of]
  exact ((hO.inter hA).union (hO'.inter hB)).union ((hO.inter hO').inter hW)
private theorem exists_isBicollar_of_isCollar (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hfB : Disjoint (range f) B) (hW : IsOpen (A ∪ B ∪ range f))
    (hcA : IsCollar (sideRestrict f A) cA) (hcB : IsCollar (sideRestrict f B) cB) :
    ∃ b : N × ℝ → M, IsBicollar f b ∧ MapsTo b (univ ×ˢ Ioi 0) A ∧
      MapsTo b (univ ×ˢ Iio 0) B := by
  have hg : IsOpenEmbedding (glue cA cB) := .of_continuous_injective_isOpenMap
    (continuous_glue hcA hcB) (injective_glue hcA hcB hAB hfB) (isOpenMap_glue hcA hcB hA hB hW)
  let e : ℝ ≃ₜ ball (0 : ℝ) 1 := Homeomorph.unitBall
  have he : ∀ t : ℝ, (e t : ℝ) = (√(1 + ‖t‖ ^ 2))⁻¹ * t := fun t => by
    rw [Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply, smul_eq_mul]
  have he0 : ∀ t : ℝ, 0 < (√(1 + ‖t‖ ^ 2))⁻¹ := fun t => inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  refine ⟨glue cA cB ∘ Prod.map id e,
    ⟨hg.comp ((Homeomorph.refl N).prodCongr e).isOpenEmbedding,
      fun x => glue_of_coe_eq_zero hcA x Homeomorph.coe_unitBall_apply_zero⟩, ?_, ?_⟩
  · exact fun p hp => glue_mem_left hcA _ (by rw [he]; exact mul_pos (he0 _) hp.2)
  · exact fun p hp => glue_mem_right hcB _ (by rw [he]; exact mul_neg_of_pos_of_neg (he0 _) hp.2)
end Brown
namespace IsLocallyBicollaredWithSides
theorem exists_isBicollar [CompactSpace N] [T2Space M] (h : IsLocallyBicollaredWithSides f A B)
    (hf : Injective f) (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B) :
    ∃ b : N × ℝ → M, IsBicollar f b ∧ MapsTo b (univ ×ˢ Ioi 0) A ∧
      MapsTo b (univ ×ˢ Iio 0) B := by
  obtain ⟨cA, hcA⟩ := isCollared_iff.1
    ((h.isLocallyCollared_sideRestrict hA hB hAB).isCollared (hf.codRestrict _))
  obtain ⟨cB, hcB⟩ := isCollared_iff.1
    ((h.swap.isLocallyCollared_sideRestrict hB hA hAB.symm).isCollared (hf.codRestrict _))
  exact exists_isBicollar_of_isCollar hA hB hAB (h.disjoint_range_right hB hAB)
    (h.isOpen_union_union_range hA hB) hcA hcB
theorem isBicollared [CompactSpace N] [T2Space M] (h : IsLocallyBicollaredWithSides f A B)
    (hf : Injective f) (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B) :
    IsBicollared f :=
  let ⟨_, hb, _⟩ := h.exists_isBicollar hf hA hB hAB
  hb.isBicollared
end IsLocallyBicollaredWithSides
theorem isBicollared_iff_injective_and_exists_isLocallyBicollaredWithSides [CompactSpace N]
    [T2Space M] : IsBicollared f ↔ Injective f ∧ ∃ A B : Set M, IsOpen A ∧ IsOpen B ∧
      Disjoint A B ∧ IsLocallyBicollaredWithSides f A B := by
  refine ⟨fun h => ?_, fun ⟨hf, _, _, hA, hB, hAB, h⟩ => h.isBicollared hf hA hB hAB⟩
  obtain ⟨b, hb⟩ := isBicollared_iff.1 h
  exact ⟨hb.injective, _, _, hb.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioi),
    hb.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Iio), hb.disjoint_image_Ioi_Iio,
    hb.isLocallyBicollaredWithSides⟩
end TauCeti
end

-- TauCeti.Topology.Connected.Basic
noncomputable section
open Filter Function Set Topology
variable {α ι : Type*} [TopologicalSpace α]
theorem IsPreconnected.mem_closure_connectedComponentIn {β : Type*} [TopologicalSpace β]
    {s : Set α} {u : Set β} {f : α → β} (hs : IsPreconnected s) (hf : ContinuousOn f s)
    {x t : α} (hx : x ∈ s) (ht : t ∈ closure s) (hft : ContinuousWithinAt f s t)
    (hu : MapsTo f s u) : f t ∈ closure (_root_.connectedComponentIn u (f x)) := by
  exact hft.mem_closure ht (image_subset_iff.mp ((hs.image f hf).subset_connectedComponentIn
    (mem_image_of_mem f hx) (image_subset_iff.mpr hu)))
theorem IsPreconnected.subset_of_subset_iUnion {s : Set α} {u : ι → Set α}
    (hs : IsPreconnected s) (hu : ∀ i, IsOpen (u i)) (hdisj : Pairwise (Disjoint on u))
    (hsu : s ⊆ ⋃ i, u i) {i : ι} (hsi : (s ∩ u i).Nonempty) : s ⊆ u i := by
  classical
  refine hs.subset_left_of_subset_union (v := ⋃ (j) (_ : j ≠ i), u j) (hu i)
    (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hu j)
    (disjoint_iUnion₂_right.2 fun j hj ↦ hdisj (Ne.symm hj)) (fun x hx ↦ ?_) hsi
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hsu hx)
  by_cases hji : j = i
  · exact Or.inl (hji ▸ hj)
  · exact Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩)
theorem IsPreconnected.transGen_of_iUnion_of_isClosed {s : ι → Set α} (hf : LocallyFinite s)
    (hs : IsPreconnected (⋃ n, s n)) (hs' : ∀ i, IsClosed (s i)) (i j : ι)
    (hi : (s i).Nonempty) (hj : (s j).Nonempty) :
    Relation.TransGen (fun a b ↦ (s a ∩ s b).Nonempty) i j := by
  by_contra hij
  let S : Set ι := {k | Relation.TransGen (fun a b ↦ (s a ∩ s b).Nonempty) i k}
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  have hiS : i ∈ S := Relation.TransGen.single ⟨a, ha, ha⟩
  have hcl (T : Set ι) : IsClosed (⋃ k ∈ T, s k) := by
    rw [biUnion_eq_iUnion]
    exact (hf.comp_injective Subtype.val_injective).isClosed_iUnion fun k ↦ hs' k
  obtain ⟨x, -, hxU, hxV⟩ := isPreconnected_closed_iff.mp hs (⋃ k ∈ S, s k) (⋃ k ∈ Sᶜ, s k)
    (hcl S) (hcl Sᶜ) (iSup_split s (· ∈ S)).le
    ⟨a, mem_iUnion_of_mem i ha, mem_iUnion₂_of_mem hiS ha⟩
    ⟨b, mem_iUnion_of_mem j hb, mem_iUnion₂_of_mem hij hb⟩
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hxU
  obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hxV
  exact hl (hk.tail ⟨x, hxk, hxl⟩)
theorem IsPreconnected.eqOn_const_of_eventually_eq {β : Type*} [TopologicalSpace β] [T1Space β]
    {U : Set α} {f : α → β} {z : α} (hU : IsPreconnected U) (hz : z ∈ U)
    (hf : ∀ x ∈ U, ContinuousAt f x) (hlocal : ∀ x ∈ U, f x = f z → ∀ᶠ y in 𝓝 x, f y = f z) :
    EqOn f (const α (f z)) U := by
  have hsubset : U ⊆ {x | ∀ᶠ y in 𝓝 x, f y = f z} := by
    refine hU.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨z, hz, hlocal z hz rfl⟩ ?_
    rintro x ⟨hxcl, hxU⟩
    refine hlocal x hxU (by_contra fun hxz ↦ ?_)
    obtain ⟨y, hy, hyO⟩ := mem_closure_iff_nhds.mp hxcl _
      ((hf x hxU).preimage_mem_nhds (isOpen_ne.mem_nhds hxz))
    exact hy hyO.self_of_nhds
  exact fun x hx ↦ (hsubset hx).self_of_nhds
theorem IsOpen.not_isPreconnected_iff {s : Set α} (hs : IsOpen s) :
    ¬ IsPreconnected s ↔
      ∃ a b, IsOpen a ∧ IsOpen b ∧ a.Nonempty ∧ b.Nonempty ∧ Disjoint a b ∧ s = a ∪ b := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · simp only [IsPreconnected, not_forall, not_nonempty_iff_eq_empty, exists_prop] at h
    obtain ⟨u, v, hu, hv, huv, hsu, hsv, hsuv⟩ := h
    exact ⟨s ∩ u, s ∩ v, hs.inter hu, hs.inter hv, hsu, hsv,
      disjoint_iff_inter_eq_empty.2 (by rw [inter_inter_inter_comm, inter_self, hsuv]),
      by rw [← inter_union_distrib_left, inter_eq_left.2 huv]⟩
  · rintro ⟨a, b, ha, hb, ⟨x, hx⟩, ⟨y, hy⟩, hab, rfl⟩ h
    obtain ⟨z, -, hza, hzb⟩ := h a b ha hb subset_rfl ⟨x, Or.inl hx, hx⟩ ⟨y, Or.inr hy, hy⟩
    exact disjoint_left.1 hab hza hzb
namespace TauCeti
theorem connectedComponentIn_eq_singleton [T1Space α] {s : Set α} {x : α} (hx : x ∈ s)
    (hiso : ∀ᶠ z in 𝓝 x, z ∈ s → z = x) : connectedComponentIn s x = {x} := by
  obtain ⟨U, hUx, hU, hxU⟩ := eventually_nhds_iff.1 hiso
  refine (subset_singleton_iff.2 fun z hz ↦ ?_).antisymm
    (singleton_subset_iff.2 (mem_connectedComponentIn hx))
  by_contra hzx
  obtain ⟨y, hy, hyU, hyx⟩ := isPreconnected_connectedComponentIn U {x}ᶜ hU isOpen_compl_singleton
    (fun y _ ↦ (eq_or_ne y x).elim (fun hyx ↦ Or.inl (hyx ▸ hxU)) Or.inr)
    ⟨x, mem_connectedComponentIn hx, hxU⟩ ⟨z, hz, hzx⟩
  exact hyx (hUx y hyU (connectedComponentIn_subset _ _ hy))
end TauCeti
theorem Filter.Tendsto.exists_mem_tendsto_nhds {β : Type*} [T2Space α] {f : β → α}
    {l : Filter β} [l.NeBot] {S : Set α} (hS : S.Finite) (hf : Tendsto f l (𝓝ˢ S))
    (hl : ∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected (f '' t)) : ∃ y ∈ S, Tendsto f l (𝓝 y) := by
  obtain ⟨U, hU, hdisj⟩ := hS.t2_separation
  have hdisj' : Pairwise (Disjoint on fun y : S ↦ U y) :=
    fun a b hab ↦ hdisj a.2 b.2 (Subtype.coe_injective.ne hab)
  have hV : (⋃ y : S, U y) ∈ 𝓝ˢ S :=
    (isOpen_iUnion fun y : S ↦ (hU y).2).mem_nhdsSet.2 fun y hy ↦
      mem_iUnion_of_mem ⟨y, hy⟩ (hU y).1
  obtain ⟨t, ht, hts, htc⟩ := hl _ (hf hV)
  obtain ⟨x, hx⟩ := l.nonempty_of_mem ht
  obtain ⟨y₀, hy₀⟩ := mem_iUnion.1 (hts hx)
  have hsub : f '' t ⊆ U y₀ :=
    htc.subset_of_subset_iUnion (fun y : S ↦ (hU y).2) hdisj' (image_subset_iff.2 hts)
      ⟨f x, mem_image_of_mem f hx, hy₀⟩
  refine ⟨y₀, y₀.2, fun W hW ↦ ?_⟩
  have hW' : (W ∩ U y₀ ∪ ⋃ y : {y : S // y ≠ y₀}, U y) ∈ 𝓝ˢ S := by
    refine mem_nhdsSet_iff_forall.2 fun y hy ↦ ?_
    by_cases hyy : (⟨y, hy⟩ : S) = y₀
    · subst hyy
      exact mem_of_superset (inter_mem hW ((hU _).2.mem_nhds (hU _).1)) subset_union_left
    · exact mem_of_superset ((hU y).2.mem_nhds (hU y).1)
        (subset_union_of_subset_right
          (subset_iUnion (fun y : {y : S // y ≠ y₀} ↦ U y) ⟨⟨y, hy⟩, hyy⟩) _)
  filter_upwards [hf hW', mem_map.2 (mem_of_superset ht (image_subset_iff.1 hsub))] with z hzW hz₀
  rcases hzW with hz | hz
  · exact hz.1
  · obtain ⟨y, hy⟩ := mem_iUnion.1 hz
    exact absurd (hdisj' y.2 |>.ne_of_mem hy hz₀) (by simp)
theorem IsCompact.isPreconnected_image_iff_of_injOn {β : Type*} [TopologicalSpace β] [T2Space β]
    {f : α → β} {K : Set α} (hK : IsCompact K) (hf : ContinuousOn f K) (hinj : InjOn f K) :
    IsPreconnected (f '' K) ↔ IsPreconnected K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [isPreconnected_iff_preconnectedSpace (s := K), preconnectedSpace_iff_univ,
    ← (hf.domRestrict.isClosedEmbedding hinj.injective).isInducing.isPreconnected_image, image_univ,
    range_domRestrict]
namespace TauCeti
theorem reflTransGen_inter_nonempty_of_isOpen_cover {t : Set ι} {V : ι → Set α}
    (hU : IsPreconnected (⋃ i ∈ t, V i)) (hV : ∀ i ∈ t, IsOpen (V i))
    {i₀ : ι} (hi₀ : i₀ ∈ t) (hVi₀ : (V i₀).Nonempty) {j : ι} (hj : j ∈ t)
    (hVj : (V j).Nonempty) :
    Relation.ReflTransGen (fun i j ↦ i ∈ t ∧ j ∈ t ∧ (V i ∩ V j).Nonempty) i₀ j := by
  have hU' : IsPreconnected (⋃ k : t, V k) := by
    convert hU using 1
    ext
    simp
  exact (hU'.transGen_of_iUnion (fun k ↦ hV k k.2) ⟨i₀, hi₀⟩ ⟨j, hj⟩
    hVi₀ hVj).to_reflTransGen.lift Subtype.val (fun k l hkl ↦ ⟨k.2, l.2, hkl⟩)
end TauCeti
end

-- TauCeti.Geometry.Manifold.LocallyFlat.Separation
noncomputable section
namespace TauCeti
open Function Filter Metric Set Topology
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {f : N → M} {A B : Set M}
namespace IsLocallyBicollared
theorem exists_isPreconnected_isBicollar [LocallyConnectedSpace N] (h : IsLocallyBicollared f)
    (hf : IsEmbedding f) (x : N) :
    ∃ U : Set N, IsOpen U ∧ x ∈ U ∧ IsPreconnected U ∧ ∃ b : U × ℝ → M,
      IsBicollar (f ∘ ((↑) : U → N)) b ∧ b ⁻¹' range f = univ ×ˢ ({0} : Set ℝ) := by
  obtain ⟨U, hU, hxU, hb⟩ := isLocallyBicollared_iff.1 h x
  obtain ⟨b, hb⟩ := isBicollared_iff.1 hb
  obtain ⟨O, hO, hOU⟩ := hf.isInducing.isOpen_iff.1 hU
  have hbO : b ⁻¹' O ∈ 𝓝 ((⟨x, hxU⟩ : U), (0 : ℝ)) := by
    refine (hO.preimage hb.isOpenEmbedding.continuous).mem_nhds ?_
    rw [mem_preimage, hb.apply_zero, comp_apply, ← mem_preimage, hOU]
    exact hxU
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hbO
  obtain ⟨ε, hε, hεv⟩ := Metric.mem_nhds_iff.1 hv
  set W : Set N := (↑) '' interior u
  have hW : IsOpen W := hU.isOpenMap_subtype_val _ isOpen_interior
  have hxW : x ∈ W := ⟨⟨x, hxU⟩, mem_interior_iff_mem_nhds.2 hu, rfl⟩
  set V : Set N := connectedComponentIn W x
  have hV : IsOpen V := hW.connectedComponentIn
  have hVW : V ⊆ W := connectedComponentIn_subset _ _
  have hVU : V ⊆ U := fun y hy => by
    obtain ⟨z, -, rfl⟩ := hVW hy
    exact z.2
  have hVu : ∀ y : V, inclusion hVU y ∈ u := fun y => by
    obtain ⟨z, hz, hzy⟩ := hVW y.2
    obtain rfl : z = inclusion hVU y := Subtype.ext hzy
    exact interior_subset hz
  set ρ := OpenPartialHomeomorph.univBall (0 : ℝ) ε
  have hρ : IsOpenEmbedding ρ := ρ.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hρv : ∀ t, ρ t ∈ v := fun t => hεv <| by
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℝ) hε]
    exact ρ.map_source (by simp [ρ])
  have hb' : IsBicollar (f ∘ ((↑) : V → N)) (b ∘ Prod.map (inclusion hVU) ρ) :=
    ⟨hb.isOpenEmbedding.comp ((IsOpenEmbedding.inclusion hVU
      (hV.preimage continuous_subtype_val)).prodMap hρ), fun y => by
        simp [ρ, hb.apply_zero]⟩
  refine ⟨V, hV, mem_connectedComponentIn hxW, isPreconnected_connectedComponentIn, _, hb', ?_⟩
  ext ⟨y, t⟩
  refine ⟨fun ⟨z, hz⟩ => ⟨mem_univ _, ?_⟩, fun ⟨_, ht⟩ => ?_⟩
  · have hzU : z ∈ U := by
      rw [← hOU, mem_preimage, hz]
      exact huv ⟨hVu y, hρv t⟩
    have hmem : (inclusion hVU y, ρ t) ∈ b ⁻¹' range (f ∘ ((↑) : U → N)) :=
      ⟨⟨z, hzU⟩, hz⟩
    rw [hb.preimage_range] at hmem
    refine hρ.injective ?_
    simpa [ρ] using hmem.2
  · obtain rfl : t = 0 := ht
    exact ⟨y, (hb'.apply_zero y).symm⟩
private theorem image_subset_of_inter_nonempty {U : Set N} (hU : IsPreconnected U)
    {b : U × ℝ → M} (hb : IsBicollar (f ∘ ((↑) : U → N)) b)
    (hbf : b ⁻¹' range f = univ ×ˢ ({0} : Set ℝ)) {s : Set ℝ} (hs : IsPreconnected s)
    (hs0 : (0 : ℝ) ∉ s) (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hcompl : (range f)ᶜ = A ∪ B) (hsA : (b '' (univ ×ˢ s) ∩ A).Nonempty) :
    b '' (univ ×ˢ s) ⊆ A := by
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hU
  refine IsPreconnected.subset_left_of_subset_union hA hB hAB ?_ hsA
    ((isPreconnected_univ.prod hs).image _ hb.isOpenEmbedding.continuous.continuousOn)
  rintro _ ⟨q, hq, rfl⟩
  rw [← hcompl]
  intro hqf
  rw [← mem_preimage, hbf] at hqf
  exact hs0 (hqf.2 ▸ hq.2)
omit [TopologicalSpace N] in
private theorem image_subset_or_image_subset {U : Type*} [TopologicalSpace U]
    [PreconnectedSpace U] {g : U → M} {b : U × ℝ → M} (hb : IsBicollar g b)
    (hbf : b ⁻¹' range f = univ ×ˢ ({0} : Set ℝ)) {s : Set ℝ} (hs : IsPreconnected s)
    (hs0 : (0 : ℝ) ∉ s) (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hcompl : (range f)ᶜ = A ∪ B) :
    b '' (univ ×ˢ s) ⊆ A ∨ b '' (univ ×ˢ s) ⊆ B := by
  refine ((isPreconnected_univ.prod hs).image _
    hb.isOpenEmbedding.continuous.continuousOn).subset_or_subset hA hB hAB ?_
  rintro _ ⟨q, hq, rfl⟩
  rw [← hcompl]
  intro hqf
  rw [← mem_preimage, hbf] at hqf
  exact hs0 (hqf.2 ▸ hq.2)
omit [TopologicalSpace N] in
private theorem notMem_closure_of_image_subset {U : Type*} [TopologicalSpace U] {g : U → M}
    {b : U × ℝ → M} (hb : IsBicollar g b) (hgf : ∀ y, g y ∈ range f) (hAB : Disjoint A B)
    (hcompl : (range f)ᶜ = A ∪ B) (hpos : b '' (univ ×ˢ Ioi 0) ⊆ A)
    (hneg : b '' (univ ×ˢ Iio 0) ⊆ A) (y : U) : g y ∉ closure B := by
  intro hy
  obtain ⟨_, ⟨⟨u, t⟩, rfl⟩, hB'⟩ := mem_closure_iff_nhds.1 hy (range b)
    (hb.isOpenEmbedding.isOpen_range.mem_nhds ⟨(y, 0), hb.apply_zero y⟩)
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact disjoint_left.1 hAB (hneg ⟨(u, t), ⟨mem_univ _, ht⟩, rfl⟩) hB'
  · exact (hcompl ▸ subset_union_right : B ⊆ (range f)ᶜ) hB' (hb.apply_zero u ▸ hgf u)
  · exact disjoint_left.1 hAB (hpos ⟨(u, t), ⟨mem_univ _, ht⟩, rfl⟩) hB'
theorem isLocallyBicollaredWithSides_of_range_subset_closure [LocallyConnectedSpace N]
    (h : IsLocallyBicollared f) (hf : IsEmbedding f) (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hcompl : (range f)ᶜ = A ∪ B) (hfA : range f ⊆ closure A)
    (hfB : range f ⊆ closure B) : IsLocallyBicollaredWithSides f A B := by
  refine isLocallyBicollaredWithSides_iff.2 fun x => ?_
  obtain ⟨U, hU, hxU, hUc, b, hb, hbf⟩ := h.exists_isPreconnected_isBicollar hf x
  have hcompl' : (range f)ᶜ = B ∪ A := hcompl.trans (union_comm _ _)
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hUc
  have hpos := image_subset_or_image_subset hb hbf (isPreconnected_Ioi (a := (0 : ℝ)))
    (by simp) hA hB hAB hcompl
  have hneg := image_subset_or_image_subset hb hbf (isPreconnected_Iio (a := (0 : ℝ)))
    (by simp) hA hB hAB hcompl
  have hx : f ((⟨x, hxU⟩ : U) : N) ∈ range f := mem_range_self _
  refine ⟨U, hU, hxU, ?_⟩
  rcases hpos with hpA | hpB <;> rcases hneg with hnA | hnB
  · exact absurd (hfB hx)
      (notMem_closure_of_image_subset (f := f) hb (fun _ => mem_range_self _) hAB hcompl hpA hnA _)
  · exact ⟨b, hb, fun p hp => hpA ⟨p, hp, rfl⟩, fun p hp => hnB ⟨p, hp, rfl⟩⟩
  · refine ⟨_, hb.comp_prodMap_id_neg, fun p hp => hnA ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩,
      fun p hp => hpB ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩⟩
    · exact neg_neg_of_pos (show 0 < p.2 from hp.2)
    · exact neg_pos.2 (show p.2 < 0 from hp.2)
  · exact absurd (hfA hx)
      (notMem_closure_of_image_subset (f := f) hb (fun _ => mem_range_self _) hAB.symm hcompl' hpB
        hnB _)
theorem range_subset_closure [PreconnectedSpace N] [LocallyConnectedSpace N]
    [PreconnectedSpace M] (h : IsLocallyBicollared f) (hf : IsEmbedding f) (hA : IsOpen A)
    (hB : IsOpen B) (hAB : Disjoint A B) (hcompl : (range f)ᶜ = A ∪ B) (hA₀ : A.Nonempty) :
    range f ⊆ closure A := by
  have hAf : Disjoint A (range f) := by
    rw [disjoint_comm, ← subset_compl_iff_disjoint_left, hcompl]
    exact subset_union_left
  have hopen : IsOpen (f ⁻¹' closure A) := by
    refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
    obtain ⟨U, hU, hxU, hUc, b, hb, hbf⟩ := h.exists_isPreconnected_isBicollar hf x
    refine ⟨U, fun y hy => ?_, hU, hxU⟩
    rw [mem_preimage]
    obtain ⟨_, ⟨⟨u, t⟩, rfl⟩, hbA⟩ := mem_closure_iff_nhds.1 hx (range b)
      (hb.isOpenEmbedding.isOpen_range.mem_nhds ⟨(⟨x, hxU⟩, 0), hb.apply_zero _⟩)
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact closure_mono (image_subset_of_inter_nonempty hUc hb hbf (isPreconnected_Iio (a := (0 : ℝ)))
        (by simp) hA hB hAB hcompl ⟨_, ⟨(u, t), ⟨mem_univ _, ht⟩, rfl⟩, hbA⟩)
        (hb.apply_mem_closure_image (by simp) ⟨y, hy⟩)
    · exact absurd ⟨u, (hb.apply_zero u).symm⟩ (disjoint_left.1 hAf hbA)
    · exact closure_mono (image_subset_of_inter_nonempty hUc hb hbf (isPreconnected_Ioi (a := (0 : ℝ)))
        (by simp) hA hB hAB hcompl ⟨_, ⟨(u, t), ⟨mem_univ _, ht⟩, rfl⟩, hbA⟩)
        (hb.apply_mem_closure_image (by simp) ⟨y, hy⟩)
  rcases isClopen_iff.1 ⟨isClosed_closure.preimage hf.continuous, hopen⟩ with h0 | h1
  · 
    have hcl : closure A = A := by
      refine Subset.antisymm (fun p hp => ?_) subset_closure
      have hpB : p ∉ B := disjoint_left.1 (hAB.closure_left hB) hp
      have hpf : p ∉ range f := by
        rintro ⟨y, rfl⟩
        exact (eq_empty_iff_forall_notMem.1 h0 y) hp
      have hp' : p ∈ A ∪ B := hcompl ▸ hpf
      exact hp'.resolve_right hpB
    rcases isClopen_iff.1 ⟨hcl ▸ isClosed_closure, hA⟩ with hA' | hA'
    · exact absurd hA' hA₀.ne_empty
    · rintro _ ⟨y, rfl⟩
      exact absurd (by rw [mem_preimage, hcl, hA']; trivial) (eq_empty_iff_forall_notMem.1 h0 y)
  · rintro _ ⟨y, rfl⟩
    exact (h1 ▸ mem_univ y : y ∈ f ⁻¹' closure A)
theorem isLocallyBicollaredWithSides [PreconnectedSpace N] [LocallyConnectedSpace N]
    [PreconnectedSpace M] (h : IsLocallyBicollared f) (hf : IsEmbedding f) (hA : IsOpen A)
    (hB : IsOpen B) (hAB : Disjoint A B) (hcompl : (range f)ᶜ = A ∪ B) (hA₀ : A.Nonempty)
    (hB₀ : B.Nonempty) : IsLocallyBicollaredWithSides f A B :=
  h.isLocallyBicollaredWithSides_of_range_subset_closure hf hA hB hAB hcompl
    (h.range_subset_closure hf hA hB hAB hcompl hA₀)
    (h.range_subset_closure hf hB hA hAB.symm (hcompl.trans (union_comm _ _)) hB₀)
theorem exists_isBicollar [CompactSpace N] [PreconnectedSpace N] [LocallyConnectedSpace N]
    [T2Space M] [PreconnectedSpace M] (h : IsLocallyBicollared f) (hf : Injective f)
    (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B) (hcompl : (range f)ᶜ = A ∪ B)
    (hA₀ : A.Nonempty) (hB₀ : B.Nonempty) :
    ∃ b : N × ℝ → M, IsBicollar f b ∧ MapsTo b (univ ×ˢ Ioi 0) A ∧
      MapsTo b (univ ×ˢ Iio 0) B :=
  (h.isLocallyBicollaredWithSides (h.continuous.isClosedEmbedding hf).isEmbedding hA hB hAB
    hcompl hA₀ hB₀).exists_isBicollar hf hA hB hAB
theorem isBicollared_of_not_isPreconnected_compl_range [CompactSpace N] [PreconnectedSpace N]
    [LocallyConnectedSpace N] [T2Space M] [PreconnectedSpace M] (h : IsLocallyBicollared f)
    (hf : Injective f) (hsep : ¬ IsPreconnected (range f)ᶜ) : IsBicollared f := by
  obtain ⟨A, B, hA, hB, hA₀, hB₀, hAB, hcompl⟩ :=
    ((isCompact_range h.continuous).isClosed.isOpen_compl.not_isPreconnected_iff).1 hsep
  obtain ⟨b, hb, -⟩ := h.exists_isBicollar hf hA hB hAB hcompl hA₀ hB₀
  exact hb.isBicollared
end IsLocallyBicollared
namespace IsBicollar
variable {b : N × ℝ → M}
private theorem isClosed_of_mapsTo_of_mapsTo (h : IsBicollar f b) (hA : IsOpen A)
    (hAB : Disjoint A B) (hcompl : (range f)ᶜ = A ∪ B) (hpos : MapsTo b (univ ×ˢ Ioi 0) A)
    (hneg : MapsTo b (univ ×ˢ Iio 0) A) : IsClosed B := by
  refine closure_subset_iff_isClosed.1 fun z hz => ?_
  have hzf : z ∉ range f := by
    rintro ⟨x, rfl⟩
    exact IsLocallyBicollared.notMem_closure_of_image_subset h (fun _ => mem_range_self _) hAB
      hcompl hpos.image_subset hneg.image_subset x hz
  exact ((hcompl ▸ hzf : z ∈ A ∪ B)).resolve_left
    (disjoint_right.1 (hAB.closure_right hA) hz)
theorem mapsTo_and_mapsTo_or_mapsTo_and_mapsTo [PreconnectedSpace N] [PreconnectedSpace M]
    (h : IsBicollar f b) (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hcompl : (range f)ᶜ = A ∪ B) (hA₀ : A.Nonempty) (hB₀ : B.Nonempty) :
    MapsTo b (univ ×ˢ Ioi 0) A ∧ MapsTo b (univ ×ˢ Iio 0) B ∨
      MapsTo b (univ ×ˢ Ioi 0) B ∧ MapsTo b (univ ×ˢ Iio 0) A := by
  have hside {s : Set ℝ} (hs : IsPreconnected s) (hs0 : (0 : ℝ) ∉ s) :
      MapsTo b (univ ×ˢ s) A ∨ MapsTo b (univ ×ˢ s) B := by
    simpa only [mapsTo_iff_image_subset] using
      IsLocallyBicollared.image_subset_or_image_subset h h.preimage_range hs hs0 hA hB hAB hcompl
  have hne {A' B' : Set M} (hA' : IsOpen A') (hB' : IsOpen B') (hAB' : Disjoint A' B')
      (hcompl' : (range f)ᶜ = A' ∪ B') (hA'₀ : A'.Nonempty) (hB'₀ : B'.Nonempty)
      (hpos : MapsTo b (univ ×ˢ Ioi 0) A') (hneg : MapsTo b (univ ×ˢ Iio 0) A') : False := by
    rcases isClopen_iff.1 ⟨h.isClosed_of_mapsTo_of_mapsTo hA' hAB' hcompl' hpos hneg, hB'⟩ with
      hB'e | hB'u
    · exact hB'₀.ne_empty hB'e
    · obtain ⟨z, hz⟩ := hA'₀
      exact disjoint_left.1 hAB' hz (hB'u ▸ mem_univ z)
  rcases hside (isPreconnected_Ioi (a := (0 : ℝ))) (by simp) with hpA | hpB <;>
    rcases hside (isPreconnected_Iio (a := (0 : ℝ))) (by simp) with hnA | hnB
  · exact (hne hA hB hAB hcompl hA₀ hB₀ hpA hnA).elim
  · exact Or.inl ⟨hpA, hnB⟩
  · exact Or.inr ⟨hpB, hnA⟩
  · exact (hne hB hA hAB.symm (hcompl.trans (union_comm _ _)) hB₀ hA₀ hpB hnB).elim
theorem exists_isOpen_compl_range_eq_union [CompactSpace N] [PreconnectedSpace N] [T2Space M]
    [PreconnectedSpace M] (h : IsBicollar f b) (hsep : ¬ IsPreconnected (range f)ᶜ) :
    ∃ A B : Set M, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ (range f)ᶜ = A ∪ B ∧
      MapsTo b (univ ×ˢ Ioi 0) A ∧ MapsTo b (univ ×ˢ Iio 0) B := by
  obtain ⟨A, B, hA, hB, hA₀, hB₀, hAB, hcompl⟩ :=
    ((isCompact_range h.continuous).isClosed.isOpen_compl.not_isPreconnected_iff).1 hsep
  rcases h.mapsTo_and_mapsTo_or_mapsTo_and_mapsTo hA hB hAB hcompl hA₀ hB₀ with
    ⟨hpos, hneg⟩ | ⟨hpos, hneg⟩
  · exact ⟨A, B, hA, hB, hAB, hcompl, hpos, hneg⟩
  · exact ⟨B, A, hB, hA, hAB.symm, hcompl.trans (union_comm _ _), hpos, hneg⟩
theorem closure_eq_union_range (h : IsBicollar f b) (hB : IsOpen B) (hAB : Disjoint A B)
    (hcompl : (range f)ᶜ = A ∪ B) {s : Set ℝ} (hs : (0 : ℝ) ∈ closure s)
    (hside : MapsTo b (univ ×ˢ s) A) : closure A = A ∪ range f := by
  refine Subset.antisymm (fun z hz => ?_) (union_subset subset_closure ?_)
  · 
    by_cases hzf : z ∈ range f
    · exact Or.inr hzf
    · exact Or.inl ((hcompl ▸ hzf : z ∈ A ∪ B).resolve_right
        (disjoint_left.1 (hAB.closure_left hB) hz))
  · rintro _ ⟨x, rfl⟩
    exact closure_mono hside.image_subset (h.apply_mem_closure_image hs x)
theorem frontier_eq_range (h : IsBicollar f b) (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hcompl : (range f)ᶜ = A ∪ B) {s : Set ℝ} (hs : (0 : ℝ) ∈ closure s)
    (hside : MapsTo b (univ ×ˢ s) A) : frontier A = range f := by
  have hfA : Disjoint (range f) A := by
    rw [← subset_compl_iff_disjoint_left, hcompl]
    exact subset_union_left
  rw [frontier, h.closure_eq_union_range hB hAB hcompl hs hside, hA.interior_eq, union_sdiff_left,
    hfA.sdiff_eq_left]
theorem image_subset_connectedComponentIn [PreconnectedSpace N] (h : IsBicollar f b) {s : Set ℝ}
    (hs : IsPreconnected s) (h0 : (0 : ℝ) ∉ s) (x : N) {t : ℝ} (ht : t ∈ s) :
    b '' (univ ×ˢ s) ⊆ connectedComponentIn (range f)ᶜ (b (x, t)) :=
  ((isPreconnected_univ.prod hs).image b
    h.isOpenEmbedding.continuous.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem b ⟨mem_univ x, ht⟩)
    (image_subset_iff.2 fun _ hp hpf => h0 ((h.preimage_range.subset hpf).2 ▸ hp.2))
end IsBicollar
end TauCeti
end

-- TauCeti.Analysis.InnerProductSpace.LinearIsometry
noncomputable section
namespace LinearIsometry
open scoped InnerProductSpace
variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
theorem map_mem_orthogonal_singleton (f : E →ₗᵢ[𝕜] F) {v : E} {w : F} (hw : f v = w) {y : E}
    (hy : y ∈ (𝕜 ∙ v)ᗮ) : f y ∈ (𝕜 ∙ w)ᗮ := by
  subst hw
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hy ⊢
  rwa [f.inner_map_map]
def orthogonalComplementSingletonMap (f : E →ₗᵢ[𝕜] F) {v : E} {w : F} (hw : f v = w) :
    (𝕜 ∙ v)ᗮ →ₗᵢ[𝕜] (𝕜 ∙ w)ᗮ where
  toLinearMap := (f.toLinearMap.domRestrict (𝕜 ∙ v)ᗮ).codRestrict (𝕜 ∙ w)ᗮ fun y ↦
    f.map_mem_orthogonal_singleton hw y.2
  norm_map' y := f.norm_map y
@[simp]
theorem coe_orthogonalComplementSingletonMap_apply (f : E →ₗᵢ[𝕜] F) {v : E} {w : F} (hw : f v = w)
    (y : (𝕜 ∙ v)ᗮ) : (f.orthogonalComplementSingletonMap hw y : F) = f y :=
  (rfl)
section ProdOrthogonalRange
variable [CompleteSpace E]
def prodOrthogonalRangeEquiv (f : E →ₗᵢ[𝕜] F) :
    (E × (LinearMap.range f.toLinearMap)ᗮ) ≃L[𝕜] F :=
  haveI : CompleteSpace (LinearMap.range f.toLinearMap) :=
    f.equivRange.symm.toIsometryEquiv.completeSpace
  ((f.equivRange.toContinuousLinearEquiv.prodCongr (.refl 𝕜 _)).trans
    (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).symm).trans
    (LinearMap.range f.toLinearMap).orthogonalDecomposition.symm.toContinuousLinearEquiv
@[simp]
theorem prodOrthogonalRangeEquiv_apply (f : E →ₗᵢ[𝕜] F) (u : E)
    (w : (LinearMap.range f.toLinearMap)ᗮ) : f.prodOrthogonalRangeEquiv (u, w) = f u + w := by
  simp [prodOrthogonalRangeEquiv]
theorem prodOrthogonalRangeEquiv_apply_zero (f : E →ₗᵢ[𝕜] F) (u : E) :
    f.prodOrthogonalRangeEquiv (u, 0) = f u := by
  simp
end ProdOrthogonalRange
section EuclideanSpace
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
theorem apply_eq_of_map_single {L : EuclideanSpace 𝕜 ι →ₗᵢ[𝕜] EuclideanSpace 𝕜 κ} {i : ι} {j : κ}
    (hL : L (EuclideanSpace.single i 1) = EuclideanSpace.single j 1) (u : EuclideanSpace 𝕜 ι) :
    L u j = u i := by
  have h := L.inner_map_map (EuclideanSpace.single i 1) u
  rw [hL] at h
  simpa [EuclideanSpace.inner_single_left] using h
end EuclideanSpace
end LinearIsometry
namespace LinearMap
open scoped InnerProductSpace
variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F] {x : E}
theorem eq_of_apply_eq_of_eqOn_orthogonal {f g : E →ₗ[𝕜] F} (hx : f x = g x)
    (h : ∀ v : (𝕜 ∙ x)ᗮ, f v = g v) : f = g := by
  apply ext_on_codisjoint (𝕜 ∙ x).isCompl_orthogonal.codisjoint
  · exact eqOn_span' (by simpa only [Set.eqOn_singleton] using hx)
  · intro v hv
    exact h ⟨v, hv⟩
end LinearMap
namespace LinearIsometryEquiv
open scoped InnerProductSpace
variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {x : E} {y : F}
noncomputable def extendOrthogonalComplement
    (e : (𝕜 ∙ x)ᗮ ≃ₗᵢ[𝕜] (𝕜 ∙ y)ᗮ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    E ≃ₗᵢ[𝕜] F :=
  (𝕜 ∙ x).orthogonalDecomposition.trans
    (((toSpanUnitSingleton x hx).symm.trans (toSpanUnitSingleton y hy)).withLpProdCongr 2 e |>.trans
      (𝕜 ∙ y).orthogonalDecomposition.symm)
@[simp]
theorem extendOrthogonalComplement_apply_smul_add
    (e : (𝕜 ∙ x)ᗮ ≃ₗᵢ[𝕜] (𝕜 ∙ y)ᗮ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (r : 𝕜) (v : (𝕜 ∙ x)ᗮ) :
    e.extendOrthogonalComplement hx hy (r • x + v) = r • y + e v := by
  have h : r • x + (v : E) =
      (𝕜 ∙ x).orthogonalDecomposition.symm (WithLp.toLp 2 (toSpanUnitSingleton x hx r, v)) := by
    simp
  simp only [h, extendOrthogonalComplement, trans_apply, apply_symm_apply, withLpProdCongr_apply,
    WithLp.toLp_fst, WithLp.toLp_snd, symm_apply_apply]
  simp
@[simp]
theorem extendOrthogonalComplement_apply_self
    (e : (𝕜 ∙ x)ᗮ ≃ₗᵢ[𝕜] (𝕜 ∙ y)ᗮ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    e.extendOrthogonalComplement hx hy x = y := by
  simpa using e.extendOrthogonalComplement_apply_smul_add hx hy 1 0
@[simp]
theorem extendOrthogonalComplement_apply_coe
    (e : (𝕜 ∙ x)ᗮ ≃ₗᵢ[𝕜] (𝕜 ∙ y)ᗮ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (v : (𝕜 ∙ x)ᗮ) : e.extendOrthogonalComplement hx hy v = e v := by
  simpa using e.extendOrthogonalComplement_apply_smul_add hx hy 0 v
theorem eq_extendOrthogonalComplement_iff
    (e : (𝕜 ∙ x)ᗮ ≃ₗᵢ[𝕜] (𝕜 ∙ y)ᗮ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (f : E →ₗᵢ[𝕜] F) :
    f = (e.extendOrthogonalComplement hx hy).toLinearIsometry ↔
      f x = y ∧ ∀ v : (𝕜 ∙ x)ᗮ, f v = e v := by
  refine ⟨?_, fun ⟨hfx, hf⟩ ↦ LinearIsometry.toLinearMap_injective ?_⟩
  · rintro rfl
    simp
  apply LinearMap.eq_of_apply_eq_of_eqOn_orthogonal (x := x)
  · simpa using hfx
  · simpa using hf
end LinearIsometryEquiv
namespace TauCeti
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def orthogonalLineIsometry (e : E) (he : ‖e‖ = 1) :
    WithLp 2 ((ℝ ∙ e)ᗮ × ℝ) ≃ₗᵢ[ℝ] E :=
  (LinearIsometryEquiv.withLpProdCongr 2 (.refl ℝ _) (.toSpanUnitSingleton e he)).trans
    ((LinearIsometryEquiv.withLpProdComm 2 ℝ _ _).trans
      (ℝ ∙ e).orthogonalDecomposition.symm)
@[simp]
theorem orthogonalLineIsometry_apply (e : E) (he : ‖e‖ = 1)
    (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    orthogonalLineIsometry e he (WithLp.toLp 2 (y, t)) = (y : E) + t • e := by
  simp [orthogonalLineIsometry, add_comm]
def orthogonalLineEquiv (e : E) (he : ‖e‖ = 1) : ((ℝ ∙ e)ᗮ × ℝ) ≃L[ℝ] E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (ℝ ∙ e)ᗮ ℝ).symm.trans
    (orthogonalLineIsometry e he).toContinuousLinearEquiv
theorem orthogonalLineEquiv_def (e : E) (he : ‖e‖ = 1) :
    orthogonalLineEquiv e he =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (ℝ ∙ e)ᗮ ℝ).symm.trans
        (orthogonalLineIsometry e he).toContinuousLinearEquiv := (rfl)
@[simp]
theorem orthogonalLineEquiv_apply (e : E) (he : ‖e‖ = 1)
    (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    orthogonalLineEquiv e he (y, t) = (y : E) + t • e :=
  orthogonalLineIsometry_apply e he y t
@[simp]
theorem orthogonalLineEquiv_symm_snd (e : E) (he : ‖e‖ = 1) (x : E) :
    ((orthogonalLineEquiv e he).symm x).2 = ⟪e, x⟫ := by
  obtain ⟨⟨y, t⟩, rfl⟩ := (orthogonalLineEquiv e he).surjective x
  have hy : ⟪e, (y : E)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
  rw [ContinuousLinearEquiv.symm_apply_apply, orthogonalLineEquiv_apply]
  simp [inner_add_right, inner_smul_right, hy, inner_self_eq_norm_sq_to_K, he]
@[simp]
theorem orthogonalLineEquiv_symm_fst (e : E) (he : ‖e‖ = 1) (x : E) :
    (((orthogonalLineEquiv e he).symm x).1 : E) = x - ⟪e, x⟫ • e := by
  have h := (orthogonalLineEquiv e he).apply_symm_apply x
  rw [← Prod.eta (p := (orthogonalLineEquiv e he).symm x),
    orthogonalLineEquiv_apply, orthogonalLineEquiv_symm_snd] at h
  exact eq_sub_iff_add_eq.mpr h
theorem norm_add_smul_sq (e : E) (he : ‖e‖ = 1) (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    ‖(y : E) + t • e‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 := by
  rw [← orthogonalLineIsometry_apply e he y t,
    (orthogonalLineIsometry e he).norm_map, WithLp.prod_norm_sq_eq_of_L2]
  simp
theorem inner_add_smul (e : E) (he : ‖e‖ = 1) (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    ⟪e, (y : E) + t • e⟫ = t := by
  rw [← orthogonalLineEquiv_apply e he, ← orthogonalLineEquiv_symm_snd e he,
    ContinuousLinearEquiv.symm_apply_apply]
end TauCeti
open scoped InnerProductSpace in
theorem ContDiff.linearIsometryEquiv_symm_apply {𝕜 F G : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {m : WithTop ℕ∞} {R : G → F ≃ₗᵢ[𝕜] F}
    (hR : ContDiff ℝ m fun p : G × F => R p.1 p.2) :
    ContDiff ℝ m fun p : G × F => (R p.1).symm p.2 := by
  let b := stdOrthonormalBasis 𝕜 F
  have hexp : (fun p : G × F => (R p.1).symm p.2) =
      fun p => ∑ i, ⟪R p.1 (b i), p.2⟫_𝕜 • b i := by
    funext p
    conv_lhs => rw [← b.sum_repr' ((R p.1).symm p.2)]
    simp only [LinearIsometryEquiv.inner_map_eq_flip]
  rw [hexp]
  exact ContDiff.sum fun i _ =>
    ((hR.comp (contDiff_fst.prodMk contDiff_const)).inner 𝕜 contDiff_snd).smul contDiff_const
end

-- TauCeti.Analysis.Normed.Module.Ball.Radial.Extension
noncomputable section
open Metric Set Filter Topology
namespace Homeomorph
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
private def polarCongr (h : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) :
    ({0}ᶜ : Set E) ≃ₜ ({0}ᶜ : Set F) :=
  (homeomorphUnitSphereProd E).trans
    ((h.prodCongr (Homeomorph.refl _)).trans (homeomorphUnitSphereProd F).symm)
private theorem polarCongr_symm_apply (h : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1)
    (q : sphere (0 : E) 1 × Ioi (0 : ℝ)) :
    polarCongr h ((homeomorphUnitSphereProd E).symm q) =
      (homeomorphUnitSphereProd F).symm (h q.1, q.2) := by
  simp only [polarCongr, trans_apply, apply_symm_apply]
  rfl
private theorem polarCongr_symm_apply_polarCongr (h : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1)
    (x : ({0}ᶜ : Set E)) : polarCongr h.symm (polarCongr h x) = x := by
  obtain ⟨q, rfl⟩ := (homeomorphUnitSphereProd E).symm.surjective x
  simp [polarCongr_symm_apply]
open scoped Classical in
private def radialExtensionFun (h : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) (x : E) : F :=
  if hx : x = 0 then 0 else polarCongr h ⟨x, hx⟩
private theorem radialExtensionFun_of_ne_zero (h : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1)
    (x : ({0}ᶜ : Set E)) : radialExtensionFun h x = polarCongr h x := by
  unfold radialExtensionFun
  split_ifs with hx
  · exact absurd hx x.2
  · rfl
private theorem radialExtensionFun_zero (h : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) :
    radialExtensionFun h 0 = 0 := by
  simp [radialExtensionFun]
private theorem norm_radialExtensionFun (h : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) (x : E) :
    ‖radialExtensionFun h x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx, radialExtensionFun_zero]
  · rw [radialExtensionFun_of_ne_zero h ⟨x, hx⟩]
    simp [polarCongr, norm_smul, norm_eq_of_mem_sphere]
private theorem radialExtensionFun_symm_apply (h : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1)
    (x : E) : radialExtensionFun h.symm (radialExtensionFun h x) = x := by
  by_cases hx : x = 0
  · simp [hx, radialExtensionFun_zero]
  · rw [radialExtensionFun_of_ne_zero h ⟨x, hx⟩,
      radialExtensionFun_of_ne_zero h.symm (polarCongr h ⟨x, hx⟩),
      polarCongr_symm_apply_polarCongr]
private theorem continuous_radialExtensionFun (h : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) :
    Continuous (radialExtensionFun h) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : x = 0
  · 
    subst hx
    rw [ContinuousAt, radialExtensionFun_zero, tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_radialExtensionFun] using (continuous_norm (E := E)).tendsto 0
  · 
    have hon : ContinuousOn (radialExtensionFun h) ({0}ᶜ : Set E) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hres : ({0}ᶜ : Set E).domRestrict (radialExtensionFun h) =
          Subtype.val ∘ polarCongr h := funext (radialExtensionFun_of_ne_zero h)
      rw [hres]
      exact continuous_subtype_val.comp (polarCongr h).continuous
    exact hon.continuousAt (isOpen_compl_singleton.mem_nhds hx)
def radialExtension (h : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) : E ≃ₜ F where
  toFun := radialExtensionFun h
  invFun := radialExtensionFun h.symm
  left_inv := radialExtensionFun_symm_apply h
  right_inv x := by simpa using radialExtensionFun_symm_apply h.symm x
  continuous_toFun := continuous_radialExtensionFun h
  continuous_invFun := continuous_radialExtensionFun h.symm
variable (h : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1)
private theorem coe_radialExtension : ⇑(radialExtension h) = radialExtensionFun h :=
  (rfl)
@[simp]
theorem norm_radialExtension (x : E) : ‖radialExtension h x‖ = ‖x‖ :=
  norm_radialExtensionFun h x
@[simp]
theorem radialExtension_symm : (radialExtension h).symm = radialExtension h.symm :=
  (rfl)
@[simp]
theorem radialExtension_zero : radialExtension h 0 = 0 :=
  radialExtensionFun_zero h
theorem radialExtension_smul (u : sphere (0 : E) 1) {t : ℝ} (ht : 0 ≤ t) :
    radialExtension h (t • (u : E)) = t • (h u : F) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hpolar : (⟨t • (u : E), smul_ne_zero ht.ne' (ne_zero_of_mem_unit_sphere u)⟩ :
      ({0}ᶜ : Set E)) = (homeomorphUnitSphereProd E).symm (u, ⟨t, ht⟩) :=
    Subtype.ext (homeomorphUnitSphereProd_symm_apply_coe E (u, ⟨t, ht⟩)).symm
  rw [coe_radialExtension, radialExtensionFun_of_ne_zero h
      ⟨_, smul_ne_zero ht.ne' (ne_zero_of_mem_unit_sphere u)⟩, hpolar, polarCongr_symm_apply,
    homeomorphUnitSphereProd_symm_apply_coe]
@[simp]
theorem radialExtension_coe_sphere (u : sphere (0 : E) 1) :
    radialExtension h (u : E) = h u := by
  simpa using radialExtension_smul h u zero_le_one
theorem exists_norm_eq_of_closedBall_glue {X W : Type*} [TopologicalSpace X] {A B : Set X}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (eA : A ≃ₜ closedBall (0 : W) 1)
    (eB : B ≃ₜ closedBall (0 : W) 1)
    (hAe : ∀ x : A, (x : X) ∈ B ↔ ‖(eA x : W)‖ = 1)
    (hBe : ∀ x : B, (x : X) ∈ A ↔ ‖(eB x : W)‖ = 1) :
    ∃ H : W ≃ₜ W, (∀ v, ‖H v‖ = ‖v‖) ∧
      ∀ (x : X) (hxA : x ∈ A) (hxB : x ∈ B), H (eB ⟨x, hxB⟩) = eA ⟨x, hxA⟩ := by
  have memA (u : sphere (0 : W) 1) :
      ((eB.symm ⟨u, sphere_subset_closedBall u.2⟩ : B) : X) ∈ A :=
    (hBe _).2 (by simp [norm_eq_of_mem_sphere u])
  have memB (v : sphere (0 : W) 1) :
      ((eA.symm ⟨v, sphere_subset_closedBall v.2⟩ : A) : X) ∈ B :=
    (hAe _).2 (by simp [norm_eq_of_mem_sphere v])
  let t : sphere (0 : W) 1 ≃ₜ sphere (0 : W) 1 :=
    { toFun u := ⟨eA ⟨_, memA u⟩, mem_sphere_zero_iff_norm.2 ((hAe _).1 (eB.symm _).2)⟩
      invFun v := ⟨eB ⟨_, memB v⟩, mem_sphere_zero_iff_norm.2 ((hBe _).1 (eA.symm _).2)⟩
      left_inv u := by ext; simp
      right_inv v := by ext; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨radialExtension t, norm_radialExtension t, fun x hxA hxB ↦ ?_⟩
  have hn : (eB ⟨x, hxB⟩ : W) ∈ sphere (0 : W) 1 := mem_sphere_zero_iff_norm.2 ((hBe _).1 hxA)
  refine (radialExtension_coe_sphere t ⟨_, hn⟩).trans ?_
  simp [t]
end Homeomorph
end

-- TauCeti.Data.Set.InjOnUnion
noncomputable section
namespace TauCeti
open Set
variable {X Y : Type*} {A B : Set X}
theorem injective_of_injOn_of_union_eq_univ {g : X → Y} {P : Y → Prop}
    (hAB : A ∪ B = univ) (hP : ∀ x, P (g x) ↔ x ∈ A) (hA : InjOn g A) (hB : InjOn g B) :
    Function.Injective g := by
  intro x y hxy
  have hxy' : x ∈ A ↔ y ∈ A := by rw [← hP, ← hP, hxy]
  by_cases hx : x ∈ A
  · exact hA hx (hxy'.1 hx) hxy
  · exact hB (compl_subset_iff_union.mpr hAB hx) (compl_subset_iff_union.mpr hAB (hxy'.not.1 hx))
      hxy
end TauCeti
end

-- TauCeti.Order.Interval.Set.ProjIcc
noncomputable section
namespace Set
variable {α : Type*} [LinearOrder α] {a b s t : α} {h : a ≤ b}
theorem eq_of_coe_projIcc_eq (hst : (projIcc a b h t : α) = s) (hs : s ∈ Ioo a b) : t = s := by
  have ht : t ∈ Icc a b := by
    refine ⟨not_lt.1 fun ht ↦ hs.1.ne ?_, not_lt.1 fun ht ↦ hs.2.ne' ?_⟩
    · rwa [projIcc_of_le_left _ ht.le] at hst
    · rwa [projIcc_of_right_le _ ht.le] at hst
  rwa [projIcc_of_mem _ ht] at hst
end Set
end

-- TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings
noncomputable section

end

-- TauCeti.Analysis.InnerProductSpace.Hemisphere
noncomputable section
open Metric Set
open scoped RealInnerProductSpace
namespace TauCeti
variable {E : Type*}
section Hemisphere
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : sphere (0 : E) 1)
private lemma sub_inner_smul_mem_closedBall (x : sphere (0 : E) 1) :
    (x : E) - ⟪(x : E), (p : E)⟫ • (p : E) ∈ (ℝ ∙ (p : E))ᗮ ∧
      ‖(x : E) - ⟪(x : E), (p : E)⟫ • (p : E)‖ ^ 2 = 1 - ⟪(x : E), (p : E)⟫ ^ 2 := by
  refine ⟨Submodule.mem_orthogonal_singleton_iff_inner_left.2 ?_, ?_⟩
  · simp [inner_sub_left, real_inner_smul_left]
  · simp [norm_sub_sq_real, real_inner_smul_right, norm_smul]
    ring
private lemma norm_add_smul_eq_one {y : E} (hy : y ∈ (ℝ ∙ (p : E))ᗮ) {t : ℝ}
    (h : ‖y‖ ^ 2 + t ^ 2 = 1) : ‖y + t • (p : E)‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  exact (norm_add_smul_sq (p : E) (norm_eq_of_mem_sphere p) ⟨y, hy⟩ t).trans h
private lemma add_sqrt_smul_mem_sphere (y : closedBall (0 : (ℝ ∙ (p : E))ᗮ) 1) :
    ‖((y : (ℝ ∙ (p : E))ᗮ) : E) + √(1 - ‖(y : (ℝ ∙ (p : E))ᗮ)‖ ^ 2) • (p : E)‖ = 1 ∧
      ⟪((y : (ℝ ∙ (p : E))ᗮ) : E) + √(1 - ‖(y : (ℝ ∙ (p : E))ᗮ)‖ ^ 2) • (p : E), (p : E)⟫ =
        √(1 - ‖(y : (ℝ ∙ (p : E))ᗮ)‖ ^ 2) := by
  have hyp : ⟪((y : (ℝ ∙ (p : E))ᗮ) : E), (p : E)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.1 (y : (ℝ ∙ (p : E))ᗮ).2
  have hy : ‖(y : (ℝ ∙ (p : E))ᗮ)‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 y.2)
  refine ⟨norm_add_smul_eq_one p (y : (ℝ ∙ (p : E))ᗮ).2 ?_,
    by simp [inner_add_left, real_inner_smul_left, hyp]⟩
  rw [Submodule.norm_coe, Real.sq_sqrt (by linarith)]
  ring
def hemisphereHomeomorph :
    {x : sphere (0 : E) 1 // 0 ≤ ⟪(x : E), (p : E)⟫} ≃ₜ closedBall (0 : (ℝ ∙ (p : E))ᗮ) 1 where
  toFun x := ⟨⟨_, (sub_inner_smul_mem_closedBall p x).1⟩, mem_closedBall_zero_iff.2 <|
    (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 <| by
      simp only [← Submodule.norm_coe, (sub_inner_smul_mem_closedBall p x).2]
      linarith [sq_nonneg ⟪((x : sphere (0 : E) 1) : E), (p : E)⟫]⟩
  invFun y := ⟨⟨_, mem_sphere_zero_iff_norm.2 (add_sqrt_smul_mem_sphere p y).1⟩,
    (add_sqrt_smul_mem_sphere p y).2.symm ▸ Real.sqrt_nonneg _⟩
  left_inv x := by
    obtain ⟨⟨x, hx⟩, hxp⟩ := x
    refine Subtype.ext (Subtype.ext ?_)
    have h := (sub_inner_smul_mem_closedBall p ⟨x, hx⟩).2
    simp only [← Submodule.norm_coe, h, sub_sub_cancel, Real.sqrt_sq hxp, sub_add_cancel]
  right_inv y := by
    refine Subtype.ext (Subtype.ext ?_)
    simp only [(add_sqrt_smul_mem_sphere p y).2, add_sub_cancel_right]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
@[simp]
theorem coe_hemisphereHomeomorph_apply (x : {x : sphere (0 : E) 1 // 0 ≤ ⟪(x : E), (p : E)⟫}) :
    ((hemisphereHomeomorph p x : (ℝ ∙ (p : E))ᗮ) : E) =
      ((x : sphere (0 : E) 1) : E) - ⟪((x : sphere (0 : E) 1) : E), (p : E)⟫ • (p : E) :=
  (rfl)
@[simp]
theorem coe_hemisphereHomeomorph_symm_apply (y : closedBall (0 : (ℝ ∙ (p : E))ᗮ) 1) :
    (((hemisphereHomeomorph p).symm y : sphere (0 : E) 1) : E) =
      ((y : (ℝ ∙ (p : E))ᗮ) : E) + √(1 - ‖(y : (ℝ ∙ (p : E))ᗮ)‖ ^ 2) • (p : E) :=
  (rfl)
theorem norm_hemisphereHomeomorph_apply_eq_one_iff
    (x : {x : sphere (0 : E) 1 // 0 ≤ ⟪(x : E), (p : E)⟫}) :
    ‖(hemisphereHomeomorph p x : (ℝ ∙ (p : E))ᗮ)‖ = 1 ↔
      ⟪((x : sphere (0 : E) 1) : E), (p : E)⟫ = 0 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← Submodule.norm_coe,
    coe_hemisphereHomeomorph_apply, (sub_inner_smul_mem_closedBall p x).2, sub_eq_self,
    pow_eq_zero_iff two_ne_zero]
end Hemisphere
section Equator
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : E) {r : ℝ}
def equatorInclusion : sphere (0 : (ℝ ∙ p)ᗮ) r → sphere (0 : E) r :=
  fun y ↦ ⟨((y : (ℝ ∙ p)ᗮ) : E), mem_sphere_zero_iff_norm.2
    ((Submodule.norm_coe _).trans (norm_eq_of_mem_sphere y))⟩
@[simp]
theorem coe_equatorInclusion_apply (y : sphere (0 : (ℝ ∙ p)ᗮ) r) :
    (equatorInclusion p y : E) = ((y : (ℝ ∙ p)ᗮ) : E) :=
  (rfl)
theorem isometry_equatorInclusion : Isometry (equatorInclusion (r := r) p) :=
  Isometry.of_dist_eq fun x y ↦ by simp [Subtype.dist_eq]

theorem continuous_equatorInclusion : Continuous (equatorInclusion (r := r) p) :=
  (isometry_equatorInclusion p).continuous
theorem range_equatorInclusion :
    range (equatorInclusion p) = {x : sphere (0 : E) r | 0 ≤ ⟪(x : E), p⟫} ∩
      {x : sphere (0 : E) r | 0 ≤ ⟪(x : E), -p⟫} := by
  refine Set.ext fun x ↦ ?_
  simp only [mem_inter_iff, mem_ofPred_eq, inner_neg_right, neg_nonneg,
    ← le_antisymm_iff, eq_comm (a := (0 : ℝ))]
  constructor
  · rintro ⟨y, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (y : (ℝ ∙ p)ᗮ).2
  · intro hx
    exact ⟨⟨⟨x, Submodule.mem_orthogonal_singleton_iff_inner_left.2 hx⟩,
      mem_sphere_zero_iff_norm.2 (norm_eq_of_mem_sphere x)⟩, rfl⟩
end Equator
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : sphere (0 : E) 1)
section Latitude
def latitude (u : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) (t : ℝ) : sphere (0 : E) 1 :=
  ⟨√(1 - (projIcc (-1 : ℝ) 1 (by norm_num) t : ℝ) ^ 2) • ((u : (ℝ ∙ (p : E))ᗮ) : E) +
      (projIcc (-1 : ℝ) 1 (by norm_num) t : ℝ) • (p : E), by
    set s : ℝ := (projIcc (-1 : ℝ) 1 (by norm_num) t : ℝ)
    have hs : s ∈ Icc (-1 : ℝ) 1 := (projIcc (-1 : ℝ) 1 (by norm_num) t).2
    refine mem_sphere_zero_iff_norm.2 (norm_add_smul_eq_one p
      (Submodule.smul_mem _ _ (u : (ℝ ∙ (p : E))ᗮ).2) ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Submodule.norm_coe,
      norm_eq_of_mem_sphere u, mul_one, Real.sq_sqrt (by nlinarith [hs.1, hs.2])]
    ring⟩
theorem continuous_latitude {X : Type*} [TopologicalSpace X]
    {u : X → sphere (0 : (ℝ ∙ (p : E))ᗮ) 1} {t : X → ℝ} (hu : Continuous u) (ht : Continuous t) :
    Continuous fun x ↦ latitude p (u x) (t x) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop
theorem coe_latitude_of_mem (u : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    (latitude p u t : E) = √(1 - t ^ 2) • ((u : (ℝ ∙ (p : E))ᗮ) : E) + t • (p : E) := by
  simp [latitude, projIcc_of_mem _ ht]
theorem latitude_of_one_le (u : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) {t : ℝ} (ht : 1 ≤ t) :
    latitude p u t = p := by
  ext1
  simp [latitude, projIcc_of_right_le _ ht]
theorem latitude_of_le_neg_one (u : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) {t : ℝ}
    (ht : t ≤ -1) : latitude p u t = -p := by
  ext1
  simp [latitude, projIcc_of_le_left _ ht]
@[simp]
theorem inner_latitude (u : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) (t : ℝ) :
    ⟪(latitude p u t : E), (p : E)⟫ = projIcc (-1 : ℝ) 1 (by norm_num) t := by
  have hu : ⟪((u : (ℝ ∙ (p : E))ᗮ) : E), (p : E)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.1 (u : (ℝ ∙ (p : E))ᗮ).2
  simp [latitude, inner_add_left, inner_smul_left, hu]
theorem inner_latitude_eq_zero_iff (u : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) (t : ℝ) :
    ⟪(latitude p u t : E), (p : E)⟫ = 0 ↔ t = 0 := by
  rw [inner_latitude]
  refine ⟨fun h ↦ eq_of_coe_projIcc_eq h ⟨by norm_num, by norm_num⟩, ?_⟩
  rintro rfl
  rw [projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]
theorem latitude_mem_pair_iff (u : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) (t : ℝ) :
    latitude p u t ∈ ({p, -p} : Set (sphere (0 : E) 1)) ↔ t ∉ Ioo (-1 : ℝ) 1 := by
  refine ⟨fun h ht ↦ ?_, fun ht ↦ ?_⟩
  · 
    have hinner := inner_latitude p u t
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)] at hinner
    rcases h with h | (h : _ = -p) <;> simp [h] at hinner <;> linarith [ht.1, ht.2]
  · rcases le_or_gt t (-1) with h | h
    · exact Or.inr (latitude_of_le_neg_one p u h)
    · exact Or.inl (latitude_of_one_le p u (not_lt.1 fun h' ↦ ht ⟨h, h'⟩))
theorem eq_and_eq_of_latitude_eq {u u' : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1} {t t' : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) (h : latitude p u t = latitude p u' t') : u = u' ∧ t = t' := by
  have htt : t = t' := by
    have h₁ := inner_latitude p u t
    rw [h, inner_latitude, projIcc_of_mem _ (Ioo_subset_Icc_self ht)] at h₁
    exact (eq_of_coe_projIcc_eq h₁ ht).symm
  subst htt
  refine ⟨?_, rfl⟩
  have hpos : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 (by nlinarith [ht.1, ht.2])
  have h₂ := congrArg Subtype.val h
  rw [coe_latitude_of_mem p u (Ioo_subset_Icc_self ht),
    coe_latitude_of_mem p u' (Ioo_subset_Icc_self ht), add_left_inj] at h₂
  exact Subtype.ext (Subtype.ext (smul_right_injective E hpos.ne' h₂))
theorem exists_latitude_eq (u₀ : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) (z : sphere (0 : E) 1) :
    ∃ u t, t ∈ Icc (-1 : ℝ) 1 ∧ latitude p u t = z := by
  classical
  set s := ⟪(z : E), (p : E)⟫
  have hs : s ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by simpa using abs_real_inner_le_norm (z : E) (p : E))
  obtain ⟨hw, hwn⟩ := sub_inner_smul_mem_closedBall p z
  set w : (ℝ ∙ (p : E))ᗮ := ⟨(z : E) - s • (p : E), hw⟩
  have hwn' : ‖w‖ = √(1 - s ^ 2) := by
    rw [← Submodule.norm_coe, ← hwn, Real.sqrt_sq (norm_nonneg _)]
  let u : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 :=
    if hw0 : w = 0 then u₀ else ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hw0)⟩
  have hu : ‖w‖ • (u : (ℝ ∙ (p : E))ᗮ) = w := by
    by_cases hw0 : w = 0
    · simp [hw0]
    · simp [u, hw0]
  refine ⟨u, s, hs, Subtype.ext ?_⟩
  rw [coe_latitude_of_mem p u hs, ← hwn', ← Submodule.coe_smul, hu, Submodule.coe_mk,
    sub_add_cancel]
theorem frontier_setOf_inner_nonneg :
    frontier {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), (p : E)⟫} =
      range (equatorInclusion (p : E)) := by
  refine Subset.antisymm (fun x hx ↦ ?_) ?_
  · rw [range_equatorInclusion, mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq, inner_neg_right,
      neg_nonneg]
    have hx := frontier_le_subset_eq continuous_const (by fun_prop) hx
    exact ⟨hx.le, hx.ge⟩
  · rintro _ ⟨u, rfl⟩
    have h₀ : latitude p u 0 = equatorInclusion (p : E) u := by
      ext1
      simp [coe_latitude_of_mem p u (t := 0) ⟨by norm_num, by norm_num⟩]
    rw [frontier_eq_closure_inter_closure, ← h₀]
    refine ⟨subset_closure (by simp [coe_projIcc]), map_mem_closure (s := Iio 0)
      (continuous_latitude p continuous_const continuous_id) (by simp) fun t (ht : t < 0) ↦ ?_⟩
    simp [coe_projIcc, ht]
end Latitude
end TauCeti
end

-- TauCeti.Analysis.Normed.Module.Ball.Radial.OrderIso
noncomputable section
open Set Metric Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace OrderIso
variable (φ : ℝ ≃o ℝ)
private noncomputable def radialFun (x : E) : E := (φ ‖x‖ / ‖x‖) • x
private theorem norm_radialFun (hφ : φ 0 = 0) (x : E) : ‖radialFun φ x‖ = φ ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radialFun, hφ]
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hφx : 0 ≤ φ ‖x‖ := hφ ▸ φ.monotone hx'.le
  rw [radialFun, norm_smul, Real.norm_of_nonneg (div_nonneg hφx hx'.le), div_mul_cancel₀ _ hx'.ne']
private theorem radialFun_symm_radialFun (hφ : φ 0 = 0) (x : E) :
    radialFun φ.symm (radialFun φ x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radialFun]
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hφx : 0 < φ ‖x‖ := hφ ▸ φ.strictMono hx'
  rw [radialFun, norm_radialFun φ hφ, symm_apply_apply, radialFun, smul_smul]
  convert one_smul ℝ x
  field_simp
private theorem continuous_radialFun (hφ : φ 0 = 0) : Continuous (radialFun φ : E → E) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · 
    have h0 : radialFun φ (0 : E) = 0 := by simp [radialFun]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_radialFun φ hφ]
    simpa [hφ, Function.comp_def] using (φ.continuous.comp continuous_norm).tendsto (0 : E)
  · exact (((φ.continuous.comp continuous_norm).continuousAt.div continuous_norm.continuousAt
      (norm_ne_zero_iff.2 hx)).smul continuousAt_id)
noncomputable def radialHomeomorph (hφ : φ 0 = 0) : E ≃ₜ E where
  toFun := radialFun φ
  invFun := radialFun φ.symm
  left_inv := radialFun_symm_radialFun φ hφ
  right_inv x := by
    simpa using radialFun_symm_radialFun φ.symm (by rw [symm_apply_eq, hφ]) x
  continuous_toFun := continuous_radialFun φ hφ
  continuous_invFun := continuous_radialFun φ.symm (by rw [symm_apply_eq, hφ])
theorem radialHomeomorph_apply (hφ : φ 0 = 0) (x : E) :
    radialHomeomorph (E := E) φ hφ x = (φ ‖x‖ / ‖x‖) • x :=
  (rfl)
@[simp]
theorem norm_radialHomeomorph (hφ : φ 0 = 0) (x : E) :
    ‖radialHomeomorph (E := E) φ hφ x‖ = φ ‖x‖ :=
  norm_radialFun φ hφ x
@[simp]
theorem radialHomeomorph_symm (hφ : φ 0 = 0) :
    (radialHomeomorph (E := E) φ hφ).symm =
      radialHomeomorph φ.symm (by rw [symm_apply_eq, hφ]) :=
  (rfl)
theorem radialHomeomorph_eq_self (hφ : φ 0 = 0) {x : E} (hx : φ ‖x‖ = ‖x‖) :
    radialHomeomorph φ hφ x = x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [radialHomeomorph_apply]
  rw [radialHomeomorph_apply, hx, div_self (norm_ne_zero_iff.2 hx0), one_smul]
end OrderIso
namespace TauCeti
theorem exists_homeomorph_mapsTo_closedBall {r δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : E ≃ₜ E, (∀ x, 2 * r ≤ ‖x‖ → ρ x = x) ∧
      MapsTo ρ (closedBall 0 r) (closedBall 0 δ) := by
  rcases le_or_gt r δ with hrδ | hδr
  · exact ⟨Homeomorph.refl E, fun _ _ ↦ rfl, fun x hx ↦ closedBall_subset_closedBall hrδ hx⟩
  have hr : 0 < r := hδ.trans hδr
  set φ : ℝ → ℝ := fun t ↦ min t (max (δ / r * t) (2 * t - 2 * r))
  have hk : 0 < δ / r := div_pos hδ hr
  have hk1 : δ / r ≤ 1 := (div_le_one hr).2 hδr.le
  have hmono : StrictMono φ := fun s t hst ↦
    min_lt_min hst (max_lt_max (mul_lt_mul_of_pos_left hst hk) (by linarith))
  have hcont : Continuous φ := by fun_prop
  have hφ_neg {t : ℝ} (ht : t ≤ 0) : φ t = t :=
    min_eq_left (le_max_of_le_left (by nlinarith))
  have hφ_big {t : ℝ} (ht : 2 * r ≤ t) : φ t = t :=
    min_eq_left (le_max_of_le_right (by linarith))
  have hsurj : Function.Surjective φ := by
    refine hcont.surjective ?_ ?_
    · exact tendsto_id.congr' (eventually_ge_atTop (2 * r) |>.mono fun t ht ↦ (hφ_big ht).symm)
    · exact tendsto_id.congr' (eventually_le_atBot 0 |>.mono fun t ht ↦ (hφ_neg ht).symm)
  set e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective φ hsurj
  have he (t : ℝ) : e t = φ t := rfl
  have he0 : e 0 = 0 := by rw [he, hφ_neg le_rfl]
  refine ⟨e.radialHomeomorph he0, fun x hx ↦ e.radialHomeomorph_eq_self he0 (hφ_big hx),
    fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff, e.norm_radialHomeomorph, he]
  calc φ ‖x‖ ≤ φ r := hmono.monotone (mem_closedBall_zero_iff.1 hx)
    _ ≤ max (δ / r * r) (2 * r - 2 * r) := min_le_right _ _
    _ = δ := by rw [div_mul_cancel₀ _ hr.ne', sub_self, max_eq_left hδ.le]
theorem exists_homeomorph_eqOn_closedBall_mapsTo_closedBall {t r δ : ℝ} (ht : 0 ≤ t)
    (htδ : t < δ) :
    ∃ ρ : E ≃ₜ E, EqOn ρ id (closedBall 0 t) ∧ MapsTo ρ (closedBall 0 r) (closedBall 0 δ) := by
  rcases le_or_gt r δ with hrδ | hδr
  · exact ⟨Homeomorph.refl E, fun _ _ ↦ rfl, fun x hx ↦ closedBall_subset_closedBall hrδ hx⟩
  have hr : 0 < r := by linarith
  set k := (δ - t) / r
  have hk : 0 < k := div_pos (by linarith) hr
  have hk1 : k ≤ 1 := (div_le_one hr).2 (by linarith)
  have hkr : k * r = δ - t := div_mul_cancel₀ _ hr.ne'
  set φ : ℝ → ℝ := fun s ↦ min s (t + k * (s - t))
  have hmono : StrictMono φ := fun s s' hss' ↦
    min_lt_min hss' (by nlinarith)
  have hcont : Continuous φ := by fun_prop
  have hφ_le {s : ℝ} (hs : s ≤ t) : φ s = s := min_eq_left (by nlinarith)
  have hsurj : Function.Surjective φ := by
    refine hcont.surjective ?_ ?_
    · have : Tendsto (fun s ↦ t + k * (s - t)) atTop atTop :=
        tendsto_atTop_add_const_left _ _
          ((tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop hk)
      exact this.congr' (eventually_ge_atTop t |>.mono fun s hs ↦
        (min_eq_right (by nlinarith)).symm)
    · exact tendsto_id.congr' (eventually_le_atBot t |>.mono fun s hs ↦ (hφ_le hs).symm)
  set e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective φ hsurj
  have he (s : ℝ) : e s = φ s := rfl
  have he0 : e 0 = 0 := by rw [he, hφ_le ht]
  refine ⟨e.radialHomeomorph he0, fun x hx ↦ e.radialHomeomorph_eq_self he0 ?_, fun x hx ↦ ?_⟩
  · rw [he, hφ_le (mem_closedBall_zero_iff.1 hx)]
  · rw [mem_closedBall_zero_iff, e.norm_radialHomeomorph, he]
    calc φ ‖x‖ ≤ φ r := hmono.monotone (mem_closedBall_zero_iff.1 hx)
      _ ≤ t + k * (r - t) := min_le_right _ _
      _ ≤ δ := by nlinarith
end TauCeti
end

-- TauCeti.Topology.Homeomorph.Shrink
noncomputable section
open Set Metric
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace M]
namespace Topology.IsOpenEmbedding
theorem exists_homeomorph_diam_image_lt {θ : E → M} (hθ : IsOpenEmbedding θ) {C : Set M}
    (hC : IsCompact C) (hCθ : C ⊆ range θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : M ≃ₜ M, (∀ y ∉ range θ, ψ y = y) ∧ diam (ψ '' C) < ε := by
  obtain ⟨r, hr⟩ := ((hθ.isInducing.isCompact_preimage_iff hCθ).2 hC).isBounded.subset_closedBall 0
  obtain ⟨δ, hδ, hδθ⟩ := Metric.continuousAt_iff.1 hθ.continuous.continuousAt (ε / 4)
    (by positivity)
  obtain ⟨ρ, hρfix, hρmaps⟩ := TauCeti.exists_homeomorph_mapsTo_closedBall (E := E) (r := r)
    (half_pos hδ)
  have hB : IsClosed (θ '' closedBall 0 (2 * r)) :=
    ((isCompact_closedBall _ _).image hθ.continuous).isClosed
  obtain ⟨ψ, hψθ, hψ⟩ := hθ.exists_homeomorph_extend ρ hB (image_subset_range _ _)
    fun z hz ↦ hρfix z (not_le.1 fun h ↦ hz (mem_image_of_mem θ (mem_closedBall_zero_iff.2 h))).le
  refine ⟨ψ, fun y hy ↦ hψ y fun h ↦ hy (image_subset_range _ _ h), ?_⟩
  have hsub : ψ '' C ⊆ closedBall (θ 0) (ε / 4) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := hCθ hy
    rw [hψθ, mem_closedBall]
    refine (hδθ ?_).le
    rw [dist_zero_right]
    exact (mem_closedBall_zero_iff.1 (hρmaps (hr hy))).trans_lt (half_lt_self hδ)
  calc diam (ψ '' C) ≤ diam (closedBall (θ 0) (ε / 4)) := diam_mono hsub isBounded_closedBall
    _ ≤ 2 * (ε / 4) := diam_closedBall (by positivity)
    _ < ε := by linarith
end Topology.IsOpenEmbedding
end

-- TauCeti.Data.Set.Lattice
noncomputable section
open Function Set
@[simp]
theorem Set.iUnion_vecCons_pair {X : Type*} (U V : Set X) : ⋃ i, ![U, V] i = U ∪ V := by
  simp only [Matrix.vecCons, Set.iUnion_cons, Set.iUnion_of_empty, Set.union_empty]
namespace TauCeti
theorem setOf_apply_eq_biUnion_iInter {α β ι : Type*} (g : ι → α → β) (Φ : (ι → β) → Prop) :
    {x | Φ fun i => g i x} = ⋃ ε ∈ {ε | Φ ε}, ⋂ i, {x | g i x = ε i} := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop]
  exact ⟨fun h => ⟨_, h, fun _ => rfl⟩, fun ⟨ε, hε, h⟩ => (funext h).symm ▸ hε⟩
theorem exists_notMem_succ_of_notMem_iInter {α : Type*} {K : ℕ → Set α}
    (hKsucc : ∀ i, K (i + 1) ⊆ K i) {x : α} (hx : x ∉ ⋂ i, K i) : ∃ k, x ∉ K (k + 1) := by
  obtain ⟨i, hi⟩ : ∃ i, x ∉ K i := by simpa using hx
  exact ⟨i, fun h ↦ hi (hKsucc i h)⟩
theorem exists_map_eq_of_notMem {α β : Type*} {K : ℕ → Set α} (hKsucc : ∀ i, K (i + 1) ⊆ K i)
    {G : ℕ → α → β} (hGstab : ∀ k m, k ≤ m → ∀ x ∉ K (k + 1), G m x = G k x) (q : β) :
    ∃ g : α → β, (∀ x ∈ ⋂ i, K i, g x = q) ∧ ∀ k x, x ∉ K (k + 1) → g x = G k x := by
  classical
  have hex (x : α) (hx : x ∉ ⋂ i, K i) := exists_notMem_succ_of_notMem_iInter hKsucc hx
  refine ⟨fun x ↦ if hx : x ∈ ⋂ i, K i then q else G (hex x hx).choose x,
    fun x hx ↦ dif_pos hx, fun k x hx ↦ ?_⟩
  have hxX : x ∉ ⋂ i, K i := fun h ↦ hx (mem_iInter.1 h _)
  have hj := (hex x hxX).choose_spec
  dsimp only
  rw [dif_neg hxX]
  rcases le_total (hex x hxX).choose k with hjk | hkj
  · exact (hGstab _ k hjk x hj).symm
  · exact hGstab k _ hkj x hx
end TauCeti
end

-- TauCeti.Topology.MetricSpace.NestedCollapse
noncomputable section
open Set Metric Filter Topology
variable {α β : Type*} [TopologicalSpace α] [PseudoMetricSpace β]
namespace TauCeti
variable [T2Space β] in
theorem exists_mem_image_and_dist_lt {K : ℕ → Set α} (hK : ∀ i, IsCompact (K i))
    (hKsucc : ∀ i, K (i + 1) ⊆ K i) (hKne : ∀ i, (K i).Nonempty) {G : ℕ → α → β}
    (hG : ∀ k, Continuous (G k))
    (hGimg : ∀ k m, k ≤ m → G m '' K (k + 1) = G k '' K (k + 1))
    (hGdiam : ∀ k, diam (G k '' K (k + 1)) < 1 / ((k : ℝ) + 1)) :
    ∃ q : β, (∀ k, q ∈ G k '' K (k + 1)) ∧
      ∀ k m, k ≤ m → ∀ x ∈ K (k + 1), dist (G m x) q < 1 / ((k : ℝ) + 1) := by
  have hScpt (k : ℕ) : IsCompact (G k '' K (k + 1)) := (hK _).image (hG k)
  have hSanti (k : ℕ) : G (k + 1) '' K (k + 1 + 1) ⊆ G k '' K (k + 1) := by
    rw [← hGimg k (k + 1) (by omega)]
    exact image_mono (hKsucc _)
  obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k ↦ G k '' K (k + 1)) hSanti (fun k ↦ (hKne _).image _) (hScpt 0)
    fun k ↦ (hScpt k).isClosed
  refine ⟨q, fun k ↦ mem_iInter.1 hq k, fun k m hkm x hx ↦ ?_⟩
  have hmem : G m x ∈ G k '' K (k + 1) := hGimg k m hkm ▸ mem_image_of_mem _ hx
  exact (dist_le_diam_of_mem (hScpt k).isBounded hmem (mem_iInter.1 hq k)).trans_lt (hGdiam k)
theorem continuous_of_eq_of_notMem {U K : ℕ → Set α} (hU : ∀ i, IsOpen (U i))
    (hK : ∀ i, IsClosed (K i)) (hKU : ∀ i, K (i + 1) ⊆ U i) (hUK : ∀ i, U i ⊆ K i)
    {G : ℕ → α → β} (hG : ∀ k, Continuous (G k)) {q : β} {g : α → β}
    (hdist : ∀ k m, k ≤ m → ∀ x ∈ K (k + 1), dist (G m x) q < 1 / ((k : ℝ) + 1))
    (hgX : ∀ x ∈ ⋂ i, K i, g x = q) (hgG : ∀ k x, x ∉ K (k + 1) → g x = G k x) :
    Continuous g := by
  have hKsucc (i : ℕ) : K (i + 1) ⊆ K i := (hKU i).trans (hUK i)
  have hKanti : Antitone K := antitone_nat_of_succ_le hKsucc
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : x ∈ ⋂ i, K i
  · rw [ContinuousAt, hgX x hx, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have hxU : x ∈ U (k + 1) := hKU (k + 1) (mem_iInter.1 hx (k + 2))
    filter_upwards [(hU (k + 1)).mem_nhds hxU] with y hy
    by_cases hyX : y ∈ ⋂ i, K i
    · rwa [hgX y hyX, dist_self]
    obtain ⟨j, hj⟩ := exists_notMem_succ_of_notMem_iInter hKsucc hyX
    rw [hgG (max j k) y fun h ↦ hj (hKanti (by omega) h)]
    exact (hdist k (max j k) (le_max_right j k) y (hUK (k + 1) hy)).trans hk
  · obtain ⟨k, hk⟩ := exists_notMem_succ_of_notMem_iInter hKsucc hx
    exact (hG k).continuousAt.congr (eventually_of_mem
      ((hK (k + 1)).isOpen_compl.mem_nhds hk) fun y hy ↦ (hgG k y hy).symm)
end TauCeti
end

-- TauCeti.Topology.Homeomorph.CompactQuotient
noncomputable section
open Set Function
namespace TauCeti
theorem exists_homeomorph_image_of_forall_eq_iff {X Y T : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace T] [T2Space Y] [T2Space T] {π : X → Y} {S : Set X}
    (hπ : ContinuousOn π S) (hS : IsCompact S) (f : S → T) (hf : Continuous f)
    (hsurj : Surjective f) (hfib : ∀ x y : S, f x = f y ↔ π x = π y) :
    ∃ h : π '' S ≃ₜ T, ∀ x : S, h ⟨π x, mem_image_of_mem π x.2⟩ = f x := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let q : C(S, π '' S) :=
    ⟨fun x ↦ ⟨π x, x, x.2, rfl⟩, hπ.domRestrict.subtype_mk _⟩
  have hqs : Surjective q := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hq : Topology.IsQuotientMap q :=
    .of_surjective_continuous hqs q.continuous
  have : CompactSpace (π '' S) := isCompact_iff_compactSpace.mp (hS.image_of_continuousOn hπ)
  have hfq : FactorsThrough f q := fun x y h ↦ (hfib x y).2 (congrArg Subtype.val h)
  let g := hq.lift ⟨f, hf⟩ hfq
  have hgq (x : S) : g (q x) = f x := DFunLike.congr_fun (hq.lift_comp ⟨f, hf⟩ hfq) x
  have hginj : Injective g := by
    intro y y' h
    obtain ⟨x, rfl⟩ := hqs y
    obtain ⟨x', rfl⟩ := hqs y'
    rw [hgq, hgq] at h
    exact Subtype.ext ((hfib x x').1 h)
  have hgs : Surjective g := fun t ↦
    let ⟨x, hx⟩ := hsurj t
    ⟨q x, (hgq x).trans hx⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hginj, hgs⟩) g.continuous,
    hgq⟩
end TauCeti
namespace IsCompact
noncomputable def imageHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {C : Set X} (hC : IsCompact C) {g : X → Y} (hg : ContinuousOn g C)
    (hgi : InjOn g C) [T2Space (g '' C)] : C ≃ₜ g '' C :=
  haveI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  Continuous.homeoOfEquivCompactToT2 (f := hgi.bijOn_image.equiv g)
    (hg.mapsToRestrict hgi.bijOn_image.mapsTo)
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {C : Set X} (hC : IsCompact C)
  {g : X → Y} (hg : ContinuousOn g C) (hgi : InjOn g C) [T2Space (g '' C)]
@[simp]
theorem imageHomeomorph_apply (x : C) :
    hC.imageHomeomorph hg hgi x = ⟨g x, mem_image_of_mem g x.2⟩ := by
  unfold imageHomeomorph
  rfl
theorem apply_imageHomeomorph_symm (y : g '' C) :
    g ((hC.imageHomeomorph hg hgi).symm y) = y := by
  have h := hC.imageHomeomorph_apply hg hgi ((hC.imageHomeomorph hg hgi).symm y)
  rw [Homeomorph.apply_symm_apply] at h
  exact (congrArg Subtype.val h).symm
end IsCompact
end

-- TauCeti.Topology.Sphere.Shrink
noncomputable section
open Function Metric Module Set Filter Topology
namespace TauCeti
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
theorem exists_continuousOn_injOn_mapsTo_sphere [FiniteDimensional ℝ F] {p y : sphere (0 : F) 1}
    (hyp : y ≠ p) {K N : Set (sphere (0 : F) 1)} (hK : IsCompact K) (hpK : p ∉ K) (hN : N ∈ 𝓝 y) :
    ∃ k : sphere (0 : F) 1 → sphere (0 : F) 1, ContinuousOn k {p}ᶜ ∧ InjOn k {p}ᶜ ∧
      k =ᶠ[𝓝 y] id ∧ MapsTo k K N ∧ ∀ z ∈ K, ∀ V ∈ 𝓝 z, k '' V ∈ 𝓝 (k z) := by
  have : Nontrivial F := ⟨⟨y, 0, ne_zero_of_mem_unit_sphere y⟩⟩
  have : Fact (finrank ℝ F = finrank ℝ F - 1 + 1) :=
    ⟨by have := finrank_pos (R := ℝ) (M := F); omega⟩
  set φ := stereographic' (finrank ℝ F - 1) p
  have hsrc : φ.source = {p}ᶜ := stereographic'_source p
  have htgt : φ.target = univ := stereographic'_target p
  have hyφ : y ∈ φ.source := by rw [hsrc]; exact hyp
  have hsymm : Continuous φ.symm := continuousOn_univ.1 (htgt ▸ φ.continuousOn_symm)
  set c := φ y
  have hKφ : K ⊆ φ.source := fun z hz ↦ by rw [hsrc]; exact fun h ↦ hpK (h ▸ hz)
  obtain ⟨R, hR⟩ :=
    (hK.image_of_continuousOn (φ.continuousOn.mono hKφ)).isBounded.subset_closedBall c
  have hNc : φ.symm ⁻¹' N ∈ 𝓝 c :=
    hsymm.continuousAt.preimage_mem_nhds (by rwa [φ.left_inv hyφ])
  obtain ⟨δ, hδ, hδN⟩ := nhds_basis_closedBall.mem_iff.1 hNc
  obtain ⟨ρ, hρfix, hρmaps⟩ := exists_homeomorph_eqOn_closedBall_mapsTo_closedBall
    (E := EuclideanSpace ℝ (Fin (finrank ℝ F - 1))) (r := R) (half_pos hδ).le (half_lt_self hδ)
  refine ⟨fun z ↦ φ.symm (ρ (φ z - c) + c), ?_, fun z hz z' hz' h ↦ ?_, ?_, fun z hz ↦ ?_, ?_⟩
  · exact hsymm.comp_continuousOn (((ρ.continuous.comp_continuousOn
      (φ.continuousOn.sub continuousOn_const)).add continuousOn_const).mono hsrc.symm.subset)
  · have h' := φ.symm.injOn (by rw [φ.symm_source, htgt]; trivial)
      (by rw [φ.symm_source, htgt]; trivial) h
    exact φ.injOn (hsrc ▸ hz) (hsrc ▸ hz')
      (sub_left_injective (ρ.injective (add_left_injective c h')))
  · filter_upwards [φ.open_source.mem_nhds hyφ,
      φ.continuousAt hyφ |>.preimage_mem_nhds (ball_mem_nhds c (half_pos hδ))] with z hz hzc
    have hzc' : φ z - c ∈ closedBall 0 (δ / 2) := by
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]
      exact (mem_ball.1 hzc).le
    rw [hρfix hzc', id, sub_add_cancel, φ.left_inv hz, id]
  · refine hδN (mem_closedBall_iff_norm.2 ?_)
    rw [add_sub_cancel_right, ← mem_closedBall_zero_iff]
    exact hρmaps <|
      mem_closedBall_zero_iff.2 (mem_closedBall_iff_norm.1 (hR (mem_image_of_mem φ hz)))
  · intro z hz V hV
    let e := (Homeomorph.subRight c).trans (ρ.trans (Homeomorph.addRight c))
    have hh := φ.symm.image_mem_nhds (x := e (φ z)) (by rw [φ.symm_source, htgt]; trivial)
      (e.isOpenMap.image_mem_nhds (φ.image_mem_nhds (hKφ hz) hV))
    rw [image_image, image_image] at hh
    exact hh
end TauCeti
end

-- TauCeti.Analysis.Normed.Module.Ball.Homeomorph
noncomputable section
open Metric Set Topology
variable {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
theorem Homeomorph.unitBall_symm_apply_coe (y : ball (0 : W) 1) :
    (Homeomorph.unitBall.symm y : W) = (Real.sqrt (1 - ‖y.1‖ ^ 2))⁻¹ • y.1 :=
  (Homeomorph.unitBall_symm_apply y).trans
    ((OpenPartialHomeomorph.toHomeomorphSourceTarget_symm_apply_coe
      (OpenPartialHomeomorph.univUnitBall (E := W)) y).trans
      (OpenPartialHomeomorph.univUnitBall_symm_apply y.1))
variable {P : Type*} [PseudoMetricSpace P] [NormedAddTorsor W P]
theorem OpenPartialHomeomorph.univBall_apply {r : ℝ} (hr : 0 < r) (c : P) (x : W) :
    univBall c r x = (r / √(1 + ‖x‖ ^ 2)) • x +ᵥ c := by
  rw [univBall, dif_pos hr]
  change unitBallBall c r hr (univUnitBall x) = _
  rw [unitBallBall_apply, univUnitBall_apply, smul_smul, div_eq_mul_inv]
theorem OpenPartialHomeomorph.univBall_symm_apply {r : ℝ} (hr : 0 < r) (c y : P) :
    (univBall c r).symm y = (√(r ^ 2 - dist y c ^ 2))⁻¹ • (y -ᵥ c) := by
  rw [univBall, dif_pos hr]
  change univUnitBall.symm ((unitBallBall c r hr).symm y) = _
  have hsq : √(r ^ 2 - dist y c ^ 2) = r * √(1 - ‖r⁻¹ • (y -ᵥ c)‖ ^ 2) := by
    have h : r ^ 2 - dist y c ^ 2 = r ^ 2 * (1 - ‖r⁻¹ • (y -ᵥ c)‖ ^ 2) := by
      simp [norm_smul, abs_of_pos hr, dist_eq_norm_vsub W]
      field_simp
    rw [h, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  simp [unitBallBall_symm_apply, univUnitBall_symm_apply, smul_smul, hsq, mul_comm]
namespace ContinuousLinearEquiv
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (L : E ≃L[ℝ] F)
def unitBallHomeomorph : E ≃ₜ F :=
  L.toHomeomorph.trans <| gaugeRescaleHomeomorph (L '' closedBall 0 1) (closedBall 0 1)
    ((convex_closedBall 0 1).linear_image L.toLinearMap)
    (by simpa using
      L.toHomeomorph.isOpenMap.image_mem_nhds (closedBall_mem_nhds (0 : E) one_pos))
    ((NormedSpace.isVonNBounded_closedBall ℝ E 1).image L.toContinuousLinearMap)
    (convex_closedBall 0 1) (closedBall_mem_nhds 0 one_pos)
    (NormedSpace.isVonNBounded_closedBall ℝ F 1)
lemma unitBallHomeomorph_apply (x : E) :
    L.unitBallHomeomorph x = gaugeRescale (L '' closedBall 0 1) (closedBall 0 1) (L x) :=
  (rfl)
@[simp]
theorem image_unitBallHomeomorph_closedBall :
    L.unitBallHomeomorph '' closedBall 0 1 = closedBall 0 1 := by
  have h := image_gaugeRescaleHomeomorph_closure
    (s := L '' closedBall 0 1) (t := closedBall (0 : F) 1)
    ((convex_closedBall 0 1).linear_image L.toLinearMap)
    (by simpa using
      L.toHomeomorph.isOpenMap.image_mem_nhds (closedBall_mem_nhds (0 : E) one_pos))
    ((NormedSpace.isVonNBounded_closedBall ℝ E 1).image L.toContinuousLinearMap)
    (convex_closedBall 0 1)
    (closedBall_mem_nhds (0 : F) one_pos) (NormedSpace.isVonNBounded_closedBall ℝ F 1)
  have hcl : IsClosed (L '' closedBall (0 : E) 1) :=
    L.toHomeomorph.isClosedMap _ isClosed_closedBall
  rw [hcl.closure_eq, closure_closedBall] at h
  rw [← h, image_image]
  rfl
@[simp]
theorem image_unitBallHomeomorph_ball :
    L.unitBallHomeomorph '' ball 0 1 = ball 0 1 := by
  simpa only [interior_closedBall _ one_ne_zero, image_unitBallHomeomorph_closedBall] using
    L.unitBallHomeomorph.image_interior (closedBall 0 1)
@[simp]
theorem image_unitBallHomeomorph_sphere :
    L.unitBallHomeomorph '' sphere 0 1 = sphere 0 1 := by
  simpa only [frontier_closedBall _ one_ne_zero, image_unitBallHomeomorph_closedBall] using
    L.unitBallHomeomorph.image_frontier (closedBall 0 1)
@[simp]
theorem norm_unitBallHomeomorph_le_one_iff {x : E} :
    ‖L.unitBallHomeomorph x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  simpa using (L.unitBallHomeomorph.injective.mem_set_image.symm.trans
    (Set.ext_iff.1 L.image_unitBallHomeomorph_closedBall (L.unitBallHomeomorph x))).symm
@[simp]
theorem norm_unitBallHomeomorph_lt_one_iff {x : E} :
    ‖L.unitBallHomeomorph x‖ < 1 ↔ ‖x‖ < 1 := by
  simpa using (L.unitBallHomeomorph.injective.mem_set_image.symm.trans
    (Set.ext_iff.1 L.image_unitBallHomeomorph_ball (L.unitBallHomeomorph x))).symm
@[simp]
theorem norm_unitBallHomeomorph_eq_one_iff {x : E} :
    ‖L.unitBallHomeomorph x‖ = 1 ↔ ‖x‖ = 1 := by
  simpa using (L.unitBallHomeomorph.injective.mem_set_image.symm.trans
    (Set.ext_iff.1 L.image_unitBallHomeomorph_sphere (L.unitBallHomeomorph x))).symm
@[simp]
theorem norm_unitBallHomeomorph_symm_le_one_iff {y : F} :
    ‖L.unitBallHomeomorph.symm y‖ ≤ 1 ↔ ‖y‖ ≤ 1 := by
  simpa using (L.norm_unitBallHomeomorph_le_one_iff (x := L.unitBallHomeomorph.symm y)).symm
@[simp]
theorem norm_unitBallHomeomorph_symm_lt_one_iff {y : F} :
    ‖L.unitBallHomeomorph.symm y‖ < 1 ↔ ‖y‖ < 1 := by
  simpa using (L.norm_unitBallHomeomorph_lt_one_iff (x := L.unitBallHomeomorph.symm y)).symm
@[simp]
theorem norm_unitBallHomeomorph_symm_eq_one_iff {y : F} :
    ‖L.unitBallHomeomorph.symm y‖ = 1 ↔ ‖y‖ = 1 := by
  simpa using (L.norm_unitBallHomeomorph_eq_one_iff (x := L.unitBallHomeomorph.symm y)).symm
end ContinuousLinearEquiv
namespace TauCeti
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
theorem isOpenEmbedding_inclusion_comp_unitBall :
    IsOpenEmbedding (inclusion (ball_subset_closedBall (x := (0 : E)) (ε := 1)) ∘
      Homeomorph.unitBall) :=
  (IsOpenEmbedding.inclusion _ (isOpen_ball.preimage continuous_subtype_val)).comp
    Homeomorph.unitBall.isOpenEmbedding
section Cube
open unitInterval
variable (N : Type*) [Fintype N]
def cubeHomeomorphClosedBall : (N → I) ≃ₜ closedBall (0 : N → ℝ) 1 :=
  let a : (N → I) ≃ₜ (N → Icc (-1 : ℝ) 1) :=
    Homeomorph.piCongrRight fun _ ↦ (iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm
  let b : (N → Icc (-1 : ℝ) 1) ≃ₜ univ.pi (fun _ : N ↦ Icc (-1 : ℝ) 1) :=
    { toEquiv := (Equiv.Set.univPi _).symm
      continuous_toFun := (continuous_pi fun i ↦
        continuous_subtype_val.comp (continuous_apply i)).subtype_mk _
      continuous_invFun := continuous_pi fun i ↦
        ((continuous_apply i).comp continuous_subtype_val).subtype_mk _ }
  have h : univ.pi (fun _ : N ↦ Icc (-1 : ℝ) 1) = closedBall (0 : N → ℝ) 1 := by
    simp [closedBall_pi _ zero_le_one, Real.closedBall_eq_Icc]
  a.trans <| b.trans <| Homeomorph.setCongr h
variable {N}
@[simp]
theorem coe_cubeHomeomorphClosedBall_apply (y : N → I) (i : N) :
    (cubeHomeomorphClosedBall N y : N → ℝ) i = 2 * (y i : ℝ) - 1 := by
  have h : (cubeHomeomorphClosedBall N y : N → ℝ) i =
      ((iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm (y i) : ℝ) :=
    rfl
  rw [h, iccHomeoI_symm_apply_coe]
  ring
@[simp]
theorem coe_cubeHomeomorphClosedBall_symm_apply (z : closedBall (0 : N → ℝ) 1) (i : N) :
    (((cubeHomeomorphClosedBall N).symm z i : I) : ℝ) = ((z : N → ℝ) i + 1) / 2 := by
  have h := coe_cubeHomeomorphClosedBall_apply ((cubeHomeomorphClosedBall N).symm z) i
  rw [Homeomorph.apply_symm_apply] at h
  linarith
theorem nonempty_homeomorph_cube_closedBall (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    Nonempty ((Fin (Module.finrank ℝ F) → I) ≃ₜ closedBall (0 : F) 1) := by
  set k := Module.finrank ℝ F
  let L : (Fin k → ℝ) ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by simp [k])
  exact ⟨(cubeHomeomorphClosedBall (Fin k)).trans <| (L.unitBallHomeomorph.image _).trans
    (Homeomorph.setCongr L.image_unitBallHomeomorph_closedBall)⟩
end Cube
section FinrankEq
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
def sphereHomeomorphOfFinrankEq (hEF : Module.finrank ℝ E = Module.finrank ℝ F) :
    sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 :=
  let L : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq hEF
  (L.unitBallHomeomorph.image _).trans (Homeomorph.setCongr L.image_unitBallHomeomorph_sphere)
@[simp]
theorem coe_sphereHomeomorphOfFinrankEq_apply (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    (x : sphere (0 : E) 1) :
    (sphereHomeomorphOfFinrankEq hEF x : F) =
      (ContinuousLinearEquiv.ofFinrankEq hEF).unitBallHomeomorph x :=
  (rfl)
def closedBallHomeomorphOfFinrankEq (hEF : Module.finrank ℝ E = Module.finrank ℝ F) :
    closedBall (0 : E) 1 ≃ₜ closedBall (0 : F) 1 :=
  let L : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq hEF
  (L.unitBallHomeomorph.image _).trans (Homeomorph.setCongr L.image_unitBallHomeomorph_closedBall)
@[simp]
theorem coe_closedBallHomeomorphOfFinrankEq_apply
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F) (x : closedBall (0 : E) 1) :
    (closedBallHomeomorphOfFinrankEq hEF x : F) =
      (ContinuousLinearEquiv.ofFinrankEq hEF).unitBallHomeomorph x :=
  (rfl)
omit [FiniteDimensional ℝ E] in
theorem nonempty_homeomorph_closedBall_of_convex {s : Set E} (hc : Convex ℝ s)
    (hs : IsCompact s) (hn : (interior s).Nonempty)
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F) :
    Nonempty (s ≃ₜ closedBall (0 : F) 1) := by
  obtain ⟨x, hx⟩ := hn
  have : FiniteDimensional ℝ E :=
    .of_totallyBounded_nhds ℝ (mem_interior_iff_mem_nhds.mp hx) hs.totallyBounded
  obtain ⟨h, -, hcl, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc ⟨x, hx⟩ hs.isBounded
  rw [hs.isClosed.closure_eq] at hcl
  exact ⟨((h.image s).trans (Homeomorph.setCongr hcl)).trans
    (closedBallHomeomorphOfFinrankEq hEF)⟩
end FinrankEq
theorem nonempty_homeomorph_Icc_prod_closedBall {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hF : Module.finrank ℝ F = 2) :
    Nonempty ((Icc a b ×ˢ Icc c d) ≃ₜ closedBall (0 : F) 1) :=
  haveI : FiniteDimensional ℝ F := .of_finrank_pos (by omega)
  nonempty_homeomorph_closedBall_of_convex ((convex_Icc _ _).prod (convex_Icc _ _))
    (isCompact_Icc.prod isCompact_Icc)
    (by rw [interior_prod_eq, interior_Icc, interior_Icc]
        exact (nonempty_Ioo.mpr hab).prod (nonempty_Ioo.mpr hcd))
    (by simp [hF])
end TauCeti
end

-- TauCeti.Topology.CellularSet.Basic
noncomputable section
open Set Metric Filter Topology Function Pointwise
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace M]
namespace TauCeti
private theorem exists_homeomorph_seq {θ : ℕ → E → M} (hθ : ∀ i, IsOpenEmbedding (θ i))
    {K : ℕ → Set M} (hK : ∀ i, IsCompact (K i)) (hKθ : ∀ i, K (i + 1) ⊆ range (θ i))
    (hθK : ∀ i, range (θ i) ⊆ K i) :
    ∃ G : ℕ → M ≃ₜ M, (∀ x ∉ range (θ 0), G 0 x = x) ∧
      (∀ k m, k ≤ m → ∀ x ∉ K (k + 1), G m x = G k x) ∧
      (∀ k m, k ≤ m → G m '' K (k + 1) = G k '' K (k + 1)) ∧
      ∀ k, diam (G k '' K (k + 1)) < 1 / ((k : ℝ) + 1) := by
  have hKanti : Antitone K := antitone_nat_of_succ_le fun i ↦ (hKθ i).trans (hθK i)
  have hstep (G : M ≃ₜ M) (k : ℕ) : ∃ ψ : M ≃ₜ M, (∀ y ∉ range (G ∘ θ k), ψ y = y) ∧
      diam (ψ '' (G '' K (k + 1))) < 1 / ((k : ℝ) + 1) :=
    (G.isOpenEmbedding.comp (hθ k)).exists_homeomorph_diam_image_lt
      ((hK (k + 1)).image G.continuous) (by rw [range_comp]; exact image_mono (hKθ k))
      Nat.one_div_pos_of_nat
  choose ψ hψfix hψdiam using hstep
  obtain ⟨G, hG0, hGsucc⟩ : ∃ G : ℕ → M ≃ₜ M, G 0 = ψ (Homeomorph.refl M) 0 ∧
      ∀ k, G (k + 1) = (G k).trans (ψ (G k) (k + 1)) :=
    ⟨fun n ↦ Nat.rec (motive := fun _ ↦ M ≃ₜ M) (ψ (Homeomorph.refl M) 0)
      (fun k Gk ↦ Gk.trans (ψ Gk (k + 1))) n, rfl, fun _ ↦ rfl⟩
  have hGstep (k : ℕ) (x : M) (hx : x ∉ range (θ (k + 1))) : G (k + 1) x = G k x := by
    rw [hGsucc, Homeomorph.trans_apply]
    refine hψfix _ _ _ ?_
    rintro ⟨y, hxy⟩
    exact hx ⟨y, (G k).injective hxy⟩
  have hGstab (k m : ℕ) (hkm : k ≤ m) (x : M) (hx : x ∉ K (k + 1)) : G m x = G k x := by
    induction m, hkm using Nat.le_induction with
    | base => rfl
    | succ m hkm ih =>
      rw [hGstep m x fun h ↦ hx (hKanti (by omega) (hθK (m + 1) h)), ih]
  refine ⟨G, fun x hx ↦ ?_, hGstab, fun k m hkm ↦ ?_, fun k ↦ ?_⟩
  · rw [hG0]
    exact hψfix _ _ x (by simpa using hx)
  · 
    refine compl_injective ?_
    rw [← (G m).image_compl, ← (G k).image_compl]
    exact image_congr fun x hx ↦ hGstab k m hkm x hx
  · cases k with
    | zero => simpa [hG0] using hψdiam (Homeomorph.refl M) 0
    | succ k =>
      have himg : G (k + 1) '' K (k + 1 + 1) = ψ (G k) (k + 1) '' (G k '' K (k + 1 + 1)) := by
        rw [hGsucc, image_image]
        exact image_congr fun x _ ↦ Homeomorph.trans_apply _ _ x
      rw [himg]
      exact hψdiam (G k) (k + 1)
theorem exists_collapse_iInter {θ : ℕ → E → M} (hθ : ∀ i, IsOpenEmbedding (θ i))
    {K : ℕ → Set M} (hK : ∀ i, IsCompact (K i)) (hKθ : ∀ i, K (i + 1) ⊆ range (θ i))
    (hθK : ∀ i, range (θ i) ⊆ K i) :
    ∃ g : M → M, Continuous g ∧ Surjective g ∧
      (∀ x y, g x = g y ↔ x = y ∨ x ∈ ⋂ i, K i ∧ y ∈ ⋂ i, K i) ∧ ∀ x ∉ range (θ 0), g x = x := by
  classical
  have hKsucc (i : ℕ) : K (i + 1) ⊆ K i := (hKθ i).trans (hθK i)
  have hKanti : Antitone K := antitone_nat_of_succ_le hKsucc
  have hKne (i : ℕ) : (K i).Nonempty := (range_nonempty (θ i)).mono (hθK i)
  obtain ⟨G, hG0, hGstab, hGimg, hGdiam⟩ := exists_homeomorph_seq hθ hK hKθ hθK
  obtain ⟨q, hqS, hdist⟩ := exists_mem_image_and_dist_lt hK hKsucc hKne
    (fun k ↦ (G k).continuous) hGimg hGdiam
  obtain ⟨g, hgX, hgG⟩ := exists_map_eq_of_notMem (G := fun k ↦ ⇑(G k)) hKsucc hGstab q
  have hgq (x : M) (hx : x ∉ ⋂ i, K i) : g x ≠ q := by
    obtain ⟨k, hk⟩ := exists_notMem_succ_of_notMem_iInter hKsucc hx
    obtain ⟨y, hy, hyq⟩ := hqS k
    rw [hgG k x hk]
    intro h
    exact hk ((G k).injective (hyq.trans h.symm) ▸ hy)
  refine ⟨g, continuous_of_eq_of_notMem (fun i ↦ (hθ i).isOpen_range) (fun i ↦ (hK i).isClosed)
    hKθ hθK (fun k ↦ (G k).continuous) hdist hgX hgG, fun z ↦ ?_, fun x y ↦ ?_,
    fun x hx ↦ ?_⟩
  · rcases eq_or_ne z q with rfl | hzq
    · obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
        hKsucc hKne (hK 0) fun i ↦ (hK i).isClosed
      exact ⟨x, hgX x hx⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.2 hzq)
    have hzK : (G k).symm z ∉ K (k + 1) := fun h ↦ by
      have := hdist k k le_rfl _ h
      rw [Homeomorph.apply_symm_apply] at this
      linarith
    exact ⟨(G k).symm z, by rw [hgG k _ hzK, Homeomorph.apply_symm_apply]⟩
  · refine ⟨fun h ↦ ?_, ?_⟩
    · by_cases hx : x ∈ ⋂ i, K i <;> by_cases hy : y ∈ ⋂ i, K i
      · exact .inr ⟨hx, hy⟩
      · exact (hgq y hy (h.symm.trans (hgX x hx))).elim
      · exact (hgq x hx (h.trans (hgX y hy))).elim
      · obtain ⟨j, hj⟩ := exists_notMem_succ_of_notMem_iInter hKsucc hx
        obtain ⟨k, hk⟩ := exists_notMem_succ_of_notMem_iInter hKsucc hy
        have hxm : x ∉ K (max j k + 1) := fun h ↦ hj (hKanti (by omega) h)
        have hym : y ∉ K (max j k + 1) := fun h ↦ hk (hKanti (by omega) h)
        exact .inl ((G _).injective (by rwa [← hgG _ x hxm, ← hgG _ y hym]))
    · rintro (rfl | ⟨hx, hy⟩)
      · rfl
      · rw [hgX x hx, hgX y hy]
  · rw [hgG 0 x fun h ↦ hx (hKθ 0 h), hG0 x hx]
end TauCeti
end

-- TauCeti.Topology.Schoenflies.Collapse
noncomputable section
namespace TauCeti
open Function Metric Module Set Topology
open scoped RealInnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (p : sphere (0 : F) 1)
variable {E : Type*} [NormedAddCommGroup E] [Nonempty (sphere (0 : E) 1)]
  {σ : sphere (0 : E) 1 → sphere (0 : F) 1} {b : sphere (0 : E) 1 × ℝ → sphere (0 : F) 1}
  (hb : IsBicollar σ b) (e : sphere (0 : E) 1 ≃ₜ sphere (0 : (ℝ ∙ (p : F))ᗮ) 1)
  (A : Set (sphere (0 : F) 1))
private noncomputable def collapse (y : sphere (0 : F) 1) : sphere (0 : F) 1 := by
  classical
  exact if y ∈ range b then
    latitude p (e ((hb.isOpenEmbedding.toOpenPartialHomeomorph b).symm y).1)
      ((hb.isOpenEmbedding.toOpenPartialHomeomorph b).symm y).2
  else if y ∈ A then p else -p
private theorem collapse_apply (q : sphere (0 : E) 1 × ℝ) :
    collapse p hb e A (b q) = latitude p (e q.1) q.2 := by
  simp only [collapse, mem_range_self, ite_true]
  rw [hb.isOpenEmbedding.toOpenPartialHomeomorph_left_inv]
private theorem collapse_mem_pair {y : sphere (0 : F) 1} (hy : y ∉ range b) :
    collapse p hb e A y ∈ ({p, -p} : Set (sphere (0 : F) 1)) := by
  simp only [collapse, hy, ↓reduceIte]
  split_ifs <;> simp
variable {p hb e A} {B : Set (sphere (0 : F) 1)} (hAB : Disjoint A B)
  (hpos : MapsTo b (univ ×ˢ Ioi 0) A) (hneg : MapsTo b (univ ×ˢ Iio 0) B)
include hAB hneg in
private theorem collapse_of_mem_left {y : sphere (0 : F) 1} (hyA : y ∈ A)
    (hyC : y ∉ b '' (univ ×ˢ Icc (-1) 1)) : collapse p hb e A y = p := by
  by_cases hy : y ∈ range b
  · obtain ⟨⟨x, t⟩, rfl⟩ := hy
    have ht : 1 ≤ t := by
      by_contra! ht
      rcases le_or_gt (-1) t with ht' | ht'
      · exact hyC ⟨(x, t), ⟨mem_univ x, ht', ht.le⟩, rfl⟩
      · exact disjoint_left.1 hAB hyA (hneg (x := (x, t)) ⟨mem_univ x, mem_Iio.2 (by linarith)⟩)
    rw [collapse_apply]
    exact latitude_of_one_le p _ ht
  · simp only [collapse, hy, hyA, ↓reduceIte]
include hAB hpos in
private theorem collapse_of_mem_right {y : sphere (0 : F) 1} (hyB : y ∈ B)
    (hyC : y ∉ b '' (univ ×ˢ Icc (-1) 1)) : collapse p hb e A y = -p := by
  have hyA : y ∉ A := disjoint_right.1 hAB hyB
  by_cases hy : y ∈ range b
  · obtain ⟨⟨x, t⟩, rfl⟩ := hy
    have ht : t ≤ -1 := by
      by_contra! ht
      rcases le_or_gt t 1 with ht' | ht'
      · exact hyC ⟨(x, t), ⟨mem_univ x, ht.le, ht'⟩, rfl⟩
      · exact hyA (hpos (x := (x, t)) ⟨mem_univ x, mem_Ioi.2 (by linarith)⟩)
    rw [collapse_apply]
    exact latitude_of_le_neg_one p _ ht
  · simp only [collapse, hy, hyA, ↓reduceIte]
include hAB hpos hneg in
private theorem continuous_collapse [CompactSpace (sphere (0 : E) 1)] (hA : IsOpen A)
    (hB : IsOpen B) (hcompl : (range σ)ᶜ = A ∪ B) : Continuous (collapse p hb e A) := by
  have hC : IsClosed (b '' (univ ×ˢ Icc (-1) 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image hb.isOpenEmbedding.continuous).isClosed
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  by_cases hy : y ∈ range b
  · 
    refine ((continuous_latitude p (u := fun q : sphere (0 : E) 1 × ℝ ↦ e q.1)
      (e.continuous.comp continuous_fst) continuous_snd).continuousAt.comp
      ((hb.isOpenEmbedding.toOpenPartialHomeomorph b).continuousAt_symm
        (by simpa using hy))).congr ?_
    filter_upwards [hb.isOpenEmbedding.isOpen_range.mem_nhds hy] with z ⟨q, hq⟩
    subst hq
    rw [collapse_apply, comp_apply, hb.isOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  · 
    have hyC : y ∉ b '' (univ ×ˢ Icc (-1) 1) := fun h ↦ hy (image_subset_range _ _ h)
    rcases (hcompl ▸ fun h ↦ hy (hb.range_subset_range h) : y ∈ A ∪ B) with hyA | hyB
    · refine (continuousAt_const (y := p)).congr ?_
      filter_upwards [hA.mem_nhds hyA, hC.isOpen_compl.mem_nhds hyC] with z hzA hzC
      exact (collapse_of_mem_left hAB hneg hzA hzC).symm
    · refine (continuousAt_const (y := -p)).congr ?_
      filter_upwards [hB.mem_nhds hyB, hC.isOpen_compl.mem_nhds hyC] with z hzB hzC
      exact (collapse_of_mem_right hAB hpos hzB hzC).symm
variable (p hb e A)
private theorem preimage_collapse_pair :
    collapse p hb e A ⁻¹' {p, -p} = (b '' (univ ×ˢ Ioo (-1) 1))ᶜ := by
  ext y
  by_cases hy : y ∈ range b
  · obtain ⟨⟨x, t⟩, rfl⟩ := hy
    rw [mem_preimage, collapse_apply, mem_compl_iff, hb.isOpenEmbedding.injective.mem_set_image]
    simpa using latitude_mem_pair_iff p (e x) t
  · simp only [mem_preimage, collapse_mem_pair p hb e A hy, mem_compl_iff, true_iff]
    exact fun h ↦ hy (image_subset_range _ _ h)
private theorem inner_collapse_eq_zero_iff (y : sphere (0 : F) 1) :
    ⟪(collapse p hb e A y : F), (p : F)⟫ = 0 ↔ y ∈ range σ := by
  by_cases hy : y ∈ range b
  · obtain ⟨⟨x, t⟩, rfl⟩ := hy
    rw [collapse_apply, inner_latitude_eq_zero_iff, ← mem_preimage (f := b), hb.preimage_range]
    simp
  · have hσ : y ∉ range σ := fun h ↦ hy (hb.range_subset_range h)
    have hp : ⟪(p : F), (p : F)⟫ = 1 := by simp
    rcases collapse_mem_pair p hb e A hy with h | h
    · rw [h, hp]
      simp [hσ]
    · rw [mem_singleton_iff.1 h, coe_neg_sphere, inner_neg_left, hp]
      simp [hσ]
private theorem injOn_collapse : InjOn (collapse p hb e A) (collapse p hb e A ⁻¹' {p, -p})ᶜ := by
  intro y hy y' hy' hyy
  simp only [mem_compl_iff, preimage_collapse_pair, not_not] at hy hy'
  obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := hy
  obtain ⟨⟨x', t'⟩, -, rfl⟩ := hy'
  rw [collapse_apply, collapse_apply] at hyy
  obtain ⟨hxx, htt⟩ := eq_and_eq_of_latitude_eq p ht hyy
  dsimp only at hxx htt
  rw [e.injective hxx, htt]
private theorem surjective_collapse : Surjective (collapse p hb e A) := by
  intro z
  obtain ⟨u, t, -, rfl⟩ := exists_latitude_eq p (e (Classical.arbitrary _)) z
  exact ⟨b (e.symm u, t), by rw [collapse_apply, e.apply_symm_apply]⟩
end TauCeti
end

noncomputable section
namespace TauCeti
open Metric Function Set Topology Filter Module
open scoped RealInnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable {g : sphere (0 : F) 1 → sphere (0 : F) 1} {p q : sphere (0 : F) 1}
private theorem exists_continuousOn_injOn_preimage_singleton 
    (hg : Continuous g) (hgs : Surjective g) (hpq : p ≠ q) (hinj : InjOn g (g ⁻¹' {p, q})ᶜ)
    {Q : Set (sphere (0 : F) 1)} (hQ : IsCompact Q) (hBQ : g ⁻¹' {q} ⊆ Q)
    {w : sphere (0 : F) 1} (hw : g w ∉ ({p, q} : Set (sphere (0 : F) 1))) (hwQ : w ∉ Q)
    (hPQ : g ⁻¹' {p, q} ⊆ interior Q) :
    ∃ φ : sphere (0 : F) 1 → sphere (0 : F) 1, ∃ w', ContinuousOn φ Q ∧
      InjOn φ (Q \ g ⁻¹' {q}) ∧ (∀ x ∈ Q, φ x = w' ↔ g x = q) ∧
      (∀ x ∈ interior Q, φ '' Q ∈ 𝓝 (φ x)) ∧ ∃ z, z ∉ φ '' Q := by
  have : Nonempty (sphere (0 : F) 1) := ⟨p⟩
  set P := (g ⁻¹' {p, q})ᶜ
  have hP {x : sphere (0 : F) 1} : x ∈ P ↔ g x ∉ ({p, q} : Set (sphere (0 : F) 1)) := Iff.rfl
  have hps : p ≠ g w := fun h ↦ hw (h ▸ .inl rfl)
  have hqs : q ≠ g w := fun h ↦ hw (h ▸ .inr rfl)
  have hgQ {x : sphere (0 : F) 1} (hx : x ∈ Q) : g x ≠ g w := fun h ↦
    hwQ (hinj (hP.2 (h ▸ hw)) (hP.2 hw) h ▸ hx)
  obtain ⟨k, hkc, hki, hkid, hkN, hko⟩ := exists_continuousOn_injOn_mapsTo_sphere hps
    (hQ.image hg) (fun ⟨x, hx, h⟩ ↦ hgQ hx h) (isOpen_compl_singleton.mem_nhds hpq)
  have hkp : k p = p := hkid.eq_of_nhds
  have hkpq {x : sphere (0 : F) 1} (hx : x ∈ Q) (hxp : g x ≠ p) :
      k (g x) ∉ ({p, q} : Set (sphere (0 : F) 1)) := by
    rintro (h | h)
    · exact hxp (hki (hgQ hx) hps (h.trans hkp.symm))
    · exact hkN (mem_image_of_mem g hx) h
  have hgP : g '' P = ({p, q} : Set (sphere (0 : F) 1))ᶜ := hgs.image_preimage ({p, q}ᶜ)
  have hinv : ContinuousOn (invFunOn g P) (g '' P) :=
    hg.continuousOn.continuousOn_invFunOn_image_of_isCompact isCompact_univ (subset_univ P)
      hinj (by rw [hgP, disjoint_image_left]; exact disjoint_sdiff_left)
  have hgQ' : g '' Q ⊆ {g w}ᶜ := fun _ ⟨x, hx, hxz⟩ ↦ hxz ▸ hgQ hx
  obtain ⟨φ, hφc, hgφ, hfix, hφP, hφi⟩ := hg.continuousOn.exists_continuousOn_injOn_lift hinv
    hinj (fun x _ _ hx ↦ (hgP ▸ hx :)) (hkc.mono hgQ') (hkid.filter_mono nhdsWithin_le_nhds)
    fun x hx hxp ↦ hgP ▸ hkpq hx hxp
  obtain ⟨b, hb⟩ := hgs q
  have hbQ : b ∈ Q := hBQ hb
  have hbp : g b ≠ p := hb ▸ hpq.symm
  refine ⟨φ, φ b, hφc, hφi (Q \ g ⁻¹' {q}) sdiff_subset
    (hki.mono ((image_mono sdiff_subset).trans hgQ')) (hinj.mono fun x ⟨⟨_, hxq⟩, hxp⟩ ↦ by
      simp only [P, mem_compl_iff, mem_preimage, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hxp, hxq⟩),
    fun x hx ↦ ⟨fun h ↦ hki (hgQ hx) hqs (by rw [← hgφ x hx, h, hgφ b hbQ, hb]),
      fun h ↦ hinj (hφP x hx (h ▸ hpq.symm)) (hφP b hbQ hbp)
        (by rw [hgφ x hx, hgφ b hbQ, h, hb])⟩, ?_, ?_⟩
  · intro x hx
    have hxm := interior_subset hx
    have H : g '' Q ∈ 𝓝 (g x) := by
      have hh : g x ∉ g '' (interior Q)ᶜ := by
        rintro ⟨u, hu, he⟩
        by_cases hu' : u ∈ P
        · exact hu ((hinj hu' (show g x ∉ ({p, q} : Set _) by rw [← he]; exact hu') he).symm ▸ hx)
        exact hu (hPQ (not_not.mp hu'))
      filter_upwards [((isOpen_interior (s := Q)).isClosed_compl.isCompact.image hg).isClosed.isOpen_compl.mem_nhds hh] with z hz
      obtain ⟨u, rfl⟩ := hgs z
      exact ⟨u, interior_subset (by by_contra h; exact hz ⟨u, h, rfl⟩), rfl⟩
    have H' := hko _ (mem_image_of_mem g hxm) _ H
    rw [← hgφ _ hxm] at H'
    filter_upwards [hg.continuousAt.preimage_mem_nhds H'] with z hz
    obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := hz
    by_cases hu' : g u = p
    · have hzp : g z = p := he.symm.trans ((congrArg k hu').trans hkp)
      have hzQ := interior_subset (hPQ (show g z ∈ ({p,q} : Set _) from Or.inl hzp))
      exact ⟨z, hzQ, hfix _ hzQ hzp⟩
    · have hzP : z ∈ P := hP.mpr (he ▸ hkpq hu hu')
      exact ⟨u, hu, hinj (hφP _ hu hu') hzP ((hgφ _ hu).trans he)⟩
  · refine ⟨b, ?_⟩
    rintro ⟨x, hx, h⟩
    exact hkN (mem_image_of_mem g hx) (by rw [← hgφ x hx, h, hb]; rfl)

private theorem insertCell (hg : Continuous g) (hgs : Surjective g) (hpq : p ≠ q)
    (hinj : InjOn g (g ⁻¹' {p, q})ᶜ)
    {Q : Set (sphere (0 : F) 1)} (hQ : IsCompact Q)
    {w : sphere (0 : F) 1} (hw : g w ∉ ({p, q} : Set _)) (hwQ : w ∉ Q)
    (hPQ : g ⁻¹' {p, q} ⊆ interior Q)
    {U : Set (sphere (0 : F) 1)} (hU : IsOpen U) (hQU : g ⁻¹' {q} ⊆ U) :
    ∃ f : sphere (0 : F) 1 → sphere (0 : F) 1, ContinuousOn f Q ∧ InjOn f Q ∧
      MapsTo f Q U ∧ EqOn f id (g ⁻¹' {q}) ∧
      ∀ V ⊆ interior Q, IsOpen V → IsOpen (f '' V) := by
  have hB : g ⁻¹' {q} ⊆ interior Q := fun _ hx => hPQ (Or.inr hx)
  obtain ⟨φ, y, hc, hi, hy, ho, z, hz⟩ :=
    exists_continuousOn_injOn_preimage_singleton hg hgs hpq hinj hQ
      (hB.trans interior_subset) hw hwQ hPQ
  have hi' : InjOn φ (Q \ φ ⁻¹' {y}) :=
    by
      apply hi.mono
      intro x hx
      exact ⟨hx.1, fun h => hx.2 ((hy x hx.1).mpr h)⟩
  obtain ⟨b,hb⟩ := hgs q
  have hbQ := hB hb
  have hyb := (hy b (interior_subset hbQ)).mpr hb
  have hyo : φ '' Q ∈ 𝓝 y := hyb ▸ ho b hbQ
  have hF : Q ∩ φ ⁻¹' {y} ⊆ interior Q ∩ U := fun x hx =>
    ⟨hB ((hy x hx.1).mp hx.2), hQU ((hy x hx.1).mp hx.2)⟩
  have hN : φ '' (Q ∩ (interior Q ∩ U)) ∈ 𝓝 y := by
    have hn : y ∉ φ '' (Q \ (interior Q ∩ U)) :=
      fun ⟨x,hx,he⟩ => hx.2 (hF ⟨hx.1,he⟩)
    have hcl := ((hQ.diff ((isOpen_interior (s := Q)).inter hU)).image_of_continuousOn (hc.mono sdiff_subset)).isClosed
    filter_upwards [hyo, hcl.isOpen_compl.mem_nhds hn] with t ht hn'
    obtain ⟨x,hx,rfl⟩ := ht
    exact ⟨x,⟨hx,by by_contra h; exact hn' ⟨x,⟨hx,h⟩,rfl⟩⟩,rfl⟩
  have hyz : y ≠ z := fun h => hz (h ▸ mem_of_mem_nhds hyo)
  obtain ⟨k, hkc, hki, hkid, hkN, hko⟩ :=
    exists_continuousOn_injOn_mapsTo_sphere hyz (hQ.image_of_continuousOn hc) hz hN
  have hz' : φ '' Q ⊆ {z}ᶜ := fun _ ht he => hz (he ▸ ht)
  obtain ⟨f,hfc,hfi,hft,hfe,hfix⟩ := hc.exists_continuousOn_injOn_mapsTo_of_mapsTo_image
    hQ hi' hF (hkc.mono hz') (hki.mono hz') (hkid.filter_mono nhdsWithin_le_nhds) hkN
  refine ⟨f,hfc,hfi,fun x hx => (hft hx).2.2,?_,?_⟩
  · intro x hx
    have hxq := interior_subset (hB hx)
    exact hfix x hxq (by rw [(hy x hxq).mpr hx]; exact hkid.eq_of_nhds)
  · intro V hV hVo
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    have hxq := interior_subset (hV hx)
    have hfx := hft hxq
    have H := hko _ (mem_image_of_mem φ hxq) _ (ho x (hV hx))
    rw [← hfe x hxq] at H
    have hfQ : f '' Q ∈ 𝓝 (f x) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hfx.2.1,
        (hc.continuousAt (mem_interior_iff_mem_nhds.mp hfx.2.1)).preimage_mem_nhds H] with u hu he
      obtain ⟨_, ⟨v,hv,rfl⟩,he⟩ := he
      have he' : φ (f v) = φ u := (hfe v hv).trans he
      by_cases hyu : φ u = y
      · exact ⟨u,hu,hfix _ hu (by rw [hyu]; exact hkid.eq_of_nhds)⟩
      exact ⟨v,hv,hi' ⟨(hft hv).1,fun ha => hyu (he'.symm.trans ha)⟩ ⟨hu,hyu⟩ he'⟩
    have hn : f x ∉ f '' (Q \ V) := fun ⟨u,hu,he⟩ => hu.2 ((hfi hu.1 hxq he).symm ▸ hx)
    have hcl := ((hQ.diff hVo).image_of_continuousOn (hfc.mono sdiff_subset)).isClosed
    filter_upwards [hfQ,hcl.isOpen_compl.mem_nhds hn] with t ht hn'
    obtain ⟨u,hu,rfl⟩ := ht
    exact ⟨u,by by_contra h; exact hn' ⟨u,⟨hu,h⟩,rfl⟩,rfl⟩
end TauCeti
end

noncomputable section
namespace TauCeti
open Metric Function Set Topology Filter Module
open scoped RealInnerProductSpace
private theorem cellular {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MetricSpace M] [CompactSpace M] {X U : Set M}
    (hX : IsClosed X) (hU : IsOpen U) (hu : X ⊆ U)
    (h : ∀ V : Set M, IsOpen V → X ⊆ V → ∃ θ : E → M,
      IsOpenEmbedding θ ∧ X ⊆ range θ ∧ closure (range θ) ⊆ V) :
    ∃ g : M → M, Continuous g ∧ Surjective g ∧
      (∀ x y, g x = g y ↔ x = y ∨ x ∈ X ∧ y ∈ X) ∧ ∀ x ∉ U, g x = x := by
  classical
  have : Nonempty M := ⟨(h U hU hu).choose 0⟩
  choose! e he hXe heU using h
  let V : ℕ → Set M := fun n ↦ Nat.rec U
    (fun i Vi ↦ range (e Vi) ∩ thickening (1 / ((i : ℝ) + 1)) X) n
  have hV (i : ℕ) : IsOpen (V i) ∧ X ⊆ V i := by
    induction i with
    | zero => exact ⟨hU, hu⟩
    | succ i ih =>
      exact ⟨(he _ ih.1 ih.2).isOpen_range.inter isOpen_thickening,
        subset_inter (hXe _ ih.1 ih.2) (self_subset_thickening Nat.one_div_pos_of_nat X)⟩
  let K := fun i => closure (range (e (V i)))
  have hK (i : ℕ) : K (i + 1) ⊆ range (e (V i)) :=
    (heU _ (hV (i+1)).1 (hV (i+1)).2).trans inter_subset_left
  have heq : (⋂ i, K i) = X := by
    refine subset_antisymm (fun z hz ↦ ?_) (subset_iInter fun i ↦
      (hXe _ (hV i).1 (hV i).2).trans subset_closure)
    rw [← hX.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
    have hzU := heU _ (hV (i + 1)).1 (hV (i + 1)).2 (mem_iInter.1 hz (i + 1))
    change _ ∈ _ ∩ thickening (1 / ((i : ℝ) + 1)) X at hzU
    obtain ⟨b, hb, hzb⟩ := mem_thickening_iff.1 hzU.2
    exact ⟨b, hb, hzb.trans hi⟩
  obtain ⟨g,hc,hs,hf,hoff⟩ := exists_collapse_iInter (θ := fun i => e (V i))
    (fun i => he _ (hV i).1 (hV i).2) (K := K) (fun _ => isClosed_closure.isCompact) hK
    (fun _ => subset_closure)
  rw [heq] at hf
  exact ⟨g,hc,hs,hf,fun x hx => hoff x (fun hz => hx (heU U hU hu (subset_closure hz)))⟩

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {g : sphere (0 : F) 1 → sphere (0 : F) 1} {p q : sphere (0 : F) 1}
private theorem resolveOne (hg : Continuous g) (hgs : Surjective g) (hpq : p ≠ q)
    (hinj : InjOn g (g ⁻¹' {p, q})ᶜ) {w : sphere (0 : F) 1} (hw : g w ∉ ({p,q} : Set _))
    {U : Set (sphere (0 : F) 1)} (hU : IsOpen U) (hu : g ⁻¹' {q} ⊆ U) :
    ∃ c : sphere (0 : F) 1 → sphere (0 : F) 1, Continuous c ∧ Surjective c ∧
      (∀ x y, c x = c y ↔ x = y ∨ g x = q ∧ g y = q) ∧ ∀ x ∉ U, c x = x := by
  have : Nontrivial F := ⟨⟨w, 0, ne_zero_of_mem_unit_sphere w⟩⟩
  let n := finrank ℝ F - 1
  have : Fact (finrank ℝ F = n + 1) :=
    ⟨by have := finrank_pos (R := ℝ) (M := F); dsimp [n]; omega⟩
  let e := stereographic' n w
  have et : e.target = univ := stereographic'_target w
  have es : e.source = {w}ᶜ := stereographic'_source w
  have eo := e.symm.isOpenEmbedding et
  let T := g ⁻¹' {p,q}
  have ht : IsCompact T := ((toFinite ({p,q} : Set _)).isClosed.preimage hg).isCompact
  have hts : T ⊆ e.source := by
    rw [es]
    rintro x hx (rfl : x = w)
    exact hw hx
  obtain ⟨r,hr,htb⟩ := (ht.image_of_continuousOn (e.continuousOn.mono hts)).isBounded.subset_ball_lt 0 0
  let Q := e.symm '' closedBall 0 r
  have hQ : IsCompact Q := (isCompact_closedBall _ _).image eo.continuous
  have hwQ : w ∉ Q := by
    rintro ⟨v,_,he⟩
    have hs := e.map_target (x := v) (by rw [et]; trivial)
    rw [es,he] at hs
    exact hs rfl
  let b := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin n)) r
  have bs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have bt : b.target = ball 0 r := OpenPartialHomeomorph.univBall_target _ hr
  let t := e.symm ∘ b
  have hto : IsOpenEmbedding t := eo.comp (b.isOpenEmbedding bs)
  have htr : range t = e.symm '' ball 0 r := by
    rw [range_comp, ← image_univ, ← bs, b.image_source_eq_target, bt]
  have htq : range t ⊆ interior Q :=
    interior_maximal (show range t ⊆ Q by rw [htr]; exact image_mono ball_subset_closedBall) hto.isOpen_range
  have hT : T ⊆ range t := by
    rw [htr]
    intro x hx
    exact ⟨e x, htb (mem_image_of_mem e hx), e.left_inv (hts hx)⟩
  refine cellular (E := EuclideanSpace ℝ (Fin n)) (isClosed_singleton.preimage hg) hU hu ?_
  intro V hv hv'
  obtain ⟨f,hc,hi,hm,hfix,ho⟩ := insertCell hg hgs hpq hinj hQ hw hwQ (hT.trans htq) hv hv'
  have htQ : MapsTo t univ Q := fun x _ => interior_subset (htq (mem_range_self x))
  refine ⟨f ∘ t, isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨continuousOn_univ.mp (hc.comp hto.continuous.continuousOn htQ),
      fun x y he => hto.injective (hi (htQ (mem_univ x)) (htQ (mem_univ y)) he),
      fun W hW => ?_⟩, ?_, ?_⟩
  · rw [image_comp]
    exact ho _ ((image_subset_range _ _).trans htq) (hto.isOpenMap W hW)
  · intro x hx
    obtain ⟨v,hv⟩ := hT (show x ∈ T from Or.inr hx)
    exact ⟨v,by rw [comp_apply,hv]; exact hfix hx⟩
  · rw [range_comp]
    exact (closure_minimal (image_mono (htq.trans interior_subset))
      (hQ.image_of_continuousOn hc).isClosed).trans hm.image_subset
end TauCeti
end

noncomputable section
namespace TauCeti
open Metric Function Set Topology Filter Module
open scoped RealInnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
private theorem correctPair {g : sphere (0 : F) 1 → sphere (0 : F) 1}
    {p q : sphere (0 : F) 1} (hg : Continuous g) (hs : Surjective g) (hpq : p ≠ q)
    (hi : InjOn g (g ⁻¹' {p,q})ᶜ) {w : sphere (0 : F) 1} (hw : g w ∉ ({p,q} : Set _))
    {A B : Set (sphere (0 : F) 1)} (ha : IsOpen A) (hb : IsOpen B) (hd : Disjoint A B)
    (hp : g ⁻¹' {p} ⊆ A) (hq : g ⁻¹' {q} ⊆ B) :
    ∃ e : sphere (0 : F) 1 ≃ₜ sphere (0 : F) 1, ∀ x, ∃ y, e x = g y ∧
      (x ∈ A ↔ y ∈ A) ∧ (x ∈ B ↔ y ∈ B) := by
  obtain ⟨d,dc,ds,df,doff⟩ := resolveOne hg hs hpq hi hw hb hq
  rw [pair_comm] at hi hw
  obtain ⟨c,cc,cs,cf,coff⟩ := resolveOne hg hs hpq.symm hi hw ha hp
  have cd (x) : g (d x) = p ↔ g x = p := by
    by_cases hx : x ∈ B
    · have hx' : d x ∈ B := by
        by_contra h
        rcases (df (d x) x).mp (doff _ h) with he|he
        · exact h (he.symm ▸ hx)
        exact h (hq he.1)
      exact iff_of_false (fun h => disjoint_left.mp hd (hp h) hx')
        (fun h => disjoint_left.mp hd (hp h) hx)
    rw [doff _ hx]
  have hf (x y) : (c ∘ d) x = (c ∘ d) y ↔ g x = g y := by
    rw [comp_apply,comp_apply,cf,df,cd,cd]
    refine ⟨?_,fun h => ?_⟩
    · rintro ((rfl|⟨hx,hy⟩)|⟨hx,hy⟩)
      · rfl
      · exact hx.trans hy.symm
      exact hx.trans hy.symm
    rcases eq_or_ne (g x) q with hx|hx
    · exact Or.inl (Or.inr ⟨hx,h.symm.trans hx⟩)
    rcases eq_or_ne (g x) p with hx'|hx'
    · exact Or.inr ⟨hx',h.symm.trans hx'⟩
    have ht : g x ∉ ({q,p} : Set _) := by simp [hx,hx']
    exact Or.inl (Or.inl (hi ht (show g y ∉ ({q,p} : Set _) by rwa [← h]) h))
  let πq : C(sphere (0 : F) 1,sphere (0 : F) 1) := ⟨c ∘ d,cc.comp dc⟩
  have hqt : IsQuotientMap πq := .of_surjective_continuous (cs.comp ds) (cc.comp dc)
  have hfact : FactorsThrough g πq := fun x y h => (hf x y).mp h
  let a := hqt.lift ⟨g,hg⟩ hfact
  have he (x) : a ((c ∘ d) x) = g x := DFunLike.congr_fun (hqt.lift_comp ⟨g,hg⟩ hfact) x
  have hai : Injective a := by
    intro u v huv
    obtain ⟨x,rfl⟩ := cs.comp ds u
    obtain ⟨y,rfl⟩ := cs.comp ds v
    exact (hf _ _).mpr (by rwa [he,he] at huv)
  have has : Surjective a := fun z => let ⟨x,hx⟩ := hs z; ⟨_,(he x).trans hx⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective a ⟨hai,has⟩)
    a.continuous, fun x => ?_⟩
  obtain ⟨y,rfl⟩ := cs.comp ds x
  refine ⟨y,he y,?_⟩
  have hd' : d y ∈ B ↔ y ∈ B := by
    by_cases h : y ∈ B
    · refine iff_of_true ?_ h
      by_contra h'
      rcases (df _ _).mp (doff _ h') with e|e
      · exact h' (e.symm ▸ h)
      exact h' (hq e.1)
    rw [doff _ h]
  have hc' : c (d y) ∈ A ↔ d y ∈ A := by
    by_cases h : d y ∈ A
    · refine iff_of_true ?_ h
      by_contra h'
      rcases (cf _ _).mp (coff _ h') with e|e
      · exact h' (e.symm ▸ h)
      exact h' (hp e.1)
    rw [coff _ h]
  rw [comp_apply, hc']
  constructor
  · by_cases h : y ∈ B
    · exact iff_of_false (fun h' => disjoint_left.mp hd h' (hd'.mpr h))
        (fun h' => disjoint_left.mp hd h' h)
    rw [doff _ h]
  · by_cases h : d y ∈ A
    · exact iff_of_false (disjoint_left.mp hd (hc'.mpr h)) (fun h' => disjoint_left.mp hd h (hd'.mpr h'))
    rw [coff _ h,hd']

theorem straighten {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nonempty (sphere (0 : E) 1)] [PreconnectedSpace (sphere (0 : E) 1)]
    [LocallyConnectedSpace (sphere (0 : E) 1)] [PreconnectedSpace (sphere (0 : F) 1)]
    (p : sphere (0 : F) 1) (he : finrank ℝ E = finrank ℝ (ℝ ∙ (p : F))ᗮ)
    {σ : sphere (0 : E) 1 → sphere (0 : F) 1} (hl : IsLocallyBicollared σ) (hi : Injective σ)
    {A B : Set (sphere (0 : F) 1)} (ha : IsOpen A) (hb : IsOpen B) (hd : Disjoint A B)
    (hc : (range σ)ᶜ = A ∪ B) (na : A.Nonempty) (nb : B.Nonempty) :
    ∃ H : sphere (0 : F) 1 ≃ₜ sphere (0 : F) 1, ∀ x,
      (⟪(H x : F), (p : F)⟫ = 0 ↔ x ∈ range σ) ∧ (0 < ⟪(H x : F), (p : F)⟫ ↔ x ∈ A) := by
  obtain ⟨b,hb',hpos,hneg⟩ := hl.exists_isBicollar hi ha hb hd hc na nb
  let e := sphereHomeomorphOfFinrankEq he
  let g := collapse p hb' e A
  have hgc : Continuous g := continuous_collapse hd hpos hneg ha hb hc
  have hz := inner_collapse_eq_zero_iff p hb' e A
  have hpp : ⟪(p : F), (p : F)⟫ = 1 := by simp
  have hgp (y) : 0 < ⟪(g y : F), (p : F)⟫ ↔ y ∈ A := by
    by_cases hy : y ∈ range b
    · obtain ⟨⟨x,t⟩,rfl⟩ := hy
      have hiff : b (x,t) ∈ A ↔ 0 < t := by
        refine ⟨fun h => ?_,fun h => hpos (x := (x,t)) ⟨trivial,h⟩⟩
        rcases lt_trichotomy t 0 with ht|rfl|ht
        · exact (disjoint_left.mp hd h (hneg (x := (x,t)) ⟨trivial,ht⟩)).elim
        · have ht : b (x,0) ∈ (range σ)ᶜ := by rw [hc]; exact Or.inl h
          exact (ht ⟨x,(hb'.apply_zero x).symm⟩).elim
        exact ht
      simp [g,collapse_apply,coe_projIcc,hiff]
    · simp only [g,collapse,hy,↓reduceIte]
      split_ifs with h <;> simp [h]
  have hpa : g ⁻¹' {p} ⊆ A := by
    intro x hx
    apply (hgp x).mp
    rw [show g x = p from hx,hpp]
    exact one_pos
  have hnb : g ⁻¹' {-p} ⊆ B := by
    intro x hx
    have h : ⟪(g x : F), (p : F)⟫ = -1 := by rw [show g x = -p from hx,coe_neg_sphere,inner_neg_left,hpp]
    have ht : x ∈ (range σ)ᶜ := fun h' => (by linarith [(show ⟪(g x : F), (p : F)⟫ = 0 from (hz x).mpr h')] : False)
    rw [hc] at ht
    exact ht.resolve_left fun h' => by linarith [(hgp x).mpr h']
  obtain ⟨u⟩ := ‹Nonempty (sphere (0 : E) 1)›
  have hw : g (σ u) ∉ ({p,-p} : Set _) := by
    have h : ⟪(g (σ u) : F), (p : F)⟫ = 0 := (hz _).mpr (mem_range_self _)
    rintro (hy|hy)
    · rw [hy,hpp] at h; norm_num at h
    rw [mem_singleton_iff.mp hy,coe_neg_sphere,inner_neg_left,hpp] at h
    norm_num at h
  obtain ⟨H,hH⟩ := correctPair hgc (surjective_collapse p hb' e A) (ne_neg_of_mem_unit_sphere ℝ p)
    (injOn_collapse p hb' e A) hw ha hb hd hpa hnb
  refine ⟨H,fun x => ?_⟩
  obtain ⟨y,hy,ha',hb''⟩ := hH x
  have hxy : x ∈ range σ ↔ y ∈ range σ := by
    rw [← not_iff_not, ← mem_compl_iff, ← mem_compl_iff, hc, mem_union, mem_union, ha', hb'']
  rw [hy,hgp,ha',hxy]
  exact ⟨hz y,Iff.rfl⟩
end TauCeti
end

-- TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
noncomputable section
open Metric Set Filter Topology
namespace TauCeti
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
def sphereCone (f : sphere (0 : E) 1 → F) (x : E) : F :=
  open scoped Classical in
  if hx : x = 0 then 0 else ‖x‖ • f (homeomorphUnitSphereProd E ⟨x, mem_compl_singleton_iff.2 hx⟩).1
variable {f : sphere (0 : E) 1 → F}
@[simp]
theorem sphereCone_zero (f : sphere (0 : E) 1 → F) : sphereCone f 0 = 0 := by
  simp [sphereCone]
theorem sphereCone_of_ne_zero {x : E} (hx : x ≠ 0) :
    sphereCone f x = ‖x‖ • f (homeomorphUnitSphereProd E ⟨x, mem_compl_singleton_iff.2 hx⟩).1 :=
  by simp [sphereCone, hx]
theorem sphereCone_smul_coe {r : ℝ} (hr : 0 ≤ r) (u : sphere (0 : E) 1) :
    sphereCone f (r • (u : E)) = r • f u := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  have hne : r • (u : E) ≠ 0 := smul_ne_zero hr.ne' (norm_ne_zero_iff.1 (by simp [hu]))
  have hn : ‖r • (u : E)‖ = r := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le]
  rw [sphereCone_of_ne_zero hne, hn]
  congr 2
  ext
  rw [homeomorphUnitSphereProd_apply_fst_coe, hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
@[simp]
theorem sphereCone_coe (u : sphere (0 : E) 1) : sphereCone f u = f u := by
  simpa using sphereCone_smul_coe (f := f) zero_le_one u
theorem eq_zero_or_exists_eq_smul_coe_sphere (x : E) :
    x = 0 ∨ ∃ r : ℝ, 0 < r ∧ ∃ u : sphere (0 : E) 1, x = r • (u : E) := by
  rcases eq_or_ne x 0 with hx | hx
  · exact .inl hx
  refine .inr ⟨‖x‖, norm_pos_iff.2 hx,
    ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hx)⟩, ?_⟩
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
theorem sphereCone_smul {t : ℝ} (ht : 0 ≤ t) (x : E) :
    sphereCone f (t • x) = t • sphereCone f x := by
  rcases eq_zero_or_exists_eq_smul_coe_sphere x with rfl | ⟨r, hr, u, rfl⟩
  · simp
  rw [smul_smul, sphereCone_smul_coe (mul_nonneg ht hr.le), sphereCone_smul_coe hr.le, smul_smul]
@[simp]
theorem sphereCone_subtypeVal : sphereCone ((↑) : sphere (0 : E) 1 → E) = id := by
  funext x
  rcases eq_zero_or_exists_eq_smul_coe_sphere x with rfl | ⟨r, hr, u, rfl⟩
  · simp
  simp [sphereCone_smul_coe hr.le]
theorem norm_sphereCone (hf : ∀ u, ‖f u‖ = 1) (x : E) : ‖sphereCone f x‖ = ‖x‖ := by
  rcases eq_zero_or_exists_eq_smul_coe_sphere x with rfl | ⟨r, hr, u, rfl⟩
  · simp
  rw [sphereCone_smul_coe hr.le, norm_smul, norm_smul, hf, norm_eq_of_mem_sphere u]
theorem continuous_sphereCone (hf : Continuous f) {c : ℝ} (hc : ∀ u, ‖f u‖ ≤ c) :
    Continuous (sphereCone f) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, sphereCone_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ y : E, ‖sphereCone f y‖ ≤ c * ‖y‖ := fun y => by
      rcases eq_zero_or_exists_eq_smul_coe_sphere y with rfl | ⟨r, hr, u, rfl⟩
      · simp
      rw [sphereCone_smul_coe hr.le, norm_smul, norm_smul, norm_eq_of_mem_sphere u, mul_one,
        mul_comm]
      exact mul_le_mul_of_nonneg_right (hc u) (norm_nonneg _)
    have h0 : Tendsto (fun y : E => c * ‖y‖) (𝓝 0) (𝓝 0) :=
      (continuous_const.mul continuous_norm).tendsto' 0 0 (by simp)
    exact squeeze_zero (fun y => norm_nonneg _) hle h0
  · 
    have hcont : ContinuousOn (sphereCone f) {0}ᶜ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : ({0}ᶜ : Set E).domRestrict (sphereCone f) =
          (fun p => (p.2 : ℝ) • f p.1) ∘ homeomorphUnitSphereProd E := by
        funext y
        rw [domRestrict_apply, sphereCone_of_ne_zero y.2, Function.comp_apply,
          homeomorphUnitSphereProd_apply_snd_coe]
      rw [heq]
      exact ((continuous_subtype_val.comp continuous_snd).smul (hf.comp continuous_fst)).comp
        (homeomorphUnitSphereProd E).continuous
    exact hcont.continuousAt (isOpen_compl_singleton.mem_nhds hx)
theorem sphereCone_sphereCone (g : sphere (0 : F) 1 → G) (f : sphere (0 : E) 1 → sphere (0 : F) 1)
    (x : E) : sphereCone g (sphereCone ((↑) ∘ f) x) = sphereCone (g ∘ f) x := by
  rcases eq_zero_or_exists_eq_smul_coe_sphere x with rfl | ⟨r, hr, u, rfl⟩
  · simp
  rw [sphereCone_smul_coe hr.le, sphereCone_smul_coe hr.le, Function.comp_apply,
    sphereCone_smul_coe hr.le, Function.comp_apply]
end TauCeti
end

noncomputable section
namespace Ball95287
open Metric Function Set Topology Filter
open scoped unitInterval

private theorem oddLoop {r : ℝ} (hr : 0 < r)
    (L : sphere (0 : ℂ) r → ℂ) (hc : Continuous L)
    (ho : ∀ z, Complex.exp (L (-z)) = -Complex.exp (L z)) : False := by
  have : PreconnectedSpace (sphere (0 : ℂ) r) :=
    Subtype.preconnectedSpace (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ _)
  let d := fun z => L (-z) - L z
  have hd (z) : Complex.exp (d z) = -1 := by
    rw [show d z = _ from rfl, Complex.exp_sub,ho,neg_div,div_self (Complex.exp_ne_zero _)]
  obtain ⟨z⟩ : Nonempty (sphere (0 : ℂ) r) :=
    (NormedSpace.sphere_nonempty.mpr hr.le).to_subtype
  have h := Complex.isCoveringMap_exp.const_of_comp (g := d)
    (by unfold d; fun_prop) (fun x y => Subtype.ext ((hd x).trans (hd y).symm)) z (-z)
  simp only [d,neg_neg] at h
  have he : L (-z) = L z := by linear_combination (norm := ring) h / 2
  have he' := ho z
  rw [he] at he'
  exact Complex.exp_ne_zero _ (by linear_combination (norm := ring) he' / 2)

private theorem center_open {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn f (closedBall 0 r)) (hi : InjOn f (closedBall 0 r)) :
    f '' closedBall 0 r ∈ 𝓝 (f 0) := by
  let D := closedBall (0 : ℂ) r
  let S := sphere (0 : ℂ) r
  have hSD : S ⊆ D := sphere_subset_closedBall
  let a : I × S → ℂ := fun p => -(p.1 : ℝ) • (p.2 : ℂ)
  have ha : Continuous a := by unfold a; fun_prop
  have had (p : I × S) : a p ∈ D := by
    rw [mem_closedBall_zero_iff]
    simp only [a,norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg p.1.2.1,
      mem_sphere_zero_iff_norm.mp p.2.2]
    exact mul_le_of_le_one_left hr.le p.1.2.2
  let H : ℂ → I × S → ℂ := fun y p =>
    f p.2 - f (a p) - (1 - (p.1 : ℝ)) • (y - f 0)
  have hH : Continuous (uncurry H) := by
    have c1 : Continuous (fun p : I × S => f p.2) :=
      hc.comp_continuous (continuous_subtype_val.comp continuous_snd) (fun p => hSD p.2.2)
    have c2 : Continuous (fun p => f (a p)) := hc.comp_continuous ha had
    exact ((c1.sub c2).comp continuous_snd).sub (by fun_prop)
  have hh : ∀ᶠ y in 𝓝 (f 0), ∀ p ∈ (univ : Set (I × S)), H y p ≠ 0 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro p _
    apply hH.continuousAt.eventually_ne
    simp only [uncurry,H,sub_self,smul_zero,sub_zero, ne_eq, sub_eq_zero]
    intro h
    have he := hi (hSD p.2.2) (had p) h
    have hz : (p.2 : ℂ) ≠ 0 := fun h => hr.ne' (by rw [← mem_sphere_zero_iff_norm.mp p.2.2,h,norm_zero])
    have he' : (1 : ℝ) • (p.2 : ℂ) = -(p.1 : ℝ) • (p.2 : ℂ) := by rw [one_smul]; exact he
    linarith [smul_left_injective ℝ hz he',p.1.2.1]
  filter_upwards [hh] with y hy
  by_contra h
  have h0 : (0 : ℂ) ∈ D := mem_closedBall_self hr.le
  have hf (z : D) : f z - y ≠ 0 := sub_ne_zero.mpr fun he => h ⟨z,z.2,he⟩
  let F : C(D,{z : ℂ // z ≠ 0}) :=
    ⟨fun z => ⟨_,hf z⟩, (hc.domRestrict.sub continuous_const).subtype_mk _⟩
  have : ContractibleSpace D := (convex_closedBall _ _).contractibleSpace ⟨_,h0⟩
  have : LocallyPathConnectedSpace D := (convex_closedBall _ _).locallyPathConnectedSpace
  obtain ⟨G,⟨_,hg⟩,_⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts F ⟨0,h0⟩
    (Complex.log (f 0-y)) (Subtype.ext (Complex.exp_log (hf ⟨0,h0⟩)))
  let H' : C(I × S,{z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨H y p,hy _ trivial⟩,(hH.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let g' : C(S,ℂ) := ⟨G ∘ inclusion hSD,G.continuous.comp (continuous_inclusion _)⟩
  have he (z : S) : H' (0,z) = ⟨_,Complex.exp_ne_zero (g' z)⟩ := by
    refine Subtype.ext ?_
    change H y (0,z) = Complex.exp (G (inclusion hSD z))
    have ht : Complex.exp (G (inclusion hSD z)) = f z - y :=
      congrArg Subtype.val (congr_fun hg (inclusion hSD z))
    simp [ht,H,a]
  let L := Complex.isCoveringMap_exp.liftHomotopy H' g' he
  have hl (z : S) : Complex.exp (L (1,z)) = H y (1,z) :=
    congrArg Subtype.val (congr_fun (Complex.isCoveringMap_exp.liftHomotopy_lifts H' g' he) (1,z))
  refine oddLoop hr (fun z => L (1,z)) (L.continuous.comp (continuous_const.prodMk continuous_id))
    (fun z => ?_)
  simp [hl,H,a]

theorem plane_open {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn f U)
    (hi : InjOn f U) : IsOpen (f '' U) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  let e := Homeomorph.addRight x
  have hm : MapsTo e (closedBall 0 r) U := fun z hz => hb (by simpa [e,mem_closedBall] using hz)
  have h := center_open hr (hc.comp e.continuous.continuousOn hm) (hi.comp e.injective.injOn hm)
  rw [image_comp] at h
  simpa [e] using (mem_of_superset h (image_mono (f := f) hm.image_subset))
end Ball95287
end

noncomputable section
namespace Ball95287
open Set Function Metric Topology Filter
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
-- 紧致的一维流形中存在一条简单闭曲线。
omit [CompactSpace X] [Nonempty X] in
private theorem extendArc {f : ℝ → X} {b : ℝ} (hb : 0 < b)
    (hf : Continuous f) (hi : InjOn f (Icc 0 b))
    {v : ℝ → X} (hv : IsOpenEmbedding v) {t : ℝ} (ht : t ∈ Ioo (-1) 1) (he : v t = f b) :
    ∃ g : ℝ → X, ∃ r : ℝ, Continuous g ∧ Injective g ∧ g 0 = f b ∧ 0 < r ∧
      (g r = v (-1) ∨ g r = v 1) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo 0 δ, g s ∉ f '' Icc 0 b := by
  have h : f ⁻¹' (range v) ∈ 𝓝 b := hf.continuousAt.preimage_mem_nhds
    (hv.isOpen_range.mem_nhds ⟨t,he⟩)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨a,ha,hb'⟩ := exists_between (show max 0 (b-ε) < b by simp [hb,hε])
  obtain ⟨ha0,ha'⟩ := max_lt_iff.mp ha
  have hsep : f '' Ioo a b ⊆ v '' Iio t ∪ v '' Ioi t := by
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨u,hu⟩ := hsub (show s ∈ ball b ε by rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hs.1,hs.2])
    rcases lt_trichotomy u t with h|rfl|h
    · exact Or.inl ⟨u,h,hu⟩
    · exact (hs.2.ne (hi ⟨(ha0.trans hs.1).le,hs.2.le⟩ ⟨hb.le,le_rfl⟩ (hu.symm.trans he))).elim
    exact Or.inr ⟨u,h,hu⟩
  have hdis : Disjoint (v '' Iio t) (v '' Ioi t) := by
    rw [disjoint_left]
    rintro _ ⟨u,hu,rfl⟩ ⟨w,hw,hw'⟩
    exact (lt_asymm (show u < t from hu) (show t < u from hv.injective hw' ▸ hw))
  have hside := (isPreconnected_Ioo.image f hf.continuousOn).subset_or_subset
    (hv.isOpenMap _ isOpen_Iio) (hv.isOpenMap _ isOpen_Ioi) hdis hsep
  have hex : ∃ g : ℝ → X, ∃ r : ℝ, Continuous g ∧ Injective g ∧ g 0 = f b ∧ 0 < r ∧
      (g r = v (-1) ∨ g r = v 1) ∧ ∀ s : ℝ, 0 < s → g s ∉ f '' Ioo a b := by
    rcases hside with h|h
    · refine ⟨fun s => v (t+s),1-t,hv.continuous.comp (by fun_prop),hv.injective.comp
        (add_right_injective _),by simpa using he,sub_pos.mpr ht.2,
        Or.inr (by ring_nf),fun s hpos hs => ?_⟩
      exact disjoint_left.mp hdis (h hs) ⟨t+s,lt_add_of_pos_right _ hpos,rfl⟩
    · refine ⟨fun s => v (t-s),t+1,hv.continuous.comp (by fun_prop),hv.injective.comp
        (fun _ _ he => sub_right_injective he),by simpa using he,by linarith [ht.1],
        Or.inl (by ring_nf),fun s hpos hs => ?_⟩
      exact disjoint_left.mp hdis ⟨t-s,sub_lt_self _ hpos,rfl⟩ (h hs)
  obtain ⟨g,r,hg,hgi,hg0,hr,hgr,hgs⟩ := hex
  have hn : g 0 ∉ f '' Icc 0 a := by
    rintro ⟨u,hu,hu'⟩
    exact (hu.2.trans_lt hb').ne (hi ⟨hu.1,hu.2.trans hb'.le⟩ ⟨hb.le,le_rfl⟩ (hu'.trans hg0))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp
    (hg.continuousAt.preimage_mem_nhds ((isCompact_Icc.image hf).isClosed.isOpen_compl.mem_nhds hn))
  refine ⟨g,r,hg,hgi,hg0,hr,hgr,δ,hδ,?_⟩
  rintro s hs ⟨u,hu,hu'⟩
  rcases le_or_gt u a with hua|hua
  · exact hδ' (show s ∈ ball 0 δ by simpa [Real.dist_eq,abs_of_pos hs.1] using hs.2)
      ⟨u,⟨hu.1,hua⟩,hu'⟩
  rcases hu.2.eq_or_lt with rfl|hub
  · exact hs.1.ne (hgi (hg0.trans hu'))
  exact hgs _ hs.1 ⟨u,⟨hua,hub⟩,hu'⟩

theorem circleIn (h : ∀ x : X, ∃ e : ℝ → X, IsOpenEmbedding e ∧ e 0 = x) :
    ∃ γ : Circle → X, Continuous γ ∧ Injective γ := by
  classical
  choose e ho he using h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => e x '' Ioo (-1) 1)
    (fun x => (ho x).isOpenMap _ isOpen_Ioo) (fun x _ => mem_iUnion.mpr ⟨x,0,by norm_num,he x⟩)
  let P := (fun x => e x (-1)) '' (s : Set X) ∪ (fun x => e x 1) '' (s : Set X)
  have hp : P.Finite := (s.finite_toSet.image _).union (s.finite_toSet.image _)
  let A := {W : Set X | ∃ (f : ℝ → X) (b : ℝ), 0 < b ∧ Continuous f ∧
    InjOn f (Icc 0 b) ∧ W = P ∩ f '' Icc 0 b}
  have ha : A.Finite := hp.powerset.subset (by rintro _ ⟨f,b,_,_,_,rfl⟩; exact inter_subset_left)
  let x := Classical.arbitrary X
  have han : A.Nonempty := ⟨_,e x,1,one_pos,(ho x).continuous,(ho x).injective.injOn,rfl⟩
  obtain ⟨_,⟨f,b,hb,hf,hi,rfl⟩,hmax⟩ := Set.exists_max_image A ncard ha han
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hs (mem_univ (f b)))
  obtain ⟨t,ht,het⟩ := hy'
  obtain ⟨g,r,hg,hgi,hg0,hr,hgr,δ,hδ,hgs⟩ := extendArc hb hf hi (ho y) ht het
  have hpr : g r ∈ P := hgr.elim (fun h' => Or.inl ⟨y,hy,h'.symm⟩) (fun h' => Or.inr ⟨y,hy,h'.symm⟩)
  let k := fun z => if z ≤ b then f z else g (z-b)
  have hk : Continuous k := continuous_if_le continuous_id continuous_const hf.continuousOn
    (hg.comp (continuous_id.sub continuous_const)).continuousOn (fun z hz => by
      change z = b at hz; rw [hz,sub_self,hg0])
  have kf (z) (hz : z ≤ b) : k z = f z := if_pos hz
  have kg (z) (hz : b < z) : k z = g (z-b) := if_neg hz.not_ge
  have kj {V : Set ℝ} (hV : V ⊆ Ici 0)
      (hv : ∀ z ∈ V, b < z → g (z-b) ∉ f '' Icc 0 b) : InjOn k V := by
    intro i hi' j hj' heq
    rcases le_or_gt i b with ii|ii <;> rcases le_or_gt j b with jj|jj
    · exact hi ⟨hV hi',ii⟩ ⟨hV hj',jj⟩ (by rwa [kf i ii,kf j jj] at heq)
    · exact (hv _ hj' jj ⟨i,⟨hV hi',ii⟩,by rwa [kf i ii,kg j jj] at heq⟩).elim
    · exact (hv _ hi' ii ⟨j,⟨hV hj',jj⟩,by rw [kg i ii,kf j jj] at heq; exact heq.symm⟩).elim
    · rw [kg i ii,kg j jj] at heq
      exact sub_left_injective (hgi heq)
  let D := Icc δ r ∩ g ⁻¹' (f '' Icc 0 b)
  have hd : IsCompact D := isCompact_Icc.inter_right ((isCompact_Icc.image hf).isClosed.preimage hg)
  have hn : ∀ u ∈ Ioc 0 r, u ∉ D → g u ∉ f '' Icc 0 b := by
    intro u hu hnu hgu
    rcases lt_or_ge u δ with h|h
    · exact hgs u ⟨hu.1,h⟩ hgu
    exact hnu ⟨⟨h,hu.2⟩,hgu⟩
  have hdne : D.Nonempty := by
    by_contra hh
    have hki : InjOn k (Icc 0 (b+r)) := kj (fun _ h => h.1) (fun z hz hz' =>
      hn _ ⟨sub_pos.mpr hz',by linarith [hz.2]⟩ (fun h => hh ⟨_,h⟩))
    have hl := hmax _ (show P ∩ k '' Icc 0 (b+r) ∈ A from
      ⟨k,b+r,add_pos hb hr,hk,hki,rfl⟩)
    apply hl.not_gt
    refine ncard_lt_ncard ⟨inter_subset_inter (Subset.rfl) ?_,?_⟩ (hp.inter_of_left _)
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨z,⟨hz.1,by linarith [hz.2]⟩,kf z hz.2⟩
    · intro h
      have hkr : g r ∈ k '' Icc 0 (b+r) :=
        ⟨b+r,⟨(add_pos hb hr).le,le_rfl⟩,by rw [kg _ (by linarith),add_sub_cancel_left]⟩
      exact hn r ⟨hr,le_rfl⟩ (fun h => hh ⟨_,h⟩) (h ⟨hpr,hkr⟩).2
  obtain ⟨u,hu,hmin⟩ := hd.exists_isMinOn hdne continuous_id.continuousOn
  have hu0 := hδ.trans_le hu.1.1
  obtain ⟨v,hv,heq⟩ := hu.2
  have hvu := hv.2.trans_lt (lt_add_of_pos_right b hu0)
  have hki : InjOn k (Ico v (b+u)) := by
    refine kj (fun _ h => hv.1.trans h.1) ?_
    intro z hz hz'
    exact hn _ ⟨sub_pos.mpr hz',by linarith [hz.2,hu.1.2]⟩
      (fun h => (show z-b < u by linarith [hz.2]).not_ge (hmin h))
  let p := b+u-v
  have hp0 : 0 < p := sub_pos.mpr hvu
  have : Fact (0 < p) := ⟨hp0⟩
  have hvp : v+p = b+u := by dsimp [p]; ring
  have heq' : k v = k (v+p) := by rw [hvp,kf v hv.2,kg _ (by linarith),add_sub_cancel_left,heq]
  let l := AddCircle.liftIco p v k
  have hl : Continuous l := AddCircle.liftIco_continuous heq' hk.continuousOn
  have hli : Injective l := ((AddCircle.equivIco p v).injective_comp _).mpr
    (Set.injOn_iff_injective.mp (by rwa [hvp]))
  exact ⟨l ∘ (AddCircle.homeomorphCircle hp0.ne').symm,
    hl.comp (Homeomorph.continuous _),hli.comp (Homeomorph.injective _)⟩
end Ball95287
end

noncomputable section
namespace Ball95287
open OMA.S_mo_95287 Set Function Metric Topology Filter
abbrev V := Ambient
abbrev Tet := Affine.Simplex ℝ V 3
abbrev Idx := Fin 4
def basis (s : Tet) : AffineBasis Idx ℝ V :=
  ⟨s.points,s.independent,s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by simp [V,Ambient])⟩
abbrev c (s : Tet) (i : Idx) := (basis s).coord i
abbrev body (s : Tet) := s.closedInterior
theorem cc (s : Tet) (i : Idx) : Continuous (c s i) := (c s i).continuous_of_finiteDimensional
theorem mem_body {s : Tet} {x : V} : x ∈ body s ↔ ∀ i, 0 ≤ c s i x := by
  rw [body,← Affine.Simplex.convexHull_eq_closedInterior]
  change x ∈ convexHull ℝ (range (basis s)) ↔ _
  rw [AffineBasis.convexHull_eq_nonneg_coord]
  rfl
theorem cpt (s : Tet) (i j : Idx) : c s i (s.points j) = if i = j then 1 else 0 :=
  (basis s).coord_apply i j
theorem eq_pt {s : Tet} {i : Idx} {x : V} (hx : x ∈ body s) (hi : 1 ≤ c s i x) :
    x = s.points i := by
  have hn := mem_body.mp hx
  have hs : ∑ j, c s j x = 1 := (basis s).sum_coord_apply_eq_one x
  have hj (j : Idx) (hji : j ≠ i) : c s j x = 0 := by
    have hle : ∑ k ∈ ({i,j} : Finset Idx), c s k x ≤ ∑ k, c s k x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hn k)
    rw [Finset.sum_pair hji.symm,hs] at hle
    linarith [hn j]
  rw [Finset.sum_eq_single i (fun j _ h => hj j h) (by simp)] at hs
  have he : ∑ j, c s j x • s.points j = x := (basis s).linear_combination_coord_eq_self x
  rw [Finset.sum_eq_single i (fun j _ h => by rw [hj j h,zero_smul]) (by simp),hs,one_smul] at he
  exact he.symm
theorem pts_subset {s t : Tet} (h : body s = body t) : range s.points ⊆ range t.points := by
  rintro _ ⟨i,rfl⟩
  by_contra hn
  have ht : range t.points ⊆ c s i ⁻¹' Iio 1 := by
    rintro _ ⟨j,rfl⟩
    change c s i (t.points j) < 1
    apply lt_of_not_ge
    intro hg
    exact hn ⟨j,eq_pt (s := s) (by rw [h]; exact t.point_mem_closedInterior j) hg⟩
  have hcv := convexHull_min ht ((convex_Iio (1 : ℝ)).affine_preimage (c s i))
  rw [Affine.Simplex.convexHull_eq_closedInterior] at hcv
  have hz : c s i (s.points i) < 1 := hcv (show s.points i ∈ body t by rw [← h]; exact s.point_mem_closedInterior i)
  simp [cpt] at hz

theorem face_fixed {n : ℕ} {F : Set V} {s : Tet} (h : IsTetrahedronFace n F (body s)) :
    ∃ (I : Finset Idx) (hi : I.card = n + 1), F = (s.face hi).closedInterior := by
  classical
  obtain ⟨t,J,hJ,he,rfl⟩ := h
  let I := Finset.univ.filter fun i : Idx => s.points i ∈ t.points '' (J : Set Idx)
  have hI : s.points '' (I : Set Idx) = t.points '' (J : Set Idx) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨i,hi,rfl⟩
      exact (Finset.mem_filter.mp hi).2
    · intro x hx
      obtain ⟨i,rfl⟩ := pts_subset (s := t) (t := s) he.symm (image_subset_range _ _ hx)
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
  have hc := congrArg Set.ncard hI
  rw [ncard_image_of_injective _ s.independent.injective,
    ncard_image_of_injective _ t.independent.injective,ncard_coe_finset,ncard_coe_finset] at hc
  refine ⟨I,hc.trans hJ,?_⟩
  rw [← Affine.Simplex.convexHull_eq_closedInterior,← Affine.Simplex.convexHull_eq_closedInterior,
    Affine.Simplex.range_face_points,Affine.Simplex.range_face_points,hI]

theorem face_mem {n : ℕ} {s : Tet} {I : Finset Idx} (hi : I.card = n+1) {x : V} :
    x ∈ (s.face hi).closedInterior ↔ x ∈ body s ∧ ∀ i ∉ I, c s i x = 0 := by
  have h := s.affineCombination_mem_closedInterior_face_iff_nonneg hi
    ((basis s).sum_coord_apply_eq_one x)
  have h' : Finset.univ.affineCombination ℝ s.points (fun i => c s i x) = x :=
    (basis s).affineCombination_coord_eq_self x
  rw [h'] at h
  rw [h,mem_body]
  exact ⟨fun ⟨ha,hb⟩ => ⟨fun i => if he : i ∈ I then ha i he else (hb i he).ge,hb⟩,
    fun ⟨ha,hb⟩ => ⟨fun i _ => ha i,hb⟩⟩
def facet (s : Tet) (i : Idx) := {x ∈ body s | c s i x = 0}
theorem facet_face (s : Tet) (i : Idx) : IsTetrahedronFace 2 (facet s i) (body s) := by
  refine ⟨s,Finset.univ.erase i,by simp,rfl,?_⟩
  ext x
  simp [facet,face_mem]
theorem face_facet {s : Tet} {F : Set V} (h : IsTetrahedronFace 2 F (body s)) :
    ∃ i, F = facet s i := by
  obtain ⟨I,hI,rfl⟩ := face_fixed h
  have hC : Iᶜ.card = 1 := by rw [Finset.card_compl,hI]; decide
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hC
  refine ⟨i,?_⟩
  ext x
  simp only [face_mem,facet,mem_ofPred_eq,← Finset.mem_compl,hi,Finset.mem_singleton]
  simp
theorem face_sub {n : ℕ} {F D : Set V} (h : IsTetrahedronFace n F D) : F ⊆ D := by
  obtain ⟨s,I,hi,rfl,rfl⟩ := h
  exact s.closedInterior_face_subset_closedInterior hi

theorem full_face {F D : Set V} (h : IsTetrahedronFace 3 F D) : F = D := by
  obtain ⟨s,I,hi,rfl,rfl⟩ := h
  have hI := I.eq_univ_of_card (by simpa using hi)
  rw [← Affine.Simplex.convexHull_eq_closedInterior,← Affine.Simplex.convexHull_eq_closedInterior,
    Affine.Simplex.range_face_points,hI,Finset.coe_univ,image_univ]

def Meet (T : Set (Set V)) := T.Pairwise fun A B => (A ∩ B).Nonempty →
  ∃ n : ℕ, IsTetrahedronFace n (A ∩ B) A ∧ IsTetrahedronFace n (A ∩ B) B

theorem shared {T : Set (Set V)} (h : Meet T) {s : Tet} (hs : body s ∈ T)
    {D : Set V} (hd : D ∈ T) (hne : body s ≠ D) {x : V} (hx : x ∈ body s) (hy : x ∈ D) :
    ∃ (n : ℕ) (I : Finset Idx) (hI : I.card = n+1), n < 3 ∧
      body s ∩ D = (s.face hI).closedInterior ∧ IsTetrahedronFace n (body s ∩ D) D := by
  obtain ⟨n,h1,h2⟩ := h hs hd hne ⟨x,hx,hy⟩
  obtain ⟨I,hI,he⟩ := face_fixed h1
  refine ⟨n,I,hI,?_,he,h2⟩
  have hb : I.card ≤ 4 := Finset.card_le_univ _
  have hn : n ≠ 3 := by
    rintro rfl
    exact hne ((full_face h1).symm.trans (full_face h2))
  omega
theorem unique_at {T : Set (Set V)} (h : Meet T) {s : Tet} (hs : body s ∈ T)
    {i : Idx} (hu : facet s i ∈ boundaryFaces T) {x : V} (hx : x ∈ facet s i)
    (hp : ∀ j, j ≠ i → 0 < c s j x) {D : Set V} (hd : D ∈ T) (hy : x ∈ D) : D = body s := by
  by_contra hne
  obtain ⟨n,I,hI,hn,he,h2⟩ := shared h hs hd (Ne.symm hne) hx.1 hy
  have hz := ((face_mem hI).mp (show x ∈ (s.face hI).closedInterior from he ▸ ⟨hx.1,hy⟩)).2
  have hi : Finset.univ.erase i ⊆ I := by
    intro j hj
    by_contra hj'
    exact (hp j (Finset.mem_erase.mp hj).1).ne' (hz j hj')
  have hcard : (Finset.univ.erase i).card = 3 := by simp [Idx]
  have := Finset.card_le_card hi
  have hI' := Finset.eq_of_subset_of_card_le hi (by omega)
  have hn' : n = 2 := by omega
  subst n
  have hq : body s ∩ D = facet s i := by
    rw [he]
    ext z
    simp [face_mem,facet,← hI']
  rw [hq] at h2
  exact hne (ExistsUnique.unique hu ⟨hd,h2⟩ ⟨hs,facet_face _ _⟩)
end Ball95287
end

noncomputable section
namespace Ball95287
open OMA.S_mo_95287 Set Function Metric Topology Filter

lemma lin {f : V →ᵃ[ℝ] ℝ} {x y : V} {a b : ℝ} (hab : a+b=1) :
    f (a • x + b • y) = a * f x + b * f y := by
  have h := f.apply_lineMap x y b
  simp only [AffineMap.lineMap_apply_module,smul_eq_mul,show 1-b=a by linarith] at h
  exact h

theorem genFacet (s : Tet) (i : Idx) :
    ∃ z ∈ facet s i, ∀ j, j ≠ i → 0 < c s j z := by
  let I := Finset.univ.erase i
  let z := I.centroid ℝ (basis s)
  have hn : I.Nonempty := Finset.card_pos.mp (by simp [I,Idx])
  have hj (j) (hji : j ≠ i) : 0 < c s j z := by
    have hj' : j ∈ I := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
    have ht : I.card = 3 := by simp [I,Idx]
    rw [show c s j z = _ from (basis s).coord_apply_centroid hj',ht]
    norm_num
  have hi : c s i z = 0 := by
    exact (basis s).coord_apply_combination_of_notMem (show i ∉ I by simp [I])
      (I.sum_centroidWeights_eq_one_of_nonempty ℝ hn)
  exact ⟨z,⟨mem_body.mpr (fun j => by rcases eq_or_ne j i with rfl|h; exact hi.ge; exact (hj _ h).le),hi⟩,hj⟩

theorem exposed_frontier {T : Set (Set V)} (hT : T.Finite) (h : Meet T)
    (ht : ∀ D ∈ T, IsTetrahedron D) : ⋃₀ (boundaryFaces T) ⊆ frontier (⋃₀ T) := by
  rintro x ⟨F,hF,hx⟩
  have hF0 := hF
  obtain ⟨D,⟨hd,hface⟩,_⟩ := hF0
  obtain ⟨s,rfl⟩ := ht D hd
  obtain ⟨i,rfl⟩ := face_facet hface
  obtain ⟨z,hz,hp⟩ := genFacet s i
  have hsub : openSegment ℝ x z ⊆ frontier (⋃₀ T) := by
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    let u := a • x + b • z
    have hu : u ∈ facet s i := by
      have hu' : u ∈ body s := by
        have hv : Convex ℝ (body s) := by rw [body,← Affine.Simplex.convexHull_eq_closedInterior]; exact convex_convexHull _ _
        exact hv hx.1 hz.1 ha.le hb.le hab
      exact ⟨hu',by dsimp [u]; rw [lin hab,hx.2,hz.2]; ring⟩
    have hp' (j) (hne : j ≠ i) : 0 < c s j u := by
      dsimp [u]
      rw [lin hab]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (mem_body.mp hx.1 j))
        (mul_pos hb (hp j hne))
    have he : ∀ᶠ w in 𝓝 u, w ∈ ⋃₀ T → w ∈ body s := by
      have he' : ∀ᶠ w in 𝓝 u, ∀ E ∈ T, w ∈ E → E = body s := by
        rw [eventually_all_finite hT]
        intro E hE
        by_cases hE' : u ∈ E
        · exact Eventually.of_forall fun _ _ => unique_at h hd hF hu hp' hE hE'
        obtain ⟨t,rfl⟩ := ht E hE
        filter_upwards [t.isClosed_closedInterior.isOpen_compl.mem_nhds hE'] with w hw
        exact fun h => (hw h).elim
      filter_upwards [he'] with w hw
      rintro ⟨E,hE,hw'⟩
      exact hw E hE hw' ▸ hw'
    refine ⟨subset_closure (mem_sUnion_of_mem hu.1 hd), ?_⟩
    intro hin
    have he' := (show ∀ᶠ w in 𝓝 u, w ∈ ⋃₀ T from mem_interior_iff_mem_nhds.mp hin).mp he
    have hn : Tendsto (AffineMap.lineMap u (s.points i)) (𝓝[<] (0 : ℝ)) (𝓝 u) := by
      simpa using (AffineMap.lineMap (k := ℝ) u (s.points i)).continuous_of_finiteDimensional.continuousWithinAt
        (x := 0) (s := Iio 0) |>.tendsto
    obtain ⟨t,ht',hmem⟩ := ((show ∀ᶠ t in 𝓝[<] (0:ℝ), t < 0 from self_mem_nhdsWithin).and (hn.eventually he')).exists
    have hi := mem_body.mp hmem i
    rw [AffineMap.apply_lineMap,hu.2,cpt] at hi
    simp [AffineMap.lineMap_apply_module] at hi
    exact (not_lt.mpr hi) ht'
  exact closure_minimal hsub isClosed_frontier (segment_subset_closure_openSegment (left_mem_segment ℝ x z))

theorem denseNe (l : V →ᵃ[ℝ] ℝ) (hn : ∃ x, l x ≠ 0) : Dense {x | l x ≠ 0} := by
  obtain ⟨y,hy⟩ := hn
  intro x
  by_cases h : l x = 0
  · have hs : openSegment ℝ x y ⊆ {w | l w ≠ 0} := by
      rintro _ ⟨a,b,ha,hb,hab,rfl⟩
      change l _ ≠ 0
      rw [lin hab,h, mul_zero,zero_add]
      exact mul_ne_zero hb.ne' hy
    exact closure_mono hs (segment_subset_closure_openSegment (left_mem_segment ℝ x y))
  exact subset_closure h

lemma generic {ι : Type*} [Finite ι] (L : ι → V →ᵃ[ℝ] ℝ)
    (hn : ∀ i, ∃ x, L i x ≠ 0) {U : Set V} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ x ∈ U, ∀ i, L i x ≠ 0 := by
  have hd : Dense (⋂ i, {x | L i x ≠ 0}) :=
    dense_iInter_of_isOpen (fun i => isOpen_ne_fun (L i).continuous_of_finiteDimensional continuous_const)
      (fun i => denseNe _ (hn i))
  obtain ⟨x,hx,hx'⟩ := dense_iff_inter_open.mp hd U ho hu
  exact ⟨x,hx,mem_iInter.mp hx'⟩

lemma regular (s : Tet) : body s ⊆ closure (interior (body s)) := by
  have hv : Convex ℝ (body s) := by rw [body,← Affine.Simplex.convexHull_eq_closedInterior]; exact convex_convexHull _ _
  let z := Finset.univ.centroid ℝ (basis s)
  have h : z ∈ interior (body s) := by
    rw [mem_interior_iff_mem_nhds]
    have hp : ∀ᶠ x in 𝓝 z, ∀ i, 0 < c s i x := by
      rw [eventually_all]
      intro i
      refine (cc s i).continuousAt.eventually (lt_mem_nhds ?_)
      rw [show c s i z = _ from (basis s).coord_apply_centroid (Finset.mem_univ i)]
      simp [Idx]
    filter_upwards [hp] with x hx
    exact mem_body.mpr fun i => (hx i).le
  rw [hv.closure_interior_eq_closure_of_nonempty_interior ⟨z,h⟩]
  exact subset_closure

lemma oneZero {T : Set (Set V)} {s : Tet} (hs : body s ∈ T) {x : V} (hx : x ∈ body s)
    (hf : x ∈ frontier (⋃₀ T)) (hg : ∀ i j, i ≠ j → c s i x = 0 → c s j x ≠ 0) :
    ∃ i, c s i x = 0 ∧ (∀ j, j ≠ i → 0 < c s j x) := by
  by_cases hz : ∃ i, c s i x = 0
  · obtain ⟨i,hi⟩ := hz
    exact ⟨i,hi,fun j hj => (mem_body.mp hx j).lt_of_ne (hg _ _ hj.symm hi).symm⟩
  apply False.elim
  apply hf.2
  rw [mem_interior_iff_mem_nhds]
  have he : ∀ᶠ y in 𝓝 x, ∀ i, 0 < c s i y := by
    rw [eventually_all]
    intro i
    exact (cc s i).continuousAt.eventually (lt_mem_nhds ((mem_body.mp hx i).lt_of_ne
      (fun h => hz ⟨i,h.symm⟩)))
  filter_upwards [he] with y hy
  exact mem_sUnion_of_mem (mem_body.mpr fun i => (hy i).le) hs

lemma flip {T : Set (Set V)} {s : Tet} (hs : body s ∈ T)
    {x : V} {i : Idx} (hi : c s i x = 0) (hp : ∀ j, j ≠ i → 0 < c s j x) :
    ∀ᶠ z in 𝓝 x, z ∉ ⋃₀ T → ∀ j, 0 < c s j (AffineMap.lineMap x z (-1 : ℝ)) := by
  let r := fun z : V => AffineMap.lineMap x z (-1 : ℝ)
  have hr : Continuous r := by simp only [r,AffineMap.lineMap_apply_module]; fun_prop
  have hh : ∀ᶠ z in 𝓝 x, ∀ j, j ≠ i → 0 < c s j z ∧ 0 < c s j (r z) := by
    rw [eventually_all]
    intro j
    by_cases h : j = i
    · exact Eventually.of_forall (by simp [h])
    have hr' : 0 < c s j (r x) := by simpa [r] using hp j h
    filter_upwards [(cc s j).continuousAt.eventually (lt_mem_nhds (hp j h)),
      ((cc s j).comp hr).continuousAt.eventually (lt_mem_nhds hr')] with z hz hz'
    exact fun _ => ⟨hz,hz'⟩
  filter_upwards [hh] with z hz
  intro hn j
  by_cases h : j = i
  · subst j
    have hn' : ¬ 0 ≤ c s i z := fun he =>
      hn (mem_sUnion_of_mem (mem_body.mpr fun j => by
        rcases eq_or_ne j i with rfl|h'; exact he; exact (hz _ h').1.le) hs)
    rw [AffineMap.apply_lineMap,hi,AffineMap.lineMap_apply_module]
    simpa using lt_of_not_ge hn'
  exact (hz j h).2
end Ball95287
end

noncomputable section
namespace Ball95287
open OMA.S_mo_95287 Set Function Metric Topology Filter

theorem unionCompact {T : Set (Set V)} (hf : T.Finite) (ht : ∀ D ∈ T, IsTetrahedron D) :
    IsCompact (⋃₀ T) := hf.isCompact_sUnion fun D hD => by
  obtain ⟨s,rfl⟩ := ht D hD
  exact s.isCompact_closedInterior
theorem unionRegular {T : Set (Set V)} (ht : ∀ D ∈ T, IsTetrahedron D) :
    ⋃₀ T ⊆ closure (interior (⋃₀ T)) := by
  rintro x ⟨D,hD,hx⟩
  obtain ⟨s,rfl⟩ := ht D hD
  exact closure_mono (interior_mono (subset_sUnion_of_mem hD)) (regular s hx)

private theorem atMostOne {T : Set (Set V)} (h : Meet T) {s t : Tet}
    (hs : body s ∈ T) (ht : body t ∈ T) {x : V} (hf : x ∈ frontier (⋃₀ T))
    {i j : Idx} (hi : c s i x = 0) (hj : c t j x = 0)
    (hpi : ∀ k, k ≠ i → 0 < c s k x) (hpj : ∀ k, k ≠ j → 0 < c t k x) :
    body s = body t := by
  by_contra hne
  have hcl : x ∈ closure (⋃₀ T)ᶜ := by rw [frontier_eq_closure_inter_closure] at hf; exact hf.2
  obtain ⟨y,⟨h1,h2⟩,hy⟩ := mem_closure_iff_nhds.mp hcl _ ((flip hs hi hpi).and (flip ht hj hpj))
  have h1' := h1 hy
  have h2' := h2 hy
  obtain ⟨n,I,hI,hn,he,_⟩ := shared h hs ht hne (mem_body.mpr (fun k => (h1' k).le))
    (mem_body.mpr (fun k => (h2' k).le))
  have hmem : AffineMap.lineMap x y (-1 : ℝ) ∈ body s ∩ body t :=
    ⟨mem_body.mpr (fun k => (h1' k).le),mem_body.mpr (fun k => (h2' k).le)⟩
  rw [he] at hmem
  have hfull : I = Finset.univ := Finset.eq_univ_of_forall (fun k => by
    by_contra hnon
    exact (h1' k).ne' ((face_mem hI).mp hmem |>.2 k hnon))
  rw [hfull] at hI
  simp [Idx] at hI
  omega

-- 在任意边界点附近连接一般位置的内外两点。线段避开所有棱，故穿过的边界点属于唯一入射的面。
lemma boundaryEq {T : Set (Set V)} (hf : T.Finite) (h : Meet T)
    (ht : ∀ D ∈ T, IsTetrahedron D) (hc : IsClosed (⋃₀ boundaryFaces T)) :
    ⋃₀ boundaryFaces T = frontier (⋃₀ T) := by
  classical
  refine Subset.antisymm (exposed_frontier hf h ht) ?_
  have ht' (D : T) : ∃ s : Tet, (D : Set V) = body s := ht _ D.2
  choose σ hσ using ht'
  have hm (D : T) : body (σ D) ∈ T := hσ D ▸ D.2
  have : Finite T := hf.to_subtype
  have hcl := (unionCompact hf ht).isClosed
  intro x hx
  by_contra hn
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hc.isOpen_compl x hn
  have hx' : x ∈ ⋃₀ T := hcl.closure_eq ▸ hx.1
  have hxo : x ∈ closure (⋃₀ T)ᶜ := by rw [frontier_eq_closure_inter_closure] at hx; exact hx.2
  have hu := mem_closure_iff.mp (unionRegular ht hx') _ isOpen_ball (mem_ball_self hr)
  have hv := mem_closure_iff.mp hxo _ isOpen_ball (mem_ball_self hr)
  obtain ⟨a,ha,ha'⟩ := generic (fun p : T × Idx => c (σ p.1) p.2)
    (fun p => ⟨(σ p.1).points p.2,by simp [cpt]⟩) (isOpen_ball.inter isOpen_interior) hu
  let L := fun p : T × {ij : Idx × Idx // ij.1 ≠ ij.2} =>
    c (σ p.1) p.2.val.1 a • c (σ p.1) p.2.val.2 -
    c (σ p.1) p.2.val.2 a • c (σ p.1) p.2.val.1
  have hL : ∀ p, ∃ x, L p x ≠ 0 := by
    rintro ⟨D,⟨⟨i,j⟩,hij⟩⟩
    refine ⟨(σ D).points j,?_⟩
    change c (σ D) i a * c (σ D) j ((σ D).points j) -
      c (σ D) j a * c (σ D) i ((σ D).points j) ≠ 0
    change i ≠ j at hij
    simpa [cpt,hij] using ha' (D,i)
  obtain ⟨b,hb',hb''⟩ := generic L hL (isOpen_ball.inter hcl.isOpen_compl) hv
  have hseg : (segment ℝ a b ∩ frontier (⋃₀ T)).Nonempty := by
    by_contra hem
    have hsub : segment ℝ a b ⊆ interior (⋃₀ T) ∪ (⋃₀ T)ᶜ := by
      intro z hz
      by_cases hmem : z ∈ ⋃₀ T
      · exact Or.inl ((mem_interior_iff_notMem_frontier hmem).mpr fun h => hem ⟨z,hz,h⟩)
      exact Or.inr hmem
    rcases (convex_segment a b).isPreconnected.subset_or_subset isOpen_interior hcl.isOpen_compl
      (disjoint_left.mpr fun _ hi ho => ho (interior_subset hi)) hsub with h1|h1
    · exact hb'.2 (interior_subset (h1 (right_mem_segment ℝ a b)))
    exact h1 (left_mem_segment ℝ a b) (interior_subset ha.2)
  obtain ⟨w,hw,hw'⟩ := hseg
  have hwball := (convex_ball x r).segment_subset ha.1 hb'.1 hw
  have hg (D : T) (i j : Idx) (hij : i ≠ j) (hi : c (σ D) i w = 0) (hj : c (σ D) j w = 0) : False := by
    obtain ⟨u,v,_,_,huv,rfl⟩ := hw
    have hne := hb'' (D, ⟨(i,j),hij⟩)
    change c (σ D) i a * c (σ D) j b - c (σ D) j a * c (σ D) i b ≠ 0 at hne
    rw [lin huv] at hi hj
    apply hne
    have hnv : v ≠ 0 := by
      intro he
      have h1 : u = 1 := by linarith
      exact ha' (D,i) (by simpa [he,h1] using hi)
    apply mul_left_cancel₀ hnv
    linear_combination c (σ D) i a * hj - c (σ D) j a * hi
  obtain ⟨D,hD,hwd⟩ := (show w ∈ ⋃₀ T from hcl.closure_eq ▸ hw'.1)
  let d : T := ⟨D,hD⟩
  have hwD : w ∈ body (σ d) := (hσ d) ▸ hwd
  obtain ⟨i,hi,hpi⟩ := oneZero (hm d) hwD hw' (hg d)
  apply hb hwball
  refine ⟨facet (σ d) i,⟨body (σ d),⟨hm d,facet_face _ _⟩,?_⟩,hwD,hi⟩
  rintro E ⟨hE,hEF⟩
  let e : T := ⟨E,hE⟩
  have hwE : w ∈ E := face_sub hEF ⟨hwD,hi⟩
  have hwE' : w ∈ body (σ e) := hσ e ▸ hwE
  obtain ⟨j,hj,hpj⟩ := oneZero (hm e) hwE' hw' (hg e)
  exact (hσ e).trans (atMostOne h (hm e) (hm d) hw' hj hi hpj hpi)
end Ball95287
end

noncomputable section
namespace Ball95287
open OMA.S_mo_95287 Set Function Metric Topology Filter Module
open scoped RealInnerProductSpace
abbrev S2 := sphere (0 : V) 1
abbrev S1 := sphere (0 : ℂ) 1

def Surface (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ f : ℂ → X, IsOpenEmbedding f ∧ f 0 = x
lemma full {X : Type*} [TopologicalSpace X] (h : Surface X)
    {f : ℂ → X} (hc : Continuous f) (hi : Injective f) : IsOpenEmbedding f := by
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨hc,hi,?_⟩
  intro U hU
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨e,he,h0⟩ := h (f z)
  let q := he.toOpenPartialHomeomorph e
  let W := U ∩ f ⁻¹' range e
  have hz' : z ∈ W := ⟨hz,0,h0⟩
  have hW : IsOpen W := hU.inter (he.isOpen_range.preimage hc)
  have he' {w} (hw : w ∈ W) : e ((q.symm ∘ f) w) = f w :=
    he.toOpenPartialHomeomorph_right_inv e hw.2
  have hq : IsOpen ((q.symm ∘ f) '' W) := by
    apply plane_open hW
    · exact q.continuousOn_symm.comp hc.continuousOn (fun w hw => by
        rw [show q.target = range e from he.toOpenPartialHomeomorph_target e]
        exact hw.2)
    intro a ha b hb hab
    exact hi ((he' ha).symm.trans ((congrArg e hab).trans (he' hb)))
  apply mem_of_superset ((he.isOpenMap _ hq).mem_nhds
    (show f z ∈ e '' ((q.symm ∘ f) '' W) from ⟨_,⟨z,hz',rfl⟩,he' hz'⟩))
  rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
  exact ⟨w,hw.1,(he' hw).symm⟩

lemma fullProd {X : Type*} [TopologicalSpace X] (h : Surface X)
    {f : ℝ × ℝ → X} (hc : Continuous f) (hi : Injective f) : IsOpenEmbedding f := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  have H := (full h (hc.comp e.continuous) (hi.comp e.injective)).comp e.symm.isOpenEmbedding
  simpa [Function.comp_def] using H

lemma dim2 (u : S2) : finrank ℝ ℂ = finrank ℝ (ℝ ∙ (u : V))ᗮ := by
  let : Fact (finrank ℝ V = 2 + 1) := ⟨by simp [V,Ambient]⟩
  rw [Complex.finrank_real_complex]
  exact (Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere u)).symm

def para (u : S2) := ContinuousLinearEquiv.ofFinrankEq (dim2 u)
def patch (u : S2) (z : ℂ) : S2 :=
  (stereographic (norm_eq_of_mem_sphere (-u))).symm (para (-u) z)
lemma patch_open (u : S2) : IsOpenEmbedding (patch u) :=
  (isOpenEmbedding_stereographic_symm _).comp (para (-u)).toHomeomorph.isOpenEmbedding
lemma patch_zero (u : S2) : patch u 0 = u := by
  unfold patch
  rw [map_zero,← stereographic_neg_apply u]
  exact (stereographic _).left_inv (by
    change u ≠ -u
    exact ne_neg_of_mem_unit_sphere ℝ u)
lemma sphereSurface : Surface S2 := fun u => ⟨_,patch_open u,patch_zero u⟩
lemma ofSphere {X : Type*} [TopologicalSpace X] (e : X ≃ₜ S2) : Surface X :=
  fun x => ⟨_,e.symm.isOpenEmbedding.comp (patch_open (e x)),
    by simp [patch_zero]⟩

open OpenPartialHomeomorph in
def shrink {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) : E → E :=
  univBall (0 : E) r
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open OpenPartialHomeomorph
lemma shrink_open (r : ℝ) : IsOpenEmbedding (shrink (E := E) r) :=
  (univBall (0:E) r).isOpenEmbedding (univBall_source _ _)
lemma shrink_zero (r : ℝ) : shrink r (0:E) = 0 := univBall_apply_zero _ _
lemma shrink_lt {r : ℝ} (hr : 0 < r) (x : E) : ‖shrink r x‖ < r := by
  have hx := (univBall (0:E) r).map_source (show x ∈ _ by simp)
  rwa [univBall_target _ hr,mem_ball,dist_zero_right] at hx
end

lemma radialNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : sphere (0:E) 1) {r : ℝ} (hr : 0 ≤ r) : ‖r • (u:E)‖ = r := by
  rw [norm_smul,norm_eq_of_mem_sphere u,Real.norm_eq_abs,abs_of_nonneg hr,mul_one]
lemma polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (h : v ≠ 0) : ∃ u : sphere (0:E) 1, ‖v‖ • (u:E) = v := by
  let w : ({0}ᶜ : Set E) := ⟨v,h⟩
  refine ⟨(homeomorphUnitSphereProd E w).1,?_⟩
  have he := congrArg Subtype.val
        ((homeomorphUnitSphereProd E).symm_apply_apply w)
  simpa only [homeomorphUnitSphereProd_symm_apply_coe,homeomorphUnitSphereProd_apply_snd_coe] using he
end Ball95287
end

noncomputable section
namespace Ball95287
open OMA.S_mo_95287 Set Function Metric Topology Filter
def Agree (a b : ℝ) := (0 ≤ a ↔ 0 ≤ b) ∧ (a = 0 ↔ b = 0)
lemma Agree.scale (a : ℝ) {b : ℝ} (hb : 0 < b) : Agree (b * a) a := by
  simp [Agree,mul_nonneg_iff_of_pos_left hb,hb.ne']
lemma Agree.rev {a b} (h : Agree a b) : Agree b a := ⟨h.1.symm,h.2.symm⟩
lemma Agree.join {a b c} (h : Agree a b) (h' : Agree b c) : Agree a c :=
  ⟨h.1.trans h'.1,h.2.trans h'.2⟩
lemma stable {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hc : Continuous f) (x : X) :
    ∀ᶠ y in 𝓝 x, f x ≠ 0 → Agree (f y) (f x) := by
  rcases lt_trichotomy (f x) 0 with h|h|h
  · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with y hy
    have hy' : f y < 0 := hy
    simp [Agree,h.not_ge,hy'.not_ge,h.ne,hy'.ne]
  · simp [h]
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with y hy
  have hy' : 0 < f y := hy
  simp [Agree,h.le,hy'.le,h.ne',hy'.ne']

abbrev Form := V →ₗ[ℝ] ℝ
-- 有限个仿射坐标在基点非零时符号局部固定，其余坐标由线性部分控制。
structure Fan (B U : Set V) (x : V) where
  L : Set Form
  finite : L.Finite
  R : ℝ
  pos : 0 < R
  same : ∀ v w : V, ‖v‖ < 2*R → ‖w‖ < 2*R → (∀ l ∈ L, Agree (l v) (l w)) →
    (v+x ∈ B ↔ w+x ∈ B) ∧ (v+x ∈ U ↔ w+x ∈ U)

lemma makeFan {T : Set (Set V)} (hf : T.Finite) (ht : ∀ D ∈ T, IsTetrahedron D)
    (x : V) : Nonempty (Fan (⋃₀ boundaryFaces T) (⋃₀ T) x) := by
  have ht' (D : T) : ∃ s : Tet, (D : Set V) = body s := ht _ D.2
  choose σ hσ using ht'
  let : Finite T := hf.to_subtype
  let f := fun p : T × Idx => c (σ p.1) p.2
  let L := fun p => (f p).linear
  have hev : ∀ᶠ v in 𝓝 (0:V), ∀ p, f p x ≠ 0 → Agree (f p (v+x)) (f p x) := by
    rw [eventually_all]
    intro p
    simpa using stable (f := fun v => f p (v+x))
      ((cc _ _).comp (continuous_id.add continuous_const)) 0
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨range L,finite_range L,r/2,half_pos hr,?_⟩
  intro v w hv hw hl
  rw [two_mul,add_halves] at hv hw
  have hsign (D : T) (i : Idx) : Agree (c (σ D) i (v+x)) (c (σ D) i (w+x)) := by
    let p : T × Idx := (D,i)
    by_cases hp : f p x = 0
    · have he (u : V) : f p (u+x) = L p u := by
        simpa only [vadd_eq_add,hp,add_zero] using (f p).map_vadd x u
      change Agree (f p (v+x)) (f p (w+x))
      rw [he,he]
      exact hl _ (mem_range_self p)
    exact (hb (mem_ball_zero_iff.mpr hv) p hp).join (hb (mem_ball_zero_iff.mpr hw) p hp).rev
  have hd (D : T) : v+x ∈ body (σ D) ↔ w+x ∈ body (σ D) := by
    rw [mem_body,mem_body]
    exact forall_congr' fun i => (hsign D i).1
  constructor
  · simp only [mem_sUnion]
    refine exists_congr fun F => and_congr_right fun hF => ?_
    obtain ⟨D,⟨hD,hFD⟩,_⟩ := hF
    let d : T := ⟨D,hD⟩
    obtain ⟨i,rfl⟩ := face_facet (s := σ d) (by rw [← hσ]; exact hFD)
    exact and_congr (hd d) (hsign d i).2
  simp only [mem_sUnion]
  refine exists_congr fun D => and_congr_right fun hD => ?_
  simpa only [← hσ] using hd ⟨D,hD⟩

variable {B U : Set V} {x : V}
namespace Fan
variable (P : Fan B U x)
def K : Set S2 := {u | P.R • (u:V) + x ∈ B}
theorem rad (u : S2) {t : ℝ} (ht : 0 < t) (ht' : t < 2*P.R) :
    (t • (u:V)+x ∈ B ↔ u ∈ P.K) ∧
    (t • (u:V)+x ∈ U ↔ P.R • (u:V)+x ∈ U) := by
  apply P.same
  · rwa [radialNorm u ht.le]
  · rw [radialNorm u P.pos.le]; linarith [P.pos]
  intro l _
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact (Agree.scale _ ht).join (Agree.scale _ P.pos).rev

lemma patchStable (u : S2) (l : Form) (hl : l u = 0) (z : ℂ) :
    Agree (l (patch u z)) (l (para (-u) z)) := by
  let w := para (-u) z
  change Agree (l (stereoInvFun (norm_eq_of_mem_sphere (-u)) w)) (l (w:V))
  rw [stereoInvFun_apply,map_smul,map_add,map_smul,map_smul]
  change Agree (_ • ((4:ℝ) • l (w:V) + _ • l (-(u:V)))) _
  rw [map_neg,hl,neg_zero,smul_zero,add_zero,smul_eq_mul,smul_eq_mul]
  exact (Agree.scale _ (by positivity)).join (Agree.scale _ (by norm_num))

lemma rays (u : S2) : ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, ‖z‖ < ε → ∀ t : ℝ,
    0 < t → ‖t • z‖ < ε → patch u z ∈ P.K → patch u (t • z) ∈ P.K := by
  have he : ∀ᶠ z in 𝓝 (0:ℂ), ∀ l ∈ P.L, l u ≠ 0 → Agree (l (patch u z)) (l u) := by
    rw [eventually_all_finite P.finite]
    intro l _
    simpa only [patch_zero] using stable (f := fun z => l (patch u z))
      (l.continuous_of_finiteDimensional.comp
        (continuous_subtype_val.comp (patch_open u).continuous)) 0
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨ε,hε,?_⟩
  intro z hz t ht hw hk
  apply (P.same (P.R • (patch u z : V)) (P.R • (patch u (t • z) : V))
    (by rw [radialNorm _ P.pos.le]; linarith [P.pos])
    (by rw [radialNorm _ P.pos.le]; linarith [P.pos]) ?_).1.mp hk
  intro l hl
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  refine (Agree.scale _ P.pos).join (Agree.join ?_ (Agree.scale _ P.pos).rev)
  by_cases hu : l u = 0
  · refine (patchStable u l hu z).join (Agree.join ?_ (patchStable u l hu (t • z)).rev)
    rw [map_smul,Submodule.coe_smul_of_tower,map_smul,smul_eq_mul]
    exact (Agree.scale _ ht).rev
  exact (h (mem_ball_zero_iff.mpr hz) l hl hu).join (h (mem_ball_zero_iff.mpr hw) l hl hu).rev
end Fan
end Ball95287
end

noncomputable section
namespace Ball95287
open OMA.S_mo_95287 Set Function Metric Topology Filter
open scoped RealInnerProductSpace
lemma intoChart {X : Type*} [TopologicalSpace X] [Nonempty X] {B : Set V} (hs : Surface B)
    {g : X → V} (hg : IsOpenEmbedding g) {W : Set X} (hw : IsOpen W)
    {a : X} (ha : a ∈ W) (hb : g a ∈ B) :
    ∃ f : ℂ → X, Continuous f ∧ Injective f ∧ f 0 = a ∧ ∀ z, f z ∈ W ∧ g (f z) ∈ B := by
  obtain ⟨e,he,he0⟩ := hs ⟨g a,hb⟩
  let E : ℂ → V := Subtype.val ∘ e
  have E0 : E 0 = g a := congrArg Subtype.val he0
  have cE : Continuous E := continuous_subtype_val.comp he.continuous
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp ((hg.isOpenMap W hw).preimage cE) 0 ⟨a,ha,E0.symm⟩
  let F := E ∘ shrink r
  have hF (z : ℂ) : F z ∈ g '' W := hr' (mem_ball_zero_iff.mpr (shrink_lt hr z))
  let q := hg.toOpenPartialHomeomorph g
  have hin (z : ℂ) : g (q.symm (F z)) = F z :=
    hg.toOpenPartialHomeomorph_right_inv g (image_subset_range _ _ (hF z))
  refine ⟨q.symm ∘ F,?_,?_,hg.injective ((hin 0).trans ?_),?_⟩
  · refine q.continuousOn_symm.comp_continuous (cE.comp (shrink_open r).continuous) ?_
    intro z
    rw [show q.target = range g from hg.toOpenPartialHomeomorph_target g]
    exact image_subset_range _ _ (hF z)
  · intro z w h
    exact (shrink_open r).injective (he.injective (Subtype.ext
      ((hin z).symm.trans ((congrArg g h).trans (hin w)))))
  · simp [F,shrink_zero,E0]
  intro z
  rw [comp_apply,hin]
  obtain ⟨w,hw',he'⟩ := hF z
  exact ⟨hg.injective ((hin z).trans he'.symm) ▸ hw',(e (shrink r z)).2⟩

lemma foldImpossible {f : ℂ → ℝ × ℝ} (hc : Continuous f) (hi : Injective f)
    (hp : ∀ z, 0 ≤ (f z).1) (hz : (f 0).1 = 0) : False := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  have h : IsOpen (range f) := by
    have hh := plane_open isOpen_univ (e.symm.continuous.comp hc).continuousOn
      (e.symm.injective.comp hi).injOn
    rw [image_univ] at hh
    simpa [← range_comp,comp_def] using e.isOpenMap _ hh
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp h (f 0) (mem_range_self _)
  obtain ⟨z,hz'⟩ := hb (show (-r/2,(f 0).2) ∈ ball (f 0) r by
    rw [mem_ball,Prod.dist_eq,Real.dist_eq,hz,sub_zero,abs_of_neg (by linarith),dist_self]
    exact max_lt (by linarith) hr)
  have := hp z
  rw [hz'] at this
  dsimp at this
  linarith

namespace Fan
variable {B U : Set V} {x : V} (P : Fan B U x)
abbrev Pos := Ioi (0 : ℝ)
def box (u : S2) (w : ℂ × Pos) : V := (w.2:ℝ) • (patch u w.1 : V) + x
lemma box_open (u : S2) : IsOpenEmbedding (box (x := x) u) := by
  have h := (show IsOpen ({0}ᶜ : Set V) from isOpen_compl_singleton).isOpenEmbedding_subtypeVal
  exact (Homeomorph.addRight x).isOpenEmbedding.comp (h.comp
    ((homeomorphUnitSphereProd V).symm.isOpenEmbedding.comp
      ((patch_open u).prodMap (Homeomorph.refl Pos).isOpenEmbedding)))
-- 若小邻域内的方向由其到原点的距离唯一确定，取该距离及径向参数就得到到闭半平面的单射。
lemma twoRays (hs : Surface B) {u : S2} (hu : u ∈ P.K) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℂ, ‖a‖ < ε ∧ ‖b‖ < ε ∧ patch u a ∈ P.K ∧ patch u b ∈ P.K ∧
    ‖a‖ = ‖b‖ ∧ a ≠ b := by
  by_contra hn
  let W : Set (ℂ × Pos) := ball (0:ℂ) ε ×ˢ {t : Pos | (t:ℝ) < 2*P.R}
  have hW : IsOpen W := isOpen_ball.prod (isOpen_lt continuous_subtype_val continuous_const)
  let p : ℂ × Pos := (0,⟨P.R,P.pos⟩)
  have hp : p ∈ W := ⟨mem_ball_self hε,show P.R < 2*P.R by linarith [P.pos]⟩
  have hb : box (x := x) u p ∈ B := by simpa [box,p,patch_zero] using
    (show P.R • (u:V) + x ∈ B from hu)
  obtain ⟨f,hc,hi,h0,hf⟩ := intoChart hs (box_open u) hW hp hb
  have hk (z) : patch u (f z).1 ∈ P.K :=
    (P.rad _ (f z).2.2 (hf z).1.2).1.mp (hf z).2
  apply foldImpossible (f := fun z => (‖(f z).1‖,((f z).2:ℝ))) (by fun_prop) ?_
    (fun z => norm_nonneg _) (by simp [h0,p])
  intro z w h
  apply hi
  refine Prod.ext ?_ (Subtype.ext (congrArg Prod.snd h))
  by_contra ne
  exact hn ⟨_,_,mem_ball_zero_iff.mp (hf z).1.1,mem_ball_zero_iff.mp (hf w).1.1,
    hk z,hk w,congrArg Prod.fst h,ne⟩
end Fan
end Ball95287
end

noncomputable section
namespace Ball95287
open OMA.S_mo_95287 Set Function Metric Topology Filter Module
open scoped RealInnerProductSpace
def ray (a b : ℂ) (s : ℝ) := if 0 ≤ s then s • a else (-s) • b
lemma bend {a b : ℂ} (he : ‖a‖ = ‖b‖) (hab : a ≠ b) :
    ∃ g : ℝ × ℝ → ℂ, IsOpenEmbedding g ∧ ∀ s, g (s,0) = ray a b s := by
  have hdim : Fact (finrank ℝ ℂ = 1+1) := ⟨Complex.finrank_real_complex⟩
  have hr : finrank ℝ (ℝ ∙ (a-b))ᗮ = 1 :=
    Submodule.finrank_orthogonal_span_singleton (sub_ne_zero.mpr hab)
  have : Nontrivial (ℝ ∙ (a-b))ᗮ := Module.nontrivial_of_finrank_pos (by rw [hr];norm_num : 0 < finrank ℝ (ℝ ∙ (a-b))ᗮ)
  obtain ⟨n,hn⟩ := exists_ne (0 : (ℝ ∙ (a-b))ᗮ)
  have hn0 : (n:ℂ) ≠ 0 := fun h => hn (Subtype.ext h)
  have hn' : ⟪a-b,(n:ℂ)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp n.2
  have heq : ⟪a-b,b⟫ = -⟪a-b,a⟫ := by
    rw [inner_sub_left,inner_sub_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      real_inner_comm a b,he]
    ring
  have hp : ⟪a-b,a⟫ ≠ 0 := by
    have h := real_inner_self_pos.mpr (sub_ne_zero.mpr hab)
    rw [inner_sub_right,heq] at h
    linarith
  let g := fun w : ℝ × ℝ => ray a b w.1 + w.2 • (n:ℂ)
  have hlin (w : ℝ × ℝ) : ⟪a-b,g w⟫ = w.1 * ⟪a-b,a⟫ := by
    rw [show g w = _ from rfl,inner_add_right,real_inner_smul_right,hn',mul_zero,add_zero]
    unfold ray
    split
    · rw [real_inner_smul_right]
    rw [real_inner_smul_right,heq,neg_mul_neg]
  refine ⟨g,fullProd (X := ℂ) (fun z => ⟨_,(Homeomorph.addRight z).isOpenEmbedding,zero_add z⟩) ?_ ?_,
    fun s => by simp [g]⟩
  · apply Continuous.add _ (continuous_snd.smul continuous_const)
    exact continuous_if_le continuous_const continuous_fst
      (continuous_fst.smul continuous_const).continuousOn
      (continuous_fst.neg.smul continuous_const).continuousOn (by intro w hw; simp [← hw])
  intro w z h
  have hw : w.1 = z.1 := mul_right_cancel₀ hp (by rw [← hlin,← hlin,h])
  refine Prod.ext hw ?_
  dsimp [g] at h
  rw [hw] at h
  exact smul_left_injective ℝ hn0 (add_left_cancel h)

namespace Fan
variable {B U : Set V} {x : V} (P : Fan B U x)
def level (s : ℝ) := P.R + shrink P.R s
lemma level_range (s : ℝ) : 0 < P.level s ∧ P.level s < 2*P.R := by
  have h := shrink_lt P.pos s
  rw [Real.norm_eq_abs,abs_lt] at h
  unfold level
  constructor <;> linarith
lemma level_zero : P.level 0 = P.R := by simp [level,shrink_zero]
def sectionMap (u : P.K) : B := ⟨P.R • (u.val:V) + x,u.2⟩
lemma sectionC : Continuous P.sectionMap := by
  unfold sectionMap
  fun_prop
-- 沿径向扩张简单弧。二维区域不变性给出开带，取定半径的截面便得到开弧。
lemma inflate (hs : Surface B) {a : ℝ → P.K} (hc : Continuous a) (hi : Injective a) :
    IsOpenEmbedding a := by
  let f : ℝ × ℝ → B := fun w =>
    ⟨P.level w.2 • ((a w.1).val:V) + x,
     (P.rad _ (P.level_range _).1 (P.level_range _).2).1.mpr (a w.1).2⟩
  have hl : Continuous P.level := continuous_const.add (shrink_open _).continuous
  have hf : IsOpenEmbedding f := by
    apply fullProd hs
    · exact (((hl.comp continuous_snd).smul (continuous_subtype_val.comp
        (continuous_subtype_val.comp (hc.comp continuous_fst)))).add continuous_const).subtype_mk _
    intro w z h
    have h' : P.level w.2 • ((a w.1).val:V) = P.level z.2 • ((a z.1).val:V) :=
      add_right_cancel (congrArg Subtype.val h)
    have h2 := congrArg norm h'
    rw [radialNorm _ (P.level_range _).1.le,radialNorm _ (P.level_range _).1.le] at h2
    rw [h2] at h'
    exact Prod.ext (hi (Subtype.ext (Subtype.ext (smul_right_injective _ (P.level_range _).1.ne' h'))))
      ((shrink_open P.R).injective (add_left_cancel h2))
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨hc,hi,?_⟩
  intro W hW
  have he : a '' W = P.sectionMap ⁻¹' (f '' (W ×ˢ univ)) := by
    ext u
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨(s,0),⟨hs,trivial⟩,Subtype.ext (by simp [f,sectionMap,level_zero])⟩
    rintro ⟨w,hw,he⟩
    have h' : P.level w.2 • ((a w.1).val:V) = P.R • (u.val:V) :=
      add_right_cancel (congrArg Subtype.val he)
    have h2 := congrArg norm h'
    rw [radialNorm _ (P.level_range _).1.le,radialNorm _ P.pos.le] at h2
    rw [h2] at h'
    exact ⟨w.1,hw.1,Subtype.ext (Subtype.ext (smul_right_injective _ P.pos.ne' h'))⟩
  rw [he]
  exact (hf.isOpenMap _ (hW.prod isOpen_univ)).preimage P.sectionC

lemma localArc (hs : Surface B) (u : P.K) :
    ∃ a : ℝ → P.K, IsOpenEmbedding a ∧ a 0 = u ∧
    ∃ d : ℝ × ℝ → S2, IsOpenEmbedding d ∧ ∀ s, d (s,0) = (a s).val := by
  obtain ⟨ε,hε,h⟩ := P.rays u
  obtain ⟨v,w,hv,hw,hv',hw',he,hn⟩ := P.twoRays hs u.2 hε
  obtain ⟨g,hg,hg'⟩ := bend he hn
  let d := patch u ∘ g ∘ Prod.map (shrink 1) (id : ℝ → ℝ)
  have hd : IsOpenEmbedding d := (patch_open u).comp (hg.comp
    ((shrink_open _).prodMap (Homeomorph.refl ℝ).isOpenEmbedding))
  have hd' (s : ℝ) : d (s,0) = patch u (ray v w (shrink 1 s)) := by simp [d,hg']
  have hk (s : ℝ) : d (s,0) ∈ P.K := by
    rw [hd',ray]
    have h1 := shrink_lt (show (0:ℝ) < 1 by norm_num) s
    rcases lt_trichotomy 0 (shrink 1 s) with hp|hp|hp
    · rw [if_pos hp.le]
      apply h v hv _ hp _ hv'
      rw [norm_smul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1.le) hv
    · simp [← hp,patch_zero]
    rw [if_neg hp.not_ge]
    apply h w hw _ (neg_pos.mpr hp) _ hw'
    rw [norm_smul,norm_neg]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1.le) hw
  let a := fun s => (⟨d (s,0),hk s⟩ : P.K)
  refine ⟨a,P.inflate hs ?_ ?_,Subtype.ext ?_,d,hd,fun _ => rfl⟩
  · exact (hd.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  · intro s t he'
    exact congrArg Prod.fst (hd.injective (congrArg Subtype.val he'))
  change d (0,0) = u.val
  simp [hd',ray,shrink_zero,patch_zero]
end Fan
end Ball95287
end

noncomputable section
namespace Ball95287
open OMA.S_mo_95287 Set Function Metric Topology Filter Module TauCeti
open scoped RealInnerProductSpace
lemma fromPatch {X Y M : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
    {σ : X → M} {x : X} {a : Y → X} (ha : IsOpenEmbedding a) {y : Y} (he : a y = x)
    {d : Y × ℝ → M} (hd : IsOpenEmbedding d) (hz : ∀ z, d (z,0) = σ (a z)) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ IsBicollared (σ ∘ ((↑) : W → X)) := by
  let e := ha.isEmbedding.toHomeomorph
  refine ⟨range a,ha.isOpen_range,⟨y,he⟩,
    _,⟨hd.comp (e.symm.isOpenEmbedding.prodMap (Homeomorph.refl ℝ).isOpenEmbedding),?_⟩⟩
  intro z
  change d (e.symm z,0) = σ z.val
  rw [hz]
  exact congrArg σ (congrArg Subtype.val (e.apply_symm_apply z))

namespace Fan
variable {B U : Set V} {x : V} (P : Fan B U x)
-- 闭曲线的锥是边界中的开圆盘。圆盘含锥顶，所以截面的每一条射线都与圆盘相交。
lemma coneOnto (hs : Surface B) (hx : x ∈ B) {γ : S1 → P.K} (hc : Continuous γ)
    (hi : Injective γ) : Surjective γ := by
  let f : S1 → V := fun u => ((γ u).val : V)
  have hn (u) : ‖f u‖ = 1 := norm_eq_of_mem_sphere (γ u).val
  have hi' : Injective f := Subtype.val_injective.comp (Subtype.val_injective.comp hi)
  have hcone : Continuous (sphereCone f) :=
    continuous_sphereCone (continuous_subtype_val.comp (continuous_subtype_val.comp hc))
      (fun u => (hn u).le)
  have inj : Injective (sphereCone f) := by
    intro z w h
    have he := congrArg norm h
    rw [norm_sphereCone hn,norm_sphereCone hn] at he
    by_cases hz : z = 0
    · simpa [hz,eq_comm] using he
    have hw : w ≠ 0 := norm_ne_zero_iff.mp (he ▸ norm_ne_zero_iff.mpr hz)
    obtain ⟨u,hu⟩ := polar hz
    obtain ⟨v,hv⟩ := polar hw
    have hu' : sphereCone f z = ‖z‖ • f u := by
      exact (congrArg (sphereCone f) hu).symm.trans (sphereCone_smul_coe (norm_nonneg _) _)
    have hv' : sphereCone f w = ‖w‖ • f v := by
      exact (congrArg (sphereCone f) hv).symm.trans (sphereCone_smul_coe (norm_nonneg _) _)
    rw [hu',hv',← he] at h
    have huv := hi' (smul_right_injective _ (norm_ne_zero_iff.mpr hz) h)
    rw [he,huv] at hu
    exact hu.symm.trans hv
  have hmem (z : ℂ) (hz : ‖z‖ < P.R) : sphereCone f z + x ∈ B := by
    by_cases h : z = 0
    · simpa [h] using hx
    obtain ⟨u,hu⟩ := polar h
    have he := (congrArg (sphereCone f) hu).symm.trans (sphereCone_smul_coe (norm_nonneg _) _)
    rw [he]
    exact (P.rad _ (norm_pos_iff.mpr h) (by linarith [P.pos])).1.mpr (γ u).2
  let F : ℂ → B := fun z => ⟨_,hmem (shrink P.R z) (shrink_lt P.pos z)⟩
  have ho : IsOpenEmbedding F := full hs
    (((hcone.comp (shrink_open _).continuous).add continuous_const).subtype_mk _)
    (fun _ _ h => (shrink_open _).injective (inj (add_right_cancel (congrArg Subtype.val h))))
  obtain ⟨O,hO,hOF⟩ := isOpen_induced_iff.mp ho.isOpen_range
  have hxo : x ∈ O := by
    have h : (F 0).val ∈ O := (show F 0 ∈ Subtype.val ⁻¹' O by rw [hOF];exact mem_range_self _)
    simpa [F,shrink_zero] using h
  intro u
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp hO x hxo
  let t := min P.R (δ/2)
  have ht : 0 < t := lt_min P.pos (half_pos hδ)
  have ht' : t < 2*P.R := (min_le_left _ _).trans_lt (by linarith [P.pos])
  have hy := (P.rad _ ht ht').1.mpr u.2
  have hy' : t • (u.val:V) + x ∈ O := by
    apply hb
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right,radialNorm _ ht.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  obtain ⟨w,hw⟩ := (show (⟨_,hy⟩ : B) ∈ range F by rw [← hOF];exact hy')
  have he : sphereCone f (shrink P.R w) = t • (u.val:V) :=
    add_right_cancel (congrArg Subtype.val hw)
  have hnorm := congrArg norm he
  rw [norm_sphereCone hn,radialNorm _ ht.le] at hnorm
  obtain ⟨v,hv⟩ := polar (norm_pos_iff.mp (hnorm.symm ▸ ht))
  have he' := (congrArg (sphereCone f) hv).symm.trans (sphereCone_smul_coe (norm_nonneg _) _)
  rw [he',hnorm] at he
  exact ⟨v,Subtype.ext (Subtype.ext (smul_right_injective _ ht.ne' he))⟩

lemma circle (hs : Surface B) (hx : x ∈ B) (hb : IsClosed B) (hne : P.K.Nonempty) :
    ∃ _e : S1 ≃ₜ P.K, IsLocallyBicollared ((↑) : P.K → S2) := by
  have : Nonempty P.K := hne.to_subtype
  have hk : IsClosed P.K := hb.preimage
    (show Continuous (fun u : S2 => P.R • (u:V) + x) by fun_prop)
  have : CompactSpace P.K := isCompact_iff_compactSpace.mp hk.isCompact
  have harc (u : P.K) : ∃ a : ℝ → P.K, IsOpenEmbedding a ∧ a 0 = u := by
    obtain ⟨a,ha,h0,_⟩ := P.localArc hs u
    exact ⟨a,ha,h0⟩
  obtain ⟨γ,hc,hi⟩ := circleIn harc
  have hc' : Continuous (γ : S1 → P.K) := hc
  refine ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (γ : S1 → P.K) ⟨hi,P.coneOnto hs hx hc' hi⟩) hc',?_⟩
  intro u
  obtain ⟨a,ha,h0,d,hd,hz⟩ := P.localArc hs u
  exact fromPatch ha h0 hd hz
end Fan
end Ball95287
end

noncomputable section
namespace Ball95287
open OMA.S_mo_95287 Set Function Metric Topology Filter Module TauCeti
open scoped RealInnerProductSpace
lemma preSphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h : 1 < finrank ℝ E) : PreconnectedSpace (sphere (0:E) 1) :=
  Subtype.preconnectedSpace (isPreconnected_sphere (by rw [← finrank_eq_rank];exact_mod_cast h) _ _)

lemma cross (p : S2) :
    ∃ e : (ℝ ∙ (p:V))ᗮ × ℝ ≃ₜ V, ∀ y, e (y,0) = (y:V) := by
  let K := ℝ ∙ (p:V)
  let f : ℝ ≃L[ℝ] K := ContinuousLinearEquiv.ofFinrankEq
    (by rw [Module.finrank_self,finrank_span_singleton (ne_zero_of_mem_unit_sphere p)])
  let e := (Kᗮ.prodEquivOfIsCompl K K.isCompl_orthogonal.symm).toContinuousLinearEquiv
  refine ⟨((Homeomorph.refl _).prodCongr f.toHomeomorph).trans e.toHomeomorph,fun y => ?_⟩
  change (y:V) + (f 0 : V) = _
  simp

namespace Fan
variable {B U : Set V} {x : V} (P : Fan B U x)
def pt (u : S2) := P.R • (u:V) + x
lemma hit {A : Set V} (hc : x ∈ closure A) (hx : x ∉ A) :
    ∃ u : S2, ∃ y ∈ A, (P.pt u ∈ B ↔ y ∈ B) ∧ (P.pt u ∈ U ↔ y ∈ U) := by
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hc _ isOpen_ball (mem_ball_self P.pos)
  have hn : y-x ≠ 0 := sub_ne_zero.mpr (fun h => hx (h ▸ hy'))
  obtain ⟨u,hu⟩ := polar hn
  have h := P.rad u (norm_pos_iff.mpr hn) (by
    rw [mem_ball,dist_eq_norm] at hy
    linarith [P.pos])
  rw [hu,sub_add_cancel] at h
  exact ⟨u,y,hy',h.1.symm,h.2.symm⟩

-- 把与内部和外部对应的方向分别作为截面的两侧。
lemma flat (hs : Surface B) (hu : IsClosed U) (hr : U ⊆ closure (interior U))
    (hb : B = frontier U) (hx : x ∈ B) :
    ∃ (p : S2) (H : S2 ≃ₜ S2), ∀ u, ⟪(H u : V),(p:V)⟫ = 0 ↔ u ∈ P.K := by
  have : PreconnectedSpace S2 := preSphere (by simp [V,Ambient])
  have : PreconnectedSpace S1 := preSphere (by rw [Complex.finrank_real_complex];norm_num)
  have : Nonempty S1 := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  let : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have : LocallyConnectedSpace S1 :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) S1
  let A := P.pt ⁻¹' interior U
  let D := P.pt ⁻¹' Uᶜ
  have hpt : Continuous P.pt := by unfold pt; fun_prop
  have ha : IsOpen A := isOpen_interior.preimage hpt
  have hd : IsOpen D := hu.isOpen_compl.preimage hpt
  have hdis : Disjoint A D := disjoint_left.mpr fun _ hi ho => ho (interior_subset hi)
  have hkm (u) : u ∈ P.K ↔ P.pt u ∈ U ∧ P.pt u ∉ interior U := by
    exact Set.ext_iff.mp (hb.trans hu.frontier_eq) (P.pt u)
  have hc : P.Kᶜ = A ∪ D := by
    ext u
    change (u ∉ P.K) ↔ P.pt u ∈ interior U ∨ P.pt u ∉ U
    rw [hkm]; tauto
  have hfx : x ∈ frontier U := hb ▸ hx
  have hxu := hu.frontier_subset hfx
  have na : A.Nonempty := by
    obtain ⟨u,y,hy,h1,h2⟩ := P.hit (hr hxu) hfx.2
    refine ⟨u,(mem_interior_iff_notMem_frontier (h2.mpr (interior_subset hy))).mpr ?_⟩
    rw [← hb,h1,hb]
    exact fun h => h.2 hy
  have nd : D.Nonempty := by
    rw [frontier_eq_closure_inter_closure] at hfx
    obtain ⟨u,y,hy,_,h2⟩ := P.hit hfx.2 (notMem_compl_iff.mpr hxu)
    exact ⟨u,fun h => hy (h2.mp h)⟩
  have nk : P.K.Nonempty := by
    by_contra hn
    have hu' : (univ : Set S2) ⊆ A ∪ D := by rw [← hc];exact fun u _ h => hn ⟨u,h⟩
    obtain ⟨a,h1⟩ := na
    obtain ⟨d,h2⟩ := nd
    rcases isPreconnected_univ.subset_or_subset ha hd hdis hu' with h|h
    · exact disjoint_left.mp hdis (h (mem_univ d)) h2
    exact disjoint_left.mp hdis h1 (h (mem_univ a))
  obtain ⟨e,he⟩ := P.circle hs hx (hb.symm ▸ isClosed_frontier) nk
  let σ : S1 → S2 := Subtype.val ∘ e
  have hrange : range σ = P.K := by rw [show σ = _ from rfl,e.surjective.range_comp,Subtype.range_val]
  obtain ⟨p,hp⟩ := nk
  obtain ⟨H,hH⟩ := straighten p (dim2 p) (he.comp_homeomorph e)
    (Subtype.val_injective.comp e.injective) ha hd hdis (hrange.symm ▸ hc) na nd
  exact ⟨p,H,fun u => (hH u).1.trans (Set.ext_iff.mp hrange u)⟩

lemma collar (hs : Surface B) (hu : IsClosed U) (hr : U ⊆ closure (interior U))
    (hb : B = frontier U) (hx : x ∈ B) (P : Fan B U x) :
    ∃ W : Set B, IsOpen W ∧ (⟨x,hx⟩ : B) ∈ W ∧
      IsBicollared (((↑) : B → V) ∘ ((↑) : W → B)) := by
  obtain ⟨p,H,hH⟩ := P.flat hs hu hr hb hx
  obtain ⟨e,he⟩ := cross p
  let q := shrink P.R ∘ para p
  have hq : IsOpenEmbedding q := (shrink_open _).comp (para p).toHomeomorph.isOpenEmbedding
  let d : ℂ × ℝ → V := (Homeomorph.addRight x) ∘ H.symm.radialExtension ∘ e ∘ Prod.map q id
  have hd : IsOpenEmbedding d := (Homeomorph.addRight x).isOpenEmbedding.comp
    (H.symm.radialExtension.isOpenEmbedding.comp (e.isOpenEmbedding.comp
      (hq.prodMap (Homeomorph.refl ℝ).isOpenEmbedding)))
  have hd' (z : ℂ) : d (z,0) = H.symm.radialExtension (q z : V) + x := by
    change H.symm.radialExtension (e (q z,0)) + x = _
    rw [he]
  have hmem (z : ℂ) : d (z,0) ∈ B := by
    rw [hd']
    let v : V := q z
    have hv : ‖v‖ < P.R := shrink_lt P.pos (para p z)
    by_cases hz : v = 0
    · change H.symm.radialExtension v + x ∈ B
      simpa [hz] using hx
    obtain ⟨u,hu'⟩ := polar hz
    have heq : ⟪v,(p:V)⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (q z).2
    rw [← hu',real_inner_smul_left] at heq
    have hm : H.symm u ∈ P.K := by
      apply (hH _).mp
      rw [H.apply_symm_apply]
      exact (mul_eq_zero.mp heq).resolve_left (norm_ne_zero_iff.mpr hz)
    have hh := (P.rad _ (norm_pos_iff.mpr hz) (by linarith [P.pos])).1.mpr hm
    change H.symm.radialExtension v + x ∈ B
    rwa [← hu',Homeomorph.radialExtension_smul _ u (norm_nonneg _)]
  let a : ℂ → B := fun z => ⟨_,hmem z⟩
  have ha : IsOpenEmbedding a := full hs
    ((hd.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _)
    (fun _ _ he => congrArg Prod.fst (hd.injective (congrArg Subtype.val he)))
  refine fromPatch ha (y := 0) (Subtype.ext ?_) hd (fun _ => rfl)
  change d (0,0) = x
  simp [hd',q,shrink_zero]
end Fan
end Ball95287
end

noncomputable section
namespace Ball95287
open OMA.S_mo_95287 Set Function Metric Topology Filter Module TauCeti
open scoped RealInnerProductSpace
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev S3 := sphere (0:E4) 1

-- 将闭并集嵌入三维球面，利用无穷远点标记外侧。
lemma ballOfCollar {U B : Set V} (hU : IsCompact U) (hreg : U ⊆ closure (interior U))
    (hb : B = frontier U) (e : B ≃ₜ S2) (hl : IsLocallyBicollared ((↑) : B → V)) :
    Nonempty (U ≃ₜ closedBall (0:V) 1) := by
  let : Fact (finrank ℝ E4 = 3+1) := ⟨by simp [E4]⟩
  let : Fact (finrank ℝ V = 2+1) := ⟨by simp [V,Ambient]⟩
  have : PreconnectedSpace S2 := preSphere (by simp [V,Ambient])
  have : PreconnectedSpace S3 := preSphere (by simp [E4])
  have : LocallyConnectedSpace S2 :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S2
  have : Nonempty S2 := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  obtain ⟨p⟩ : Nonempty S3 := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  have he : finrank ℝ V = finrank ℝ (ℝ ∙ (p:E4))ᗮ := by
    rw [Submodule.finrank_orthogonal_span_singleton (n := 3) (ne_zero_of_mem_unit_sphere p)]
    simp [V,Ambient]
  let j : V → S3 := (stereographic' 3 p).symm
  have hj : IsOpenEmbedding j := (stereographic' 3 p).symm.isOpenEmbedding (by simp)
  let σ := j ∘ ((↑) : B → V) ∘ e.symm
  have hs : IsLocallyBicollared σ := (hl.comp_homeomorph e.symm).isOpenEmbedding_comp hj
  have hi : Injective σ := hj.injective.comp (Subtype.val_injective.comp e.symm.injective)
  have hr : range σ = j '' B := by
    rw [show σ = j ∘ ((↑) : B → V) ∘ e.symm from rfl,range_comp,
      e.symm.surjective.range_comp,Subtype.range_val]
  let A := j '' interior U
  let D := (j '' U)ᶜ
  have ha : IsOpen A := hj.isOpenMap _ isOpen_interior
  have hd : IsOpen D := (hU.image hj.continuous).isClosed.isOpen_compl
  have hdis : Disjoint A D := disjoint_left.mpr fun _ h h' => h' (image_mono interior_subset h)
  have hcov : j '' U = A ∪ range σ := by
    unfold A
    rw [hr,hb,hU.isClosed.frontier_eq,← image_union,union_sdiff_self,
      union_eq_self_of_subset_left interior_subset]
  have hds : Disjoint A (range σ) := by
    rw [hr,hb,hU.isClosed.frontier_eq]
    apply disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩ ⟨z,hz,heq⟩
    exact hz.2 ((hj.injective heq).symm ▸ hy)
  have hc : (range σ)ᶜ = A ∪ D := by
    ext z
    change z ∉ range σ ↔ z ∈ A ∨ z ∉ j '' U
    rw [hcov,mem_union]
    have h : z ∈ A → z ∉ range σ := fun hz => disjoint_left.mp hds hz
    tauto
  have na : A.Nonempty := by
    obtain ⟨u⟩ := ‹Nonempty S2›
    have hx : (e.symm u).val ∈ frontier U := hb ▸ (e.symm u).2
    exact (closure_nonempty_iff.mp ⟨_,hreg (hU.isClosed.frontier_subset hx)⟩).image j
  have nd : D.Nonempty := by
    refine ⟨p,?_⟩
    rintro ⟨v,_,hv⟩
    have hp := (stereographic' 3 p).map_target (show v ∈ _ by simp)
    rw [stereographic'_source] at hp
    exact hp hv
  obtain ⟨H,hH⟩ := straighten p he hs hi ha hd hdis hc na nd
  have hhem : H '' (j '' U) = {z : S3 | 0 ≤ ⟪(z:E4),(p:E4)⟫} := by
    ext z
    obtain ⟨u,rfl⟩ := H.surjective z
    rw [H.injective.mem_set_image,hcov,mem_union,mem_ofPred,le_iff_lt_or_eq,
      (hH _).2,eq_comm,(hH _).1]
  exact ⟨(hj.isEmbedding.homeomorphImage U).trans ((H.image _).trans
    ((Homeomorph.setCongr hhem).trans ((hemisphereHomeomorph p).trans
      (closedBallHomeomorphOfFinrankEq he.symm))))⟩

end Ball95287
open Ball95287 OMA.S_mo_95287 Set Topology Metric

theorem OMA.solution : type_of% @OMA.S_mo_95287.main := by
  intro S hf ht hm _ T hT hB
  obtain ⟨e⟩ := hB
  have hfin := hf.subset hT
  have htet : ∀ D ∈ T, IsTetrahedron D := fun D h => ht D (hT h)
  have hc : IsClosed (⋃₀ boundaryFaces T) := by
    have : CompactSpace (⋃₀ boundaryFaces T : Set V) := e.symm.compactSpace
    exact (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  have hb := boundaryEq hfin (hm.mono hT) htet hc
  have hu := unionCompact hfin htet
  have hr := unionRegular htet
  apply ballOfCollar hu hr hb e
  intro x
  obtain ⟨P⟩ := makeFan hfin htet x.val
  exact P.collar (ofSphere e) hu.isClosed hr hb x.2
end

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
