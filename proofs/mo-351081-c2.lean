import OMAStatements.S_mo_351081_c2
open Bundle Set Filter Topology ContinuousLinearMap
open scoped Manifold ContDiff
namespace OMA.P_mo_351081_c2
universe u v w

theorem geninv {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (A : V →L[ℝ] W) : ∃ s : W →L[ℝ] V, ∀ v, A (s (A v)) = A v := by
  obtain ⟨r, hr⟩ := (A : V →ₗ[ℝ] W).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨s, hs⟩ := LinearMap.exists_extend r
  refine ⟨LinearMap.toContinuousLinearMap s, fun v => ?_⟩
  have h1 : s (A v) = r ((A : V →ₗ[ℝ] W).rangeRestrict v) := by rw [← hs]; rfl
  have h2 := LinearMap.congr_fun hr ((A : V →ₗ[ℝ] W).rangeRestrict v)
  have h3 := congrArg Subtype.val h2
  simpa [h1] using h3

section loc
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} {X : Type*} [TopologicalSpace X] [ChartedSpace HB X] {k : WithTop ℕ∞}
  {V0 V1 V2 V3 : Type*} [NormedAddCommGroup V0] [NormedSpace ℝ V0] [NormedAddCommGroup V1] [NormedSpace ℝ V1]
  [NormedAddCommGroup V2] [NormedSpace ℝ V2] [NormedAddCommGroup V3] [NormedSpace ℝ V3]
  [CompleteSpace V1] [CompleteSpace V2]

theorem local_geninv {W : Set X} (hW : IsOpen W) {D0 : X → V0 →L[ℝ] V1} {D1 : X → V1 →L[ℝ] V2} {D2 : X → V2 →L[ℝ] V3}
    (h0 : ContMDiffOn I 𝓘(ℝ, V0 →L[ℝ] V1) k D0 W) (h1 : ContMDiffOn I 𝓘(ℝ, V1 →L[ℝ] V2) k D1 W)
    (h2 : ContMDiffOn I 𝓘(ℝ, V2 →L[ℝ] V3) k D2 W)
    (h10 : ∀ x ∈ W, ∀ v, D1 x (D0 x v) = 0) (h21 : ∀ x ∈ W, ∀ v, D2 x (D1 x v) = 0)
    {x0 : X} (hx0 : x0 ∈ W) (t : V1 →L[ℝ] V0) (r : V2 →L[ℝ] V1) (q : V3 →L[ℝ] V2)
    (e1 : D0 x0 ∘L t + r ∘L D1 x0 = 1) (e2 : D1 x0 ∘L r + q ∘L D2 x0 = 1) :
    ∃ W' ⊆ W, IsOpen W' ∧ x0 ∈ W' ∧ ∃ S : X → V1 →L[ℝ] V0, ContMDiffOn I 𝓘(ℝ, V1 →L[ℝ] V0) k S W' ∧
      ∀ x ∈ W', ∀ v, D0 x (S x (D0 x v)) = D0 x v := by
  let T1 : X → V1 →L[ℝ] V1 := fun x => D0 x ∘L t + r ∘L D1 x
  let T2 : X → V2 →L[ℝ] V2 := fun x => D1 x ∘L r + q ∘L D2 x
  have hT1 : ContMDiffOn I 𝓘(ℝ, V1 →L[ℝ] V1) k T1 W :=
    (h0.clm_comp contMDiffOn_const).add (contMDiffOn_const.clm_comp h1)
  have hT2 : ContMDiffOn I 𝓘(ℝ, V2 →L[ℝ] V2) k T2 W :=
    (h1.clm_comp contMDiffOn_const).add (contMDiffOn_const.clm_comp h2)
  have o1 := hT1.continuousOn.isOpen_inter_preimage hW (Units.isOpen (R := V1 →L[ℝ] V1))
  have o2 := hT2.continuousOn.isOpen_inter_preimage hW (Units.isOpen (R := V2 →L[ℝ] V2))
  refine ⟨_, inter_subset_left.trans inter_subset_left, o1.inter o2, ⟨⟨hx0, ?_⟩, ⟨hx0, ?_⟩⟩,
    fun x => t ∘L Ring.inverse (T1 x), ?_, ?_⟩
  · change IsUnit (T1 x0); simp only [T1]; rw [e1]; exact isUnit_one
  · change IsUnit (T2 x0); simp only [T2]; rw [e2]; exact isUnit_one
  · refine contMDiffOn_const.clm_comp fun x hx => ?_
    obtain ⟨u, hu⟩ : IsUnit (T1 x) := hx.1.2
    have := contDiffAt_ringInverse (n := k) ℝ u
    rw [hu] at this
    exact this.comp_contMDiffWithinAt ((hT1 x hx.1.1).mono (inter_subset_left.trans inter_subset_left))
  · intro x hx v
    have u1 : IsUnit (T1 x) := hx.1.2
    have u2 : IsUnit (T2 x) := hx.2.2
    have hxW : x ∈ W := hx.1.1
    set z := Ring.inverse (T1 x) (D0 x v) with hz
    have a1 : T1 x z = D0 x v := by
      have := congrArg (fun L : V1 →L[ℝ] V1 => L (D0 x v)) (Ring.mul_inverse_cancel _ u1)
      simpa using this
    have a2 : T2 x (D1 x z) = 0 := by
      have b := congrArg (D1 x) a1
      simp only [T1, add_apply, coe_comp, Function.comp_apply, map_add, h10 x hxW, zero_add] at b
      simp [T2, b, h21 x hxW]
    have a3 : D1 x z = 0 := by
      have := congrArg (fun L : V2 →L[ℝ] V2 => L (D1 x z)) (Ring.inverse_mul_cancel _ u2)
      have h3 : Ring.inverse (T2 x) (T2 x (D1 x z)) = D1 x z := this
      rw [a2, map_zero] at h3
      exact h3.symm
    simpa [T1, a3] using a1
end loc

section hom
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} {X : Type*} [TopologicalSpace X] [ChartedSpace HB X] {k : WithTop ℕ∞}
  {MA MB MC : Type*} [NormedAddCommGroup MA] [NormedSpace ℝ MA] [NormedAddCommGroup MB] [NormedSpace ℝ MB]
  [NormedAddCommGroup MC] [NormedSpace ℝ MC]
  {A B C : X → Type*} [∀ x, AddCommGroup (A x)] [∀ x, Module ℝ (A x)] [∀ x, TopologicalSpace (A x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)] [∀ x, TopologicalSpace (B x)]
    [∀ x, AddCommGroup (C x)] [∀ x, Module ℝ (C x)] [∀ x, TopologicalSpace (C x)]
    [TopologicalSpace (TotalSpace MA A)] [TopologicalSpace (TotalSpace MB B)] [TopologicalSpace (TotalSpace MC C)]
    [FiberBundle MA A] [FiberBundle MB B] [FiberBundle MC C]
    [VectorBundle ℝ MA A] [VectorBundle ℝ MB B] [VectorBundle ℝ MC C]

variable (MA A) in
include MA in
theorem fib_group (x : X) : IsTopologicalAddGroup (A x) := by
  let e := (trivializationAt MA A x).continuousLinearEquivAt ℝ x (mem_baseSet_trivializationAt MA A x)
  exact e.toHomeomorph.isInducing.topologicalAddGroup e.toLinearEquiv.toAddMonoidHom

variable (MA A) in
include MA in
theorem fib_smul (x : X) : ContinuousSMul ℝ (A x) := by
  let e := (trivializationAt MA A x).continuousLinearEquivAt ℝ x (mem_baseSet_trivializationAt MA A x)
  exact e.toHomeomorph.isInducing.continuousSMul continuous_id (fun {c y} => e.map_smul c y)

variable [∀ x, IsTopologicalAddGroup (A x)] [∀ x, ContinuousSMul ℝ (A x)]
 [∀ x, IsTopologicalAddGroup (B x)] [∀ x, ContinuousSMul ℝ (B x)]
 [∀ x, IsTopologicalAddGroup (C x)] [∀ x, ContinuousSMul ℝ (C x)]

variable (I k MA MB) in
def HM (φ : ∀ x, A x →L[ℝ] B x) (s : Set X) : Prop :=
  ContMDiffOn I (I.prod 𝓘(ℝ, MA →L[ℝ] MB)) k
    (fun x => TotalSpace.mk' (MA →L[ℝ] MB) (E := fun x => A x →L[ℝ] B x) x (φ x)) s

theorem HM.comp {ψ : ∀ x, B x →L[ℝ] C x} {φ : ∀ x, A x →L[ℝ] B x} {s : Set X}
    (hψ : HM I k MB MC ψ s) (hφ : HM I k MA MB φ s) : HM I k MA MC (fun x => ψ x ∘L φ x) s := by
  intro x hx
  have a := hψ x hx
  have b := hφ x hx
  rw [contMDiffWithinAt_hom_bundle] at a b ⊢
  refine ⟨contMDiffWithinAt_id, (a.2.clm_comp b.2).congr_of_eventuallyEq_of_mem ?_ hx⟩
  have m1 := (trivializationAt MB B x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt MB B x)
  filter_upwards [mem_nhdsWithin_of_mem_nhds m1] with y hy
  ext v
  simp [inCoordinates, Trivialization.symmL_continuousLinearMapAt, hy]

theorem HM.add {ψ φ : ∀ x, A x →L[ℝ] B x} {s : Set X}
    (hψ : HM I k MA MB ψ s) (hφ : HM I k MA MB φ s) : HM I k MA MB (fun x => ψ x + φ x) s :=
  ContMDiffOn.add_section hψ hφ

theorem HM.sub {ψ φ : ∀ x, A x →L[ℝ] B x} {s : Set X}
    (hψ : HM I k MA MB ψ s) (hφ : HM I k MA MB φ s) : HM I k MA MB (fun x => ψ x - φ x) s :=
  ContMDiffOn.sub_section hψ hφ

theorem HM.neg {φ : ∀ x, A x →L[ℝ] B x} {s : Set X}
    (hφ : HM I k MA MB φ s) : HM I k MA MB (fun x => - φ x) s :=
  ContMDiffOn.neg_section hφ

theorem hm_iff {φ : ∀ x, A x →L[ℝ] B x} {W : Set X} (hW : IsOpen W) (x0 : X)
    [ContMDiffVectorBundle k MA A I] [ContMDiffVectorBundle k MB B I]
    (ha : W ⊆ (trivializationAt MA A x0).baseSet) (hb : W ⊆ (trivializationAt MB B x0).baseSet) :
    HM I k MA MB φ W ↔ ContMDiffOn I 𝓘(ℝ, MA →L[ℝ] MB) k (fun x => inCoordinates MA A MB B x0 x x0 x (φ x)) W :=
  (trivializationAt (MA →L[ℝ] MB) (fun x => A x →L[ℝ] B x) x0).contMDiffOn_section_iff hW (subset_inter ha hb)

theorem HM.toTotal {φ : ∀ x, A x →L[ℝ] B x} {U : Set X} (h : HM I k MA MB φ U) :
    ContMDiffOn (I.prod 𝓘(ℝ, MA)) (I.prod 𝓘(ℝ, MB)) k
    (fun p : TotalSpace MA A => (⟨p.1, φ p.1 p.2⟩ : TotalSpace MB B)) {p | p.1 ∈ U} := by
  have hp : ContMDiffOn (I.prod 𝓘(ℝ, MA)) I k (fun p : TotalSpace MA A => p.1) {p | p.1 ∈ U} :=
    (contMDiff_proj A).contMDiffOn
  exact ContMDiffOn.clm_bundle_apply (b := fun p : TotalSpace MA A => p.1) (v := fun p => p.2)
    (ϕ := fun p => φ p.1) (ContMDiffOn.comp h hp (fun p hp => hp)) contMDiffOn_id

theorem hm_of_total [FiniteDimensional ℝ MA] [ContMDiffVectorBundle k MA A I] [ContMDiffVectorBundle k MB B I]
    {φ : ∀ x, A x →L[ℝ] B x} {U : Set X} (hU : IsOpen U)
    (h : ContMDiffOn (I.prod 𝓘(ℝ, MA)) (I.prod 𝓘(ℝ, MB)) k
    (fun p : TotalSpace MA A => (⟨p.1, φ p.1 p.2⟩ : TotalSpace MB B)) {p | p.1 ∈ U}) : HM I k MA MB φ U := by
  intro x0 hx0
  let W := U ∩ ((trivializationAt MA A x0).baseSet ∩ (trivializationAt MB B x0).baseSet)
  have hW : IsOpen W := hU.inter ((trivializationAt MA A x0).open_baseSet.inter (trivializationAt MB B x0).open_baseSet)
  have hxW : x0 ∈ W := ⟨hx0, mem_baseSet_trivializationAt MA A x0, mem_baseSet_trivializationAt MB B x0⟩
  have ha : W ⊆ (trivializationAt MA A x0).baseSet := fun x hx => hx.2.1
  have hb : W ⊆ (trivializationAt MB B x0).baseSet := fun x hx => hx.2.2
  suffices HM I k MA MB φ W from ((this x0 hxW).contMDiffAt (hW.mem_nhds hxW)).contMDiffWithinAt
  rw [hm_iff hW x0 ha hb]
  let b := Module.finBasis ℝ MA
  have key : ∀ v : MA, ContMDiffOn I 𝓘(ℝ, MB) k (fun x => inCoordinates MA A MB B x0 x x0 x (φ x) v) W := by
    intro v
    have s1 : ContMDiffOn I (I.prod 𝓘(ℝ, MA)) k
        (fun x => TotalSpace.mk' MA (E := A) x ((trivializationAt MA A x0).symmL ℝ x v)) W := by
      rw [(trivializationAt MA A x0).contMDiffOn_section_iff hW ha]
      refine (contMDiffOn_const (c := v)).congr fun x hx => ?_
      rw [Trivialization.symmL_apply _ (ha hx), Trivialization.mk_symm _ (ha hx)]
      simp [Trivialization.apply_symm_apply' _ (ha hx)]
    have s2 := h.comp s1 (fun x hx => hx.1)
    have s3 := ((trivializationAt MB B x0).contMDiffOn_section_iff (IB := I) (n := k)
      (s := fun x => φ x ((trivializationAt MA A x0).symmL ℝ x v)) hW hb).1 s2
    refine s3.congr fun x hx => ?_
    simp [inCoordinates, Trivialization.coe_linearMapAt_of_mem _ (hb hx)]
  have : (fun x => inCoordinates MA A MB B x0 x x0 x (φ x)) = fun x => ∑ i,
      ContinuousLinearMap.smulRightL ℝ MA MB (LinearMap.toContinuousLinearMap (b.coord i))
        (inCoordinates MA A MB B x0 x x0 x (φ x) (b i)) := by
    funext x
    ext v
    have h1 := congrArg (inCoordinates MA A MB B x0 x x0 x (φ x)) (b.sum_repr v)
    rw [map_sum] at h1
    rw [← h1]
    simp
  rw [this]
  exact contMDiffOn_finsetSum fun i _ =>
    (ContinuousLinearMap.contMDiff (smulRightL ℝ MA MB (LinearMap.toContinuousLinearMap (b.coord i)))).comp_contMDiffOn
      (key (b i))

/-- morphisms with constant coordinates -/
theorem hm_const {φ : ∀ x, A x →L[ℝ] B x} (L : ∀ _ : X, MA →L[ℝ] MB)
    (h : ∀ x0, ∀ x ∈ (trivializationAt MA A x0).baseSet, x ∈ (trivializationAt MB B x0).baseSet →
      inCoordinates MA A MB B x0 x x0 x (φ x) = L x0) (s : Set X) : HM I k MA MB φ s := by
  intro x0 hx0
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, (contMDiffAt_const (c := L x0)).congr_of_eventuallyEq ?_⟩
  filter_upwards [(trivializationAt MA A x0).open_baseSet.mem_nhds (mem_baseSet_trivializationAt MA A x0),
    (trivializationAt MB B x0).open_baseSet.mem_nhds (mem_baseSet_trivializationAt MB B x0)] with x h1 h2
  exact h x0 x h1 h2

theorem triv_prod (x0 : X) : trivializationAt (MA × MB) (fun x => A x × B x) x0 =
  (trivializationAt MA A x0).prod (trivializationAt MB B x0) := rfl

theorem hm_id (s : Set X) : HM I k MA MA (fun x => ContinuousLinearMap.id ℝ (A x)) s := by
  refine hm_const (fun _ => ContinuousLinearMap.id ℝ MA) (fun x0 x h1 h2 => ?_) s
  rw [inCoordinates_eq h1 h2]; ext v; simp

theorem aux1 {x0 x : X} (h : x ∈ (trivializationAt MA A x0).baseSet) (v : MA) :
    (trivializationAt MA A x0 ⟨x, (trivializationAt MA A x0).symm x v⟩).2 = v := by
  rw [Trivialization.apply_mk_symm _ h]

theorem aux2 {x0 x : X} (h : x ∈ (trivializationAt MA A x0).baseSet) :
    (trivializationAt MA A x0 ⟨x, 0⟩).2 = 0 :=
  ((trivializationAt MA A x0).linear ℝ h).map_zero

theorem hm_fst (s : Set X) : HM I k (MA × MB) MA (A := fun x => A x × B x) (fun x => ContinuousLinearMap.fst ℝ (A x) (B x)) s := by
  refine hm_const (A := fun x => A x × B x) (fun _ => ContinuousLinearMap.fst ℝ MA MB) (fun x0 x h1 h2 => ?_) s
  rw [inCoordinates_eq h1 h2]
  ext v
  all_goals
    simp only [triv_prod]
    rw [Trivialization.continuousLinearEquivAt_prod (by exact h1)]
    simp [aux1 h1.1, aux1 h1.2, aux2 h1.1, aux2 h1.2]
theorem hm_snd (s : Set X) : HM I k (MA × MB) MB (A := fun x => A x × B x) (fun x => ContinuousLinearMap.snd ℝ (A x) (B x)) s := by
  refine hm_const (A := fun x => A x × B x) (fun _ => ContinuousLinearMap.snd ℝ MA MB) (fun x0 x h1 h2 => ?_) s
  rw [inCoordinates_eq h1 h2]
  ext v
  all_goals
    simp only [triv_prod]
    rw [Trivialization.continuousLinearEquivAt_prod (by exact h1)]
    simp [aux1 h1.1, aux1 h1.2, aux2 h1.1, aux2 h1.2]
theorem hm_inl (s : Set X) : HM I k MA (MA × MB) (B := fun x => A x × B x) (fun x => ContinuousLinearMap.inl ℝ (A x) (B x)) s := by
  refine hm_const (B := fun x => A x × B x) (fun _ => ContinuousLinearMap.inl ℝ MA MB) (fun x0 x h1 h2 => ?_) s
  rw [inCoordinates_eq h1 h2]
  ext v
  all_goals
    simp only [triv_prod]
    rw [Trivialization.continuousLinearEquivAt_prod (by exact h2)]
    simp [aux1 h2.1, aux1 h2.2, aux2 h2.1, aux2 h2.2]
theorem hm_inr (s : Set X) : HM I k MB (MA × MB) (B := fun x => A x × B x) (fun x => ContinuousLinearMap.inr ℝ (A x) (B x)) s := by
  refine hm_const (B := fun x => A x × B x) (fun _ => ContinuousLinearMap.inr ℝ MA MB) (fun x0 x h1 h2 => ?_) s
  rw [inCoordinates_eq h1 h2]
  ext v
  all_goals
    simp only [triv_prod]
    rw [Trivialization.continuousLinearEquivAt_prod (by exact h2)]
    simp [aux1 h2.1, aux1 h2.2, aux2 h2.1, aux2 h2.2]
end hom

section glue
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} {X : Type*} [TopologicalSpace X] [ChartedSpace HB X] {k : WithTop ℕ∞}

variable (I k) in
/-- partitions of unity of class C^k on the open set U, written with functions on X -/
def PU (U : Set X) : Prop := ∀ W : U → Set X, (∀ i, IsOpen (W i)) → (∀ i : U, i.1 ∈ W i) →
  ∃ ρ : U → X → ℝ, (∀ i, ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) k (ρ i) x) ∧
    (∀ x ∈ U, ∃ N ∈ 𝓝 x, {i | (Function.support (ρ i) ∩ N).Nonempty}.Finite) ∧
    (∀ i, ∀ x ∈ U, x ∈ W i ∨ ρ i =ᶠ[𝓝 x] 0) ∧ (∀ i, ∀ x ∈ U, 0 ≤ ρ i x) ∧ ∀ x ∈ U, ∑ᶠ i, ρ i x = 1

theorem pu_of {U : Set X} (hU : IsOpen U)
    (h : ∀ W : (⟨U, hU⟩ : TopologicalSpace.Opens X) → Set (⟨U, hU⟩ : TopologicalSpace.Opens X),
      (∀ i, IsOpen (W i)) → (∀ i, i ∈ W i) →
      ∃ ρ : (⟨U, hU⟩ : TopologicalSpace.Opens X) → (⟨U, hU⟩ : TopologicalSpace.Opens X) → ℝ,
        (∀ i, ContMDiff I 𝓘(ℝ) k (ρ i)) ∧ LocallyFinite (fun i => Function.support (ρ i)) ∧
        (∀ i, tsupport (ρ i) ⊆ W i) ∧ (∀ i x, 0 ≤ ρ i x) ∧ ∀ x, ∑ᶠ i, ρ i x = 1) : PU I k U := by
  classical
  intro W hW hiW
  obtain ⟨ρ, h1, h2, h3, h4, h5⟩ := h (fun i => Subtype.val ⁻¹' W i)
    (fun i => (hW i).preimage continuous_subtype_val) (fun i => hiW i)
  have ho : IsOpenEmbedding (Subtype.val : U → X) := hU.isOpenEmbedding_subtypeVal
  let r : U → X → ℝ := fun i x => if hx : x ∈ U then ρ i ⟨x, hx⟩ else 0
  have hr : ∀ i (x : U), r i x.1 = ρ i x := fun i x => by simp [r]
  refine ⟨r, fun i x hx => ?_, fun x hx => ?_, fun i x hx => ?_, fun i x hx => ?_, fun x hx => ?_⟩
  · have := (contMDiffAt_subtype_iff (I := I) (I' := 𝓘(ℝ)) (n := k) (U := ⟨U, hU⟩) (f := r i) (x := ⟨x, hx⟩)).1
    refine this ?_
    refine ((h1 i) ⟨x, hx⟩).congr_of_eventuallyEq (Eventually.of_forall fun y => hr i y)
  · obtain ⟨N, hN, hf⟩ := h2 ⟨x, hx⟩
    refine ⟨Subtype.val '' N, by rw [← ho.map_nhds_eq ⟨x, hx⟩]; exact image_mem_map hN, hf.subset ?_⟩
    rintro i ⟨_, hy, ⟨y, hyN, rfl⟩⟩
    refine ⟨y, ?_, hyN⟩
    rw [Function.mem_support] at hy ⊢
    rwa [← hr i y]
  · by_cases hs : (⟨x, hx⟩ : U) ∈ tsupport (ρ i)
    · exact Or.inl (h3 i hs)
    · right
      have := notMem_tsupport_iff_eventuallyEq.1 hs
      have h6 : 𝓝 x = map Subtype.val (𝓝 (⟨x, hx⟩ : U)) := (ho.map_nhds_eq ⟨x, hx⟩).symm
      rw [h6]
      refine eventually_map.2 (this.mono fun y hy => ?_)
      rw [hr]; exact hy
  · rw [hr i ⟨x, hx⟩]; exact h4 _ _
  · rw [← h5 ⟨x, hx⟩]; exact finsum_congr fun i => hr i ⟨x, hx⟩

theorem pu_zero [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] {U : Set X} (hU : IsOpen U) :
    PU I 0 U := by
  refine pu_of hU fun W hW hi => ?_
  have : LocallyCompactSpace (⟨U, hU⟩ : TopologicalSpace.Opens X) := hU.locallyCompactSpace
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ W hW
    (fun x _ => mem_iUnion.2 ⟨x, hi x⟩)
  exact ⟨fun i => ρ i, fun i => contMDiff_zero_iff.2 (ρ i).continuous, ρ.locallyFinite, hρ, fun i x => ρ.nonneg i x,
    fun x => ρ.sum_eq_one (mem_univ x)⟩

theorem pu_top [FiniteDimensional ℝ EB] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [IsManifold I ∞ X]
    {U : Set X} (hU : IsOpen U) : PU I ∞ U := by
  refine pu_of hU fun W hW hi => ?_
  have : LocallyCompactSpace (⟨U, hU⟩ : TopologicalSpace.Opens X) := hU.locallyCompactSpace
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ W hW
    (fun x _ => mem_iUnion.2 ⟨x, hi x⟩)
  exact ⟨fun i => ρ i, fun i => (ρ i).contMDiff, ρ.locallyFinite, hρ, fun i x => ρ.nonneg i x,
    fun x => ρ.sum_eq_one (mem_univ x)⟩

theorem glue {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : X → Type*} [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
    [VectorBundle ℝ F V] {U : Set X} (hPU : PU I k U) (t : ∀ x, Set (V x)) (ht : ∀ x, Convex ℝ (t x))
    (hloc : ∀ x0 ∈ U, ∃ W, IsOpen W ∧ x0 ∈ W ∧ ∃ s : ∀ x, V x,
      ContMDiffOn I (I.prod 𝓘(ℝ, F)) k (fun x => TotalSpace.mk' F x (s x)) W ∧ ∀ x ∈ W, s x ∈ t x) :
    ∃ s : ∀ x, V x, ContMDiffOn I (I.prod 𝓘(ℝ, F)) k (fun x => TotalSpace.mk' F x (s x)) U ∧ ∀ x ∈ U, s x ∈ t x := by
  classical
  choose W hW hxW s hs hst using fun i : U => hloc i.1 i.2
  obtain ⟨ρ, h1, h2, h3, h4, h5⟩ := hPU W hW hxW
  refine ⟨fun x => ∑ᶠ i, ρ i x • s i x, fun x hx => ContMDiffAt.contMDiffWithinAt ?_, fun x hx => ?_⟩
  · obtain ⟨N, hN, hf⟩ := h2 x hx
    have key : ContMDiffAt I (I.prod 𝓘(ℝ, F)) k
        (fun y => TotalSpace.mk' F y (∑ i ∈ hf.toFinset, ρ i y • s i y)) x := by
      refine ContMDiffAt.sum_section fun i _ => ?_
      rcases h3 i x hx with h | h
      · exact (h1 i x hx).smul_section ((hs i).contMDiffAt ((hW i).mem_nhds h))
      · refine (contMDiffAt_zeroSection ℝ V (x := x)).congr_of_eventuallyEq (h.mono fun y hy => ?_)
        simp [hy, zeroSection]
    refine key.congr_of_eventuallyEq ?_
    filter_upwards [hN] with y hy
    congr 1
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    rw [Finite.coe_toFinset]
    refine ⟨y, ?_, hy⟩
    rw [Function.mem_support] at hi ⊢
    exact left_ne_zero_of_smul hi
  · refine (ht x).finsum_mem (fun i => h4 i x hx) (h5 x hx) fun i hi => ?_
    rcases h3 i x hx with h | h
    · exact hst i x h
    · exact absurd h.self_of_nhds hi
end glue

section cone
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} {X : Type*} [TopologicalSpace X] [ChartedSpace HB X] {k : WithTop ℕ∞}
  {MC : ℤ → Type v} {C : ℤ → X → Type w}
  [∀ n, NormedAddCommGroup (MC n)] [∀ n, NormedSpace ℝ (MC n)] [∀ n, FiniteDimensional ℝ (MC n)]
  [∀ n x, AddCommGroup (C n x)] [∀ n x, Module ℝ (C n x)] [∀ n x, TopologicalSpace (C n x)]
  [∀ n, TopologicalSpace (TotalSpace (MC n) (C n))]
  [∀ n, FiberBundle (MC n) (C n)] [∀ n, VectorBundle ℝ (MC n) (C n)] [∀ n, ContMDiffVectorBundle k (MC n) (C n) I]
  [∀ n x, IsTopologicalAddGroup (C n x)] [∀ n x, ContinuousSMul ℝ (C n x)]

omit [∀ n, FiniteDimensional ℝ (MC n)] [∀ n x, IsTopologicalAddGroup (C n x)] [∀ n x, ContinuousSMul ℝ (C n x)] in
theorem coord {a b : ℤ} {x0 x : X} (ha : x ∈ (trivializationAt (MC a) (C a) x0).baseSet) (φ : C a x →L[ℝ] C b x) (v : C a x) :
    inCoordinates (MC a) (C a) (MC b) (C b) x0 x x0 x φ ((trivializationAt (MC a) (C a) x0).continuousLinearMapAt ℝ x v)
      = (trivializationAt (MC b) (C b) x0).continuousLinearMapAt ℝ x (φ v) := by
  simp [inCoordinates, ha]

theorem local_s {U : Set X} (hU : IsOpen U) (D : ∀ n x, C n x →L[ℝ] C (n + 1) x)
    (hD : ∀ n, HM I k (MC n) (MC (n + 1)) (D n) U) (hDD : ∀ x ∈ U, ∀ n v, D (n + 1) x (D n x v) = 0)
    (hex : ∀ x ∈ U, ∀ n v, D (n + 1) x v = 0 → ∃ w, D n x w = v) (n : ℤ) (x0 : X) (hx0 : x0 ∈ U) :
    ∃ W, IsOpen W ∧ x0 ∈ W ∧ ∃ s : ∀ x, C (n + 1) x →L[ℝ] C n x, HM I k (MC (n + 1)) (MC n) s W ∧
      ∀ x ∈ W, ∀ v, D n x (s x (D n x v)) = D n x v := by
  let e := fun j => trivializationAt (MC j) (C j) x0
  let W := U ∩ (((e n).baseSet ∩ (e (n+1)).baseSet) ∩ ((e (n+1+1)).baseSet ∩ (e (n+1+1+1)).baseSet))
  have hW : IsOpen W := hU.inter (((e n).open_baseSet.inter (e (n+1)).open_baseSet).inter
    ((e (n+1+1)).open_baseSet.inter (e (n+1+1+1)).open_baseSet))
  have hxW : x0 ∈ W := ⟨hx0, ⟨mem_baseSet_trivializationAt _ _ _, mem_baseSet_trivializationAt _ _ _⟩,
    ⟨mem_baseSet_trivializationAt _ _ _, mem_baseSet_trivializationAt _ _ _⟩⟩
  have b0 : W ⊆ (e n).baseSet := fun x hx => hx.2.1.1
  have b1 : W ⊆ (e (n+1)).baseSet := fun x hx => hx.2.1.2
  have b2 : W ⊆ (e (n+1+1)).baseSet := fun x hx => hx.2.2.1
  have b3 : W ⊆ (e (n+1+1+1)).baseSet := fun x hx => hx.2.2.2
  let G : ∀ j, X → MC j →L[ℝ] MC (j+1) := fun j x => inCoordinates (MC j) (C j) (MC (j+1)) (C (j+1)) x0 x x0 x (D j x)
  have surj : ∀ j x, x ∈ (e j).baseSet → ∀ v : MC j, ∃ w : C j x, (e j).continuousLinearMapAt ℝ x w = v :=
    fun j x hx v => ⟨(e j).symmL ℝ x v, by simp [hx]⟩
  have inj : ∀ j x, x ∈ (e j).baseSet → ∀ w w' : C j x, (e j).continuousLinearMapAt ℝ x w = (e j).continuousLinearMapAt ℝ x w' → w = w' := by
    intro j x hx w w' h
    have := congrArg ((e j).symmL ℝ x) h
    simpa [hx] using this
  have gg : ∀ j x, x ∈ U → x ∈ (e j).baseSet → x ∈ (e (j+1)).baseSet → ∀ v, G (j+1) x (G j x v) = 0 := by
    intro j x hxU h0 h1 v
    obtain ⟨w, rfl⟩ := surj j x h0 v
    simp only [G, e]
    rw [coord h0, coord h1, hDD x hxU, map_zero]
  have gex : ∀ j x, x ∈ U → x ∈ (e j).baseSet → x ∈ (e (j+1)).baseSet → x ∈ (e (j+1+1)).baseSet →
      ∀ v, G (j+1) x v = 0 → ∃ w, G j x w = v := by
    intro j x hxU h0 h1 h2 v hv
    obtain ⟨w, rfl⟩ := surj (j+1) x h1 v
    simp only [G, e] at hv ⊢
    rw [coord h1] at hv
    obtain ⟨z, hz⟩ := hex x hxU j w (inj _ x h2 _ _ (by rw [map_zero]; exact hv))
    exact ⟨_, by rw [coord h0, hz]⟩
  obtain ⟨s0, hs0⟩ := geninv (G n x0)
  obtain ⟨s1, hs1⟩ := geninv (G (n+1) x0)
  obtain ⟨s2, hs2⟩ := geninv (G (n+1+1) x0)
  have contr : ∀ j (s : MC (j+1) →L[ℝ] MC j) (s' : MC (j+1+1) →L[ℝ] MC (j+1)), x0 ∈ (e j).baseSet → x0 ∈ (e (j+1)).baseSet →
      x0 ∈ (e (j+1+1)).baseSet → (∀ v, G j x0 (s (G j x0 v)) = G j x0 v) →
      (∀ v, G (j+1) x0 (s' (G (j+1) x0 v)) = G (j+1) x0 v) → ∀ z, G j x0 (s (z - s' (G (j+1) x0 z))) + s' (G (j+1) x0 z) = z := by
    intro j s s' h0 h1 h2 h3 h4 z
    obtain ⟨c, hc⟩ := gex j x0 hx0 h0 h1 h2 (z - s' (G (j+1) x0 z)) (by rw [map_sub, h4, sub_self])
    rw [← hc, h3, hc]; abel
  obtain ⟨W', hWW, hW', hxW', T, hT, hTe⟩ := local_geninv hW
    ((hm_iff hW x0 b0 b1).1 ((hD n).mono inter_subset_left)) ((hm_iff hW x0 b1 b2).1 ((hD (n+1)).mono inter_subset_left))
    ((hm_iff hW x0 b2 b3).1 ((hD (n+1+1)).mono inter_subset_left))
    (fun x hx => gg n x hx.1 (b0 hx) (b1 hx)) (fun x hx => gg (n+1) x hx.1 (b1 hx) (b2 hx)) hxW
    (s0 ∘L (1 - s1 ∘L G (n+1) x0)) (s1 ∘L (1 - s2 ∘L G (n+1+1) x0)) s2
    (by
      ext z
      have h1 := contr n s0 s1 (b0 hxW) (b1 hxW) (b2 hxW) hs0 hs1 z
      have h2 : s1 (G (n+1) x0 z - s2 (G (n+1+1) x0 (G (n+1) x0 z))) = s1 (G (n+1) x0 z) := by
        rw [gg (n+1) x0 hx0 (b1 hxW) (b2 hxW), map_zero, sub_zero]
      change G n x0 (s0 (z - s1 (G (n+1) x0 z))) + s1 (G (n+1) x0 z - s2 (G (n+1+1) x0 (G (n+1) x0 z))) = z
      rw [h2, h1])
    (by
      ext z
      exact contr (n+1) s1 s2 (b1 hxW) (b2 hxW) (b3 hxW) hs1 hs2 z)
  refine ⟨W', hW', hxW', fun x => (e n).symmL ℝ x ∘L T x ∘L (e (n+1)).continuousLinearMapAt ℝ x, ?_, ?_⟩
  · rw [hm_iff hW' x0 (hWW.trans b1) (hWW.trans b0)]
    refine hT.congr fun x hx => ?_
    ext v
    have p0 := b0 (hWW hx)
    have p1 := b1 (hWW hx)
    simp only [e] at p0 p1
    simp [inCoordinates, e, p0, p1]
  · intro x hx v
    have p0 := b0 (hWW hx)
    have p1 := b1 (hWW hx)
    refine inj _ x p1 _ _ ?_
    have h := hTe x hx ((e n).continuousLinearMapAt ℝ x v)
    simp only [e] at p0 p1 h ⊢
    rw [coord p0] at h
    rw [← h, ← coord p0]
    simp [p0]

theorem cone {U : Set X} (hU : IsOpen U) (hPU : PU I k U) (D : ∀ n x, C n x →L[ℝ] C (n + 1) x)
    (hD : ∀ n, HM I k (MC n) (MC (n + 1)) (D n) U) (hDD : ∀ x ∈ U, ∀ n v, D (n + 1) x (D n x v) = 0)
    (hex : ∀ x ∈ U, ∀ n v, D (n + 1) x v = 0 → ∃ w, D n x w = v) :
    ∃ h : ∀ n x, C (n + 1) x →L[ℝ] C n x, (∀ n, HM I k (MC (n + 1)) (MC n) (h n) U) ∧
      ∀ x ∈ U, ∀ n v, D n x (h n x v) + h (n + 1) x (D (n + 1) x v) = v := by
  have step : ∀ n, ∃ s : ∀ x, C (n + 1) x →L[ℝ] C n x, HM I k (MC (n + 1)) (MC n) s U ∧
      ∀ x ∈ U, s x ∈ {s : C (n + 1) x →L[ℝ] C n x | ∀ v, D n x (s (D n x v)) = D n x v} := by
    intro n
    refine glue hPU (V := fun x => C (n + 1) x →L[ℝ] C n x)
      (fun x => {s : C (n + 1) x →L[ℝ] C n x | ∀ v, D n x (s (D n x v)) = D n x v}) (fun x => ?_)
      (fun x0 hx0 => local_s hU D hD hDD hex n x0 hx0)
    intro s hs s' hs' a b _ _ hab v
    have h1 : D n x (s (D n x v)) = D n x v := hs v
    have h2 : D n x (s' (D n x v)) = D n x v := hs' v
    simp [h1, h2, ← add_smul, hab]
  choose s hs hse using step
  refine ⟨fun n x => s n x ∘L (ContinuousLinearMap.id ℝ _ - s (n + 1) x ∘L D (n + 1) x), fun n => ?_, fun x hx n v => ?_⟩
  · exact (hs n).comp ((hm_id U).sub ((hs (n+1)).comp (hD (n+1))))
  · have e1 : D (n+1) x (s (n+1) x (D (n+1) x v)) = D (n+1) x v := hse (n+1) x hx v
    obtain ⟨c, hc⟩ := hex x hx n (v - s (n+1) x (D (n+1) x v)) (by rw [map_sub, e1, sub_self])
    have e2 : D n x (s n x (D n x c)) = D n x c := hse n x hx c
    change D n x (s n x (v - s (n+1) x (D (n+1) x v))) +
      s (n+1) x (D (n+1) x v - s (n+1+1) x (D (n+1+1) x (D (n+1) x v))) = v
    rw [hDD x hx, map_zero, sub_zero, ← hc, e2, hc]; abel
end cone

theorem unshift {T : ℤ → Type*} (b : ∀ n, T (n + 1)) : ∃ g : ∀ n, T n, ∀ n, g (n + 1) = b n := by
  refine ⟨fun n => (sub_add_cancel n 1) ▸ b (n - 1), fun n => ?_⟩
  have : ∀ m (h : m = n) (h' : m + 1 = n + 1), h' ▸ b m = b n := by rintro m rfl h'; rfl
  exact this _ (add_sub_cancel_right n 1) _

section final
open OMA.S_mo_351081_c2
variable {m : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] {k : WithTop ℕ∞}
variable {ME MF : ℤ → Type v}
  [∀ n, NormedAddCommGroup (ME n)] [∀ n, NormedSpace ℝ (ME n)] [∀ n, FiniteDimensional ℝ (ME n)]
  [∀ n, NormedAddCommGroup (MF n)] [∀ n, NormedSpace ℝ (MF n)] [∀ n, FiniteDimensional ℝ (MF n)]
  {E F : ℤ → X → Type w}
  [∀ n x, AddCommGroup (E n x)] [∀ n x, Module ℝ (E n x)] [∀ n x, TopologicalSpace (E n x)]
  [∀ n x, AddCommGroup (F n x)] [∀ n x, Module ℝ (F n x)] [∀ n x, TopologicalSpace (F n x)]
  [∀ n, TopologicalSpace (TotalSpace (ME n) (E n))] [∀ n, TopologicalSpace (TotalSpace (MF n) (F n))]
  [∀ n, FiberBundle (ME n) (E n)] [∀ n, FiberBundle (MF n) (F n)]
  [∀ n, VectorBundle ℝ (ME n) (E n)] [∀ n, VectorBundle ℝ (MF n) (F n)]
  [IsManifold (𝓡 m) k X]
  [∀ n, ContMDiffVectorBundle k (ME n) (E n) (𝓡 m)] [∀ n, ContMDiffVectorBundle k (MF n) (F n) (𝓡 m)]
  [∀ n x, IsTopologicalAddGroup (E n x)] [∀ n x, ContinuousSMul ℝ (E n x)]
  [∀ n x, IsTopologicalAddGroup (F n x)] [∀ n x, ContinuousSMul ℝ (F n x)]

/-- differential of the mapping cone -/
def coneD (dE : ∀ n x, E n x →L[ℝ] E (n + 1) x) (dF : ∀ n x, F n x →L[ℝ] F (n + 1) x)
    (f : ∀ n x, E n x →L[ℝ] F n x) (n : ℤ) (x : X) : (E (n+1) x × F n x) →L[ℝ] (E (n+1+1) x × F (n+1) x) :=
  ContinuousLinearMap.inl ℝ (E (n+1+1) x) (F (n+1) x) ∘L (-(dE (n+1) x ∘L ContinuousLinearMap.fst ℝ (E (n+1) x) (F n x))) +
  ContinuousLinearMap.inr ℝ (E (n+1+1) x) (F (n+1) x) ∘L
    (f (n+1) x ∘L ContinuousLinearMap.fst ℝ (E (n+1) x) (F n x) + dF n x ∘L ContinuousLinearMap.snd ℝ (E (n+1) x) (F n x))

theorem coneD_apply (dE : ∀ n x, E n x →L[ℝ] E (n + 1) x) (dF : ∀ n x, F n x →L[ℝ] F (n + 1) x)
    (f : ∀ n x, E n x →L[ℝ] F n x) (n : ℤ) (x : X) (a : E (n+1) x) (b : F n x) :
    coneD dE dF f n x (a, b) = (-dE (n+1) x a, f (n+1) x a + dF n x b) := by
  simp [coneD]

theorem cone_exact {dE : ∀ n x, E n x →L[ℝ] E (n + 1) x} {dF : ∀ n x, F n x →L[ℝ] F (n + 1) x}
    {f : ∀ n x, E n x →L[ℝ] F n x} (h3 : ∀ n x e, f (n + 1) x (dE n x e) = dF n x (f n x e))
    {x : X} (hp : IsPointwiseHomotopyEquivalence dE dF f x) (n : ℤ) (v : E (n+1+1) x × F (n+1) x)
    (h0 : coneD dE dF f (n+1) x v = 0) : ∃ w, coneD dE dF f n x w = v := by
  obtain ⟨e, y⟩ := v
  rw [coneD_apply] at h0
  obtain ⟨g, H, K, he⟩ := hp
  have c1 : dE (n+1+1) x e = 0 := by simpa using congrArg Prod.fst h0
  have c2 : f (n+1+1) x e + dF (n+1) x y = 0 := congrArg Prod.snd h0
  have l := he.left (n+1) e
  rw [c1, map_zero, add_zero] at l
  have c3 : f (n+1+1) x e = - dF (n+1) x y := eq_neg_of_add_eq_zero_left c2
  rw [c3, map_neg, he.comm] at l
  -- l : -(d (g y)) = e - d (H e)
  set e0 := g (n+1) y - H (n+1) e with he0
  have d0 : dE (n+1) x e0 = - e := by
    rw [he0, map_sub, sub_eq_iff_eq_add]
    rw [neg_eq_iff_eq_neg] at l
    rw [l]; abel
  set z := y - f (n+1) x e0 with hz
  have dz : dF (n+1) x z = 0 := by
    rw [hz, map_sub, ← h3, d0, map_neg, c3]; abel
  have r := he.right n z
  rw [dz, map_zero, add_zero] at r
  have dg : dE (n+1) x (g (n+1) z) = 0 := by rw [← he.comm, dz, map_zero]
  refine ⟨(e0 + g (n+1) z, K n z), ?_⟩
  rw [coneD_apply]
  refine Prod.ext ?_ ?_
  · change -(dE (n+1) x (e0 + g (n+1) z)) = e
    rw [map_add, d0, dg]; abel
  · change f (n+1) x (e0 + g (n+1) z) + dF n x (K n z) = y
    rw [map_add, r, hz]; abel

theorem hm_coneD {dE : ∀ n x, E n x →L[ℝ] E (n + 1) x} {dF : ∀ n x, F n x →L[ℝ] F (n + 1) x}
    {f : ∀ n x, E n x →L[ℝ] F n x} {U : Set X}
    (hE : ∀ n, HM (𝓡 m) k (ME n) (ME (n+1)) (dE n) U) (hF : ∀ n, HM (𝓡 m) k (MF n) (MF (n+1)) (dF n) U)
    (hf : ∀ n, HM (𝓡 m) k (ME n) (MF n) (f n) U) (n : ℤ) :
    HM (𝓡 m) k (ME (n+1) × MF n) (ME (n+1+1) × MF (n+1)) (A := fun x => E (n+1) x × F n x)
      (B := fun x => E (n+1+1) x × F (n+1) x) (coneD dE dF f n) U := by
  have p1 : HM (𝓡 m) k (ME (n+1) × MF n) (ME (n+1+1)) (A := fun x => E (n+1) x × F n x)
      (fun x => -(dE (n+1) x ∘L ContinuousLinearMap.fst ℝ (E (n+1) x) (F n x))) U := ((hE (n+1)).comp (hm_fst U)).neg
  have p2 : HM (𝓡 m) k (ME (n+1) × MF n) (MF (n+1)) (A := fun x => E (n+1) x × F n x)
      (fun x => f (n+1) x ∘L ContinuousLinearMap.fst ℝ (E (n+1) x) (F n x) +
        dF n x ∘L ContinuousLinearMap.snd ℝ (E (n+1) x) (F n x)) U :=
    ((hf (n+1)).comp (hm_fst U)).add ((hF n).comp (hm_snd U))
  exact HM.add (A := fun x => E (n+1) x × F n x) (B := fun x => E (n+1+1) x × F (n+1) x)
    (HM.comp (A := fun x => E (n+1) x × F n x) (C := fun x => E (n+1+1) x × F (n+1) x) (hm_inl U) p1)
    (HM.comp (A := fun x => E (n+1) x × F n x) (C := fun x => E (n+1+1) x × F (n+1) x) (hm_inr U) p2)

set_option maxHeartbeats 1000000 in
theorem forward {dE : ∀ n x, E n x →L[ℝ] E (n + 1) x} {dF : ∀ n x, F n x →L[ℝ] F (n + 1) x}
    {f : ∀ n x, E n x →L[ℝ] F n x} (h1 : IsComplex (m := m) ME k dE) (h2 : IsComplex (m := m) MF k dF)
    (h3 : IsComplexMorphism (m := m) ME MF k dE dF f) {U : Set X} (hU : IsOpen U) (hPU : PU (𝓡 m) k U)
    (hp : ∀ x ∈ U, IsPointwiseHomotopyEquivalence dE dF f x) :
    IsHomotopyEquivalenceOn (m := m) ME MF k dE dF f U := by
  have hE : ∀ n, HM (𝓡 m) k (ME n) (ME (n+1)) (dE n) U := fun n =>
    (hm_of_total isOpen_univ (h1.morphism n)).mono (subset_univ _)
  have hF : ∀ n, HM (𝓡 m) k (MF n) (MF (n+1)) (dF n) U := fun n =>
    (hm_of_total isOpen_univ (h2.morphism n)).mono (subset_univ _)
  have hf : ∀ n, HM (𝓡 m) k (ME n) (MF n) (f n) U := fun n =>
    (hm_of_total isOpen_univ (h3.morphism n)).mono (subset_univ _)
  obtain ⟨h, hh, hhe⟩ := cone (I := 𝓡 m) (k := k) (MC := fun n => ME (n+1) × MF n) (C := fun n x => E (n+1) x × F n x) hU hPU
    (coneD dE dF f)
    (fun n => hm_coneD hE hF hf n)
    (by
      rintro x hx n ⟨a, b⟩
      rw [coneD_apply, coneD_apply]
      simp [h1.sq_zero, h2.sq_zero, h3.comm])
    (fun x hx n v h0 => cone_exact h3.comm (hp x hx) n v h0)
  -- blocks
  let b : ∀ n x, F (n+1) x →L[ℝ] E (n+1) x := fun n x =>
    ContinuousLinearMap.fst ℝ (E (n+1) x) (F n x) ∘L h n x ∘L ContinuousLinearMap.inr ℝ (E (n+1+1) x) (F (n+1) x)
  let K : ∀ n x, F (n+1) x →L[ℝ] F n x := fun n x =>
    ContinuousLinearMap.snd ℝ (E (n+1) x) (F n x) ∘L h n x ∘L ContinuousLinearMap.inr ℝ (E (n+1+1) x) (F (n+1) x)
  let a : ∀ n x, E (n+1+1) x →L[ℝ] E (n+1) x := fun n x =>
    -(ContinuousLinearMap.fst ℝ (E (n+1) x) (F n x) ∘L h n x ∘L ContinuousLinearMap.inl ℝ (E (n+1+1) x) (F (n+1) x))
  have hb : ∀ n, HM (𝓡 m) k (MF (n+1)) (ME (n+1)) (b n) U := fun n => (hm_fst U).comp ((hh n).comp (hm_inr U))
  have hK : ∀ n, HM (𝓡 m) k (MF (n+1)) (MF n) (K n) U := fun n => (hm_snd U).comp ((hh n).comp (hm_inr U))
  have ha : ∀ n, HM (𝓡 m) k (ME (n+1+1)) (ME (n+1)) (a n) U := fun n => ((hm_fst U).comp ((hh n).comp (hm_inl U))).neg
  obtain ⟨g, hg⟩ := unshift (T := fun n => ∀ x, F n x →L[ℝ] E n x) b
  obtain ⟨H, hH⟩ := unshift (T := fun n => ∀ x, E (n+1) x →L[ℝ] E n x) a
  have ex : ∀ n : ℤ, ∃ j, n = j + 1 := fun n => ⟨n - 1, by ring⟩
  have hin : ∀ n x (y : F (n+1) x), h n x (0, y) = (b n x y, K n x y) := fun n x y => rfl
  have hdec : ∀ n x (e : E (n+1+1) x) (y : F (n+1) x), h n x (e, y) = h n x (e, 0) + h n x (0, y) := fun n x e y => by
    rw [← map_add]; simp
  have hil : ∀ n x (e : E (n+1+1) x), (h n x (e, 0)).1 = - a n x e := fun n x e => by simp [a]
  refine ⟨g, H, K, fun n => ?_, fun n => ?_, fun n => (hK n).toTotal, fun x hx => ⟨fun n y => ?_, fun n e => ?_, fun n y => ?_⟩⟩
  · obtain ⟨j, rfl⟩ := ex n; rw [hg]; exact (hb j).toTotal
  · obtain ⟨j, rfl⟩ := ex n; rw [hH]; exact (ha j).toTotal
  · obtain ⟨j, rfl⟩ := ex n
    simp only [hg]
    have := congrArg Prod.fst (hhe x hx j (0, y))
    rw [coneD_apply, hin, coneD_apply] at this
    simp only [map_zero, neg_zero, zero_add, hin, Prod.fst_add] at this
    exact (neg_add_eq_zero.1 this).symm
  · obtain ⟨j, rfl⟩ := ex n
    simp only [hg, hH]
    have := congrArg Prod.fst (hhe x hx j (e, 0))
    rw [coneD_apply] at this
    simp only [map_zero, add_zero] at this
    rw [hdec (j+1), ← Prod.mk.eta (p := h j x (e, 0)), coneD_apply, hin] at this
    simp only [Prod.fst_add, hil, map_neg, neg_neg] at this
    rw [eq_sub_iff_add_eq]
    refine Eq.trans ?_ this
    try simp only [map_zero, add_zero]
    abel
  · simp only [hg]
    have := congrArg Prod.snd (hhe x hx n (0, y))
    rw [coneD_apply, hin, coneD_apply] at this
    simp only [map_zero, neg_zero, zero_add, hin, Prod.snd_add] at this
    rw [eq_sub_iff_add_eq, ← add_assoc]
    exact this
end final
end OMA.P_mo_351081_c2

open OMA.S_mo_351081_c2 OMA.P_mo_351081_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_351081_c2.main := by
  intro k hk m X _ _ _ _ _ ME MF _ _ _ _ _ _ E F _ _ _ _ _ _ _ _ _ _ _ _ _ _ dE dF f h1 h2 h3 U hU
  have i1 : ∀ n x, IsTopologicalAddGroup (E n x) := fun n x => fib_group (ME n) (E n) x
  have i2 : ∀ n x, ContinuousSMul ℝ (E n x) := fun n x => fib_smul (ME n) (E n) x
  have i3 : ∀ n x, IsTopologicalAddGroup (F n x) := fun n x => fib_group (MF n) (F n) x
  have i4 : ∀ n x, ContinuousSMul ℝ (F n x) := fun n x => fib_smul (MF n) (F n) x
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin m)) X
  constructor
  · rintro ⟨g, H, K, _, _, _, h⟩ x hx
    exact ⟨_, _, _, h x hx⟩
  · refine forward h1 h2 h3 hU ?_
    rcases hk with rfl | rfl
    · exact pu_zero hU
    · exact pu_top hU
