import OMAStatements.S_mo_377580

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped Bundle ContDiff ENNReal NNReal Manifold MeasureTheory Topology CompactlySupported
open OMA.S_mo_377580
namespace OMA.R_mo_377580_R1

def H1 : Prop :=
  ∀ (n : ℕ) {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [MeasurableSpace M] [BorelSpace M] [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]
      [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
      [IsContinuousRiemannianBundle (E n) (fun x : M => TangentSpace (𝓡 n) x)]
      [IsRiemannianManifold (𝓡 n) M]
      {S : Set M} {k : ℝ} (hS : MeasurableSet S) (hk : 0 < k)
      (hp : 0 < μH[k] S) (hf : μH[k] S < (∞ : ℝ≥0∞))
      (hd : ∀ᵐ x ∂(μH[k].restrict S),
          ∃ L : ℝ, 0 < L ∧
            Tendsto (fun r : ℝ => (μH[k] (S ∩ Metric.ball x r)).toReal / r ^ k)
              (𝓝[>] 0) (𝓝 L)),
      ∃ m : ℕ, m ≤ n ∧ k = m

def H2 : Prop :=
  ∀ (n m : ℕ) (M : Type) [MetricSpace M] [SecondCountableTopology M]
      [MeasurableSpace M] [BorelSpace M] [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]
      [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
      [IsContinuousRiemannianBundle (E n) (fun x : M => TangentSpace (𝓡 n) x)]
      [IsRiemannianManifold (𝓡 n) M] (S : Set M),
    let η := μH[(m:ℝ)].restrict S
    let X := E n
    let W := fun (u : ℕ → Measure X) (ν : Measure X) =>
      ∀ f : C_c(X, ℝ), Tendsto (fun i => ∫ x, f x ∂u i) atTop (𝓝 (∫ x, f x ∂ν))
    let T := fun (μ ν : Measure X) (x : X) => ν.Regular ∧ ν ≠ 0 ∧ ∃ (r : ℕ → ℝ) (c : ℕ → ℝ≥0∞),
      (∀ i, 0 < r i) ∧ (∀ i, 0 < c i) ∧ (∀ i, c i ≠ ⊤) ∧ Tendsto r atTop (𝓝 0) ∧
      W (fun i => c i • μ.map (fun y => (r i)⁻¹ • (y-x))) ν
    let D := fun (μ : Measure X) (x : X) (r : ℝ) =>
      μ (closedEBall x (ENNReal.ofReal r)) / ENNReal.ofReal ((2*r)^(m:ℝ))
    let L := fun μ x => liminf (D μ x) (𝓝[>] 0)
    let B := fun μ x => limsup (D μ x) (𝓝[>] 0)
    MeasurableSet S → 0 < m → μH[(m:ℝ)] S < ⊤ →
    (∀ᵐ x ∂η, ∃ l : ℝ, 0 < l ∧ Tendsto (fun r : ℝ => (η (ball x r)).toReal / r^m) (𝓝[>] 0) (𝓝 l)) →
    ∀ a : M, ∃ (U : X ≃L[ℝ] X) (Ω : Set M), IsOpen Ω ∧ a ∈ Ω ∧ Ω ⊆ (extChartAt (𝓡 n) a).source ∧
      let μ := (η.restrict Ω).map (U ∘ extChartAt (𝓡 n) a)
      (∀ᵐ x ∂μ, 0 < L μ x ∧ B μ x < ⊤) ∧
      ∀ᵐ x ∂μ, ∃ A : X ≃L[ℝ] X, let ρ := μ.map A
        (0 < L ρ (A x) ∧ L ρ (A x) = B ρ (A x) ∧ B ρ (A x) < ⊤) ∧
        ∀ ν, T ρ ν (A x) → 0 < (m:ℝ) ∧ ν.Regular ∧ ν ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧
          ∀ y ∈ ν.support, ∀ r : ℝ, 0 < r → ν (closedBall y r) = ENNReal.ofReal (c * r^(m:ℝ))

def H3 : Prop :=
  ∀ n m : ℕ, 0 < m → m ≤ n →
    let X := E n
    let P := {V : Submodule ℝ X // Module.finrank ℝ V = m}
    let F := fun ν : Measure X => ∃ V : P, ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ν = c • μH[(m:ℝ)].restrict (V.1 : Set X)
    let W := fun (u : ℕ → Measure X) (ν : Measure X) =>
      ∀ f : C_c(X, ℝ), Tendsto (fun i => ∫ x, f x ∂u i) atTop (𝓝 (∫ x, f x ∂ν))
    let T := fun (μ ν : Measure X) (x : X) => ν.Regular ∧ ν ≠ 0 ∧ ∃ (r : ℕ → ℝ) (c : ℕ → ℝ≥0∞),
      (∀ i, 0 < r i) ∧ (∀ i, 0 < c i) ∧ (∀ i, c i ≠ ⊤) ∧ Tendsto r atTop (𝓝 0) ∧
      W (fun i => c i • μ.map (fun y => (r i)⁻¹ • (y-x))) ν
    let D := fun (μ : Measure X) (x : X) (r : ℝ) =>
      μ (closedEBall x (ENNReal.ofReal r)) / ENNReal.ofReal ((2*r)^(m:ℝ))
    let L := fun μ x => liminf (D μ x) (𝓝[>] 0)
    let B := fun μ x => limsup (D μ x) (𝓝[>] 0)
    ∀ μ : Measure X, IsFiniteMeasure μ → (∀ᵐ x ∂μ, ∃ A : X ≃L[ℝ] X, let ρ := μ.map A
        (0 < L ρ (A x) ∧ L ρ (A x) = B ρ (A x) ∧ B ρ (A x) < ⊤) ∧
        ∀ ν, T ρ ν (A x) → 0 < (m:ℝ) ∧ ν.Regular ∧ ν ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧
          ∀ y ∈ ν.support, ∀ r : ℝ, 0 < r → ν (closedBall y r) = ENNReal.ofReal (c * r^(m:ℝ))) →
      ∀ᵐ x ∂μ, ∀ ν, T μ ν x → F ν

def H4 : Prop :=
  ∀ n m : ℕ, 0 < m → m ≤ n →
    let X := E n
    let P := {V : Submodule ℝ X // Module.finrank ℝ V = m}
    let F := fun ν : Measure X => ∃ V : P, ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ν = c • μH[(m:ℝ)].restrict (V.1 : Set X)
    let W := fun (u : ℕ → Measure X) (ν : Measure X) =>
      ∀ f : C_c(X, ℝ), Tendsto (fun i => ∫ x, f x ∂u i) atTop (𝓝 (∫ x, f x ∂ν))
    let T := fun (μ ν : Measure X) (x : X) => ν.Regular ∧ ν ≠ 0 ∧ ∃ (r : ℕ → ℝ) (c : ℕ → ℝ≥0∞),
      (∀ i, 0 < r i) ∧ (∀ i, 0 < c i) ∧ (∀ i, c i ≠ ⊤) ∧ Tendsto r atTop (𝓝 0) ∧
      W (fun i => c i • μ.map (fun y => (r i)⁻¹ • (y-x))) ν
    let D := fun (μ : Measure X) (x : X) (r : ℝ) =>
      μ (closedEBall x (ENNReal.ofReal r)) / ENNReal.ofReal ((2*r)^(m:ℝ))
    let L := fun μ x => liminf (D μ x) (𝓝[>] 0)
    let B := fun μ x => limsup (D μ x) (𝓝[>] 0)
    ∀ μ : Measure X, IsFiniteMeasure μ →
      (∀ᵐ x ∂μ, 0 < L μ x ∧ B μ x < ⊤) →
      (∀ᵐ x ∂μ, ∀ ν, T μ ν x → F ν) →
      ∃ e : ℕ → OpenPartialHomeomorph X X,
        (∀ i, ContDiffOn ℝ 1 (e i) (e i).source ∧ ContDiffOn ℝ 1 (e i).symm (e i).target) ∧
        ∀ᵐ y ∂μ, ∃ i, y ∈ (e i).source ∧ ∀ j : Fin n, m ≤ j.val → (e i y) j = 0

open OMA
private theorem full_dimensional (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (E n) M] : IsC1Submanifold n M n univ := by
  refine ⟨le_rfl, fun x _ => ?_⟩
  let e := extChartAt (𝓡 n) x
  refine ⟨e.source, e.target, e.target, id, id, isOpen_extChartAt_source x,
    mem_extChartAt_source x, Subset.rfl, isOpen_extChartAt_target x,
    isOpen_extChartAt_target x, e.image_source_eq_target, contDiffOn_id, contDiffOn_id,
    fun _ hu => ⟨hu, rfl⟩, fun _ hw => ⟨hw, rfl⟩, ?_⟩
  rw [univ_inter, image_id, e.image_source_eq_target]
  exact Set.ext fun w => ⟨fun hw => ⟨hw, fun j hj => (j.isLt.not_ge hj).elim⟩, And.left⟩

-- 还需处理正余维中整数维的覆盖问题。
section
variable {n m : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]

set_option maxHeartbeats 800000 in
theorem lift_slice (hm : m ≤ n) (a : M) (A : E n ≃L[ℝ] E n)
    {Ω : Set M} (hΩ : IsOpen Ω) (hs : Ω ⊆ (extChartAt (𝓡 n) a).source)
    (e : OpenPartialHomeomorph (E n) (E n))
    (he : ContDiffOn ℝ 1 e e.source) (he' : ContDiffOn ℝ 1 e.symm e.target) :
    let f := A ∘ extChartAt (𝓡 n) a
    IsC1Submanifold n M m {y | y ∈ Ω ∧ f y ∈ e.source ∧
      ∀ j : Fin n, m ≤ j.val → e (f y) j = 0} := by
  let b := extChartAt (𝓡 n) a
  let f := A ∘ b
  have hf : ContinuousOn f Ω := A.continuous.comp_continuousOn ((continuousOn_extChartAt a).mono hs)
  refine ⟨hm, ?_⟩
  rintro x ⟨hx,hfx,-⟩
  let c := extChartAt (𝓡 n) x
  let U := (Ω ∩ f ⁻¹' e.source) ∩ c.source
  let V := c '' U
  let W := e '' (f '' U)
  let Φ := e ∘ A ∘ b ∘ c.symm
  let Ψ := c ∘ b.symm ∘ A.symm ∘ e.symm
  have hU : IsOpen U :=
    (hf.isOpen_inter_preimage hΩ e.open_source).inter (isOpen_extChartAt_source x)
  have hUb : U ⊆ b.source := fun _ hy => hs hy.1.1
  have hUc : U ⊆ c.source := inter_subset_right
  have hUf : f '' U ⊆ e.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact hy.1.2
  have hV : IsOpen V := (chartAt (E n) x).isOpen_image_of_subset_source hU (by
    rw [← extChartAt_source (𝓡 n) x]; exact hUc)
  have hW : IsOpen W := by
    apply e.isOpen_image_of_subset_source _ hUf
    rw [show f = A ∘ b from rfl, image_comp]
    exact A.isOpenMap _ ((chartAt (E n) a).isOpen_image_of_subset_source hU (by
      rw [← extChartAt_source (𝓡 n) a]; exact hUb))
  have feq (y : M) (hy : y ∈ U) : Φ (c y) = e (f y) := by
    change e (A (b (c.symm (c y)))) = _
    rw [c.left_inv (hUc hy)]
    rfl
  have geq (y : M) (hy : y ∈ U) : Ψ (e (f y)) = c y := by
    change c (b.symm (A.symm (e.symm (e (A (b y)))))) = _
    rw [e.left_inv (show A (b y) ∈ e.source from hy.1.2), A.symm_apply_apply, b.left_inv (hUb hy)]
  refine ⟨U,V,W,Φ,Ψ,hU,⟨⟨hx,hfx⟩,mem_extChartAt_source x⟩,hUc,hV,hW,rfl,?_,?_,?_,?_,?_⟩
  · have hbc : ContDiffOn ℝ 1 (b ∘ c.symm) V := by
      apply (contDiffOn_ext_coord_change (I := 𝓡 n) (n := 1) a x).mono
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨c.map_source (hUc hy), show c.symm (c y) ∈ b.source by
        rw [c.left_inv (hUc hy)]; exact hUb hy⟩
    refine he.comp (A.contDiff.comp_contDiffOn hbc) ?_
    rintro _ ⟨y,hy,rfl⟩
    change A (b (c.symm (c y))) ∈ e.source
    rw [c.left_inv (hUc hy)]
    exact hy.1.2
  · have hw : W ⊆ e.target := image_subset_iff.mpr (fun _ hy => e.map_source (hUf hy))
    refine (contDiffOn_ext_coord_change (I := 𝓡 n) (n := 1) x a).comp
      (A.symm.contDiff.comp_contDiffOn (he'.mono hw)) ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    change A.symm (e.symm (e (A (b y)))) ∈ (b.symm.trans c).source
    rw [e.left_inv (show A (b y) ∈ e.source from hy.1.2), A.symm_apply_apply]
    exact ⟨b.map_source (hUb hy), show b.symm (b y) ∈ c.source by
      rw [b.left_inv (hUb hy)]; exact hUc hy⟩
  · rintro _ ⟨y,hy,rfl⟩
    rw [feq y hy]
    exact ⟨⟨_, ⟨y, hy, rfl⟩, rfl⟩, geq y hy⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [geq y hy]
    exact ⟨⟨y, hy, rfl⟩, feq y hy⟩
  · ext w
    constructor
    · rintro ⟨_, ⟨y, ⟨hy, hu⟩, rfl⟩, rfl⟩
      change Φ (c y) ∈ _
      rw [feq y hu]
      exact ⟨⟨_,⟨y,hu,rfl⟩,rfl⟩,hy.2.2⟩
    · rintro ⟨⟨_,⟨y,hy,rfl⟩,rfl⟩,h⟩
      exact ⟨c y,⟨y,⟨⟨hy.1.1,hy.1.2,h⟩,hy⟩,rfl⟩,feq y hy⟩

end

set_option maxHeartbeats 1400000 in
theorem patch_cover (push : H2) (flat : H3) (graphs : H4)
    {n m : ℕ} (hp : 0 < m) (hlt : m < n)
    {M : Type} [MetricSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (E n) (fun x : M => TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M]
    {S : Set M} (hS : MeasurableSet S) (hf : μH[(m:ℝ)] S < ⊤)
    (hd : ∀ᵐ x ∂μH[(m:ℝ)].restrict S, ∃ L : ℝ, 0 < L ∧
      Tendsto (fun r : ℝ => ((μH[(m:ℝ)].restrict S) (ball x r)).toReal / r ^ m)
        (𝓝[>] 0) (𝓝 L)) (a : M) :
    ∃ Ω ∈ 𝓝 a, ∃ C : ℕ → Set M, (∀ i, IsC1Submanifold n M m (C i)) ∧
      ∀ᵐ x ∂μH[(m:ℝ)].restrict S, x ∈ Ω → ∃ i, x ∈ C i := by
  let μ := μH[(m:ℝ)].restrict S
  haveI : IsFiniteMeasure μ := ⟨by simpa [μ] using hf⟩
  obtain ⟨A,Ω,hopen,ha,hsub,hb,hu⟩ := push n m M S hS hp hf hd a
  let f := A ∘ extChartAt (𝓡 n) a
  have hfm : ContinuousOn f Ω :=
    A.continuous.comp_continuousOn ((continuousOn_extChartAt a).mono hsub)
  let ν := (μ.restrict Ω).map f
  obtain ⟨e,he,hcov⟩ := graphs n m hp hlt.le ν inferInstance hb
    (flat n m hp hlt.le ν inferInstance hu)
  let C (i : ℕ) := {y | y ∈ Ω ∧ f y ∈ (e i).source ∧
    ∀ j : Fin n, m ≤ j.val → e i (f y) j = 0}
  refine ⟨Ω,hopen.mem_nhds ha,C,fun i => lift_slice hlt.le a A hopen hsub (e i)
    (he i).1 (he i).2, ?_⟩
  apply (ae_restrict_iff' hopen.measurableSet).mp
  filter_upwards [ae_of_ae_map (hfm.aemeasurable hopen.measurableSet) hcov,
    ae_restrict_mem hopen.measurableSet] with x hx hxΩ
  exact hx.imp fun _ hi => ⟨hxΩ,hi⟩

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_377580.main := by
  intro integer_dimension push flat graphs
  intro n M _ _ _ _ _ _ _ _ _ _ _ S k hS hk hp hf hd
  obtain ⟨m,hm,rfl⟩ := integer_dimension n hS hk hp hf hd
  refine ⟨⟨m,rfl⟩,fun j hj => ?_⟩
  have hj' : j = m := Nat.cast_injective hj.symm
  subst j
  rcases hm.eq_or_lt with rfl|hlt
  · exact ⟨fun _ => univ, fun _ => full_dimensional _ _, by rw [iUnion_const, diff_univ, measure_empty]⟩
  have hpos : 0 < m := by exact_mod_cast hk
  let μ := μH[(m:ℝ)].restrict S
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hf⟩
  have hd' : ∀ᵐ x ∂μ, ∃ L : ℝ, 0 < L ∧
      Tendsto (fun r : ℝ => (μ (ball x r)).toReal / r ^ m) (𝓝[>] 0) (𝓝 L) := by
    simpa only [μ, Measure.restrict_apply measurableSet_ball, inter_comm _ S, Real.rpow_natCast] using hd
  choose Ω hΩ C hC hgood using patch_cover push flat graphs hpos hlt hS hf hd'
  obtain ⟨T,hT,hcover⟩ := TopologicalSpace.countable_cover_nhds hΩ
  have key (x : M) : ∃ i : T, x ∈ Ω i := by
    have hx : x ∈ ⋃ y ∈ T, Ω y := hcover.symm ▸ mem_univ x
    obtain ⟨y,hy⟩ := mem_iUnion.mp hx
    obtain ⟨hy',h⟩ := mem_iUnion.mp hy
    exact ⟨⟨y,hy'⟩,h⟩
  have : Nonempty T := ⟨(key (Classical.arbitrary M)).choose⟩
  have : Countable T := hT.to_subtype
  obtain ⟨g,hg'⟩ := exists_surjective_nat (T × ℕ)
  let F (i : ℕ) := C (g i).1 (g i).2
  refine ⟨F,fun i => hC _ _, ?_⟩
  have hall : ∀ᵐ x ∂μ, x ∈ ⋃ i, F i := by
    filter_upwards [ae_all_iff.mpr (fun i : T => hgood i)] with x hx
    obtain ⟨a,ha⟩ := key x
    obtain ⟨j,hj⟩ := hx a ha
    obtain ⟨i,hi⟩ := hg' (a,j)
    exact mem_iUnion.mpr ⟨i, by unfold F; rw [hi]; exact hj⟩
  have hz : μ (⋃ i, F i)ᶜ = 0 := hall
  unfold μ at hz
  rw [Measure.restrict_apply' hS, inter_comm] at hz
  exact hz

end OMA.R_mo_377580_R1
