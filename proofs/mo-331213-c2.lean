import OMAStatements.S_mo_331213_c2

namespace OMA.P_mo_331213_c2

open MeasureTheory Set
open scoped Gradient Laplacian

lemma integrableOn_aux {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {G : X → ℝ} {S K T : Set X} (hG : ContinuousOn G S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hT : MeasurableSet T) (h0 : ∀ x ∈ T \ K, G x = 0) : IntegrableOn G T μ :=
  ((hG.mono hKS).integrableOn_compact hK).of_forall_sdiff_eq_zero hT h0

variable {N : ℕ}

lemma off_support {φ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∉ tsupport φ) : φ x = 0 ∧ fderiv ℝ φ x = 0 ∧ fderiv ℝ (fderiv ℝ φ) x = 0 ∧
      (fderiv ℝ φ) =ᶠ[nhds x] 0 := by
  have h1 : φ =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  have h2 : (fderiv ℝ φ) =ᶠ[nhds x] 0 := by
    have := h1.fderiv (𝕜 := ℝ)
    refine this.trans (Filter.Eventually.of_forall fun y => ?_)
    simp
  have h3 : fderiv ℝ (fderiv ℝ φ) x = 0 := by
    rw [h2.fderiv_eq]; simp
  exact ⟨h1.eq_of_nhds, h2.eq_of_nhds, h3, h2⟩

lemma lap_eq (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    Δ φ x = ∑ i, fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.basisFun (Fin N) ℝ i)
      (EuclideanSpace.basisFun (Fin N) ℝ i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin N) ℝ)]
  simp [iteratedFDeriv_two_apply]

lemma part_int {Ω : Set (EuclideanSpace ℝ (Fin N))} {p : ℝ → ℝ}
    {φ v : EuclideanSpace ℝ (Fin N) → ℝ} (hΩ : IsOpen Ω) (hp : ContDiff ℝ 2 p)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω)
    (hv : DifferentiableOn ℝ v Ω) (hv' : ContinuousOn (fderiv ℝ v) Ω)
    (e : EuclideanSpace ℝ (Fin N)) :
    IntegrableOn (fun x => deriv p (v x) * fderiv ℝ v x e * fderiv ℝ φ x e
      + p (v x) * fderiv ℝ (fderiv ℝ φ) x e e) Ω ∧
    ∫ x in Ω, (deriv p (v x) * fderiv ℝ v x e * fderiv ℝ φ x e
      + p (v x) * fderiv ℝ (fderiv ℝ φ) x e e) = 0 := by
  have hp1 : Continuous (deriv p) := hp.continuous_deriv (by norm_num)
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hφ2 : Continuous (fderiv ℝ (fderiv ℝ φ)) := hφ1.continuous_fderiv (by norm_num)
  have hφ1c := hφ1.continuous
  have hvc := hv.continuousOn
  have hpc := hp.continuous
  have hH : Integrable (fun x => deriv p (v x) * fderiv ℝ v x e * fderiv ℝ φ x e
      + p (v x) * fderiv ℝ (fderiv ℝ φ) x e e) := by
    rw [← integrableOn_univ]
    refine integrableOn_aux (S := Ω) (K := tsupport φ) ?_ hc hs .univ ?_
    · have h1 := hp1.comp_continuousOn hvc
      have h2 := hpc.comp_continuousOn hvc
      have h3 : ContinuousOn (fun x => fderiv ℝ v x e) Ω := hv'.clm_apply continuousOn_const
      have h4 : Continuous (fun x => fderiv ℝ φ x e) := by fun_prop
      have h5 : Continuous (fun x => fderiv ℝ (fderiv ℝ φ) x e e) := by fun_prop
      exact ((h1.mul h3).mul h4.continuousOn).add (h2.mul h5.continuousOn)
    · rintro x ⟨-, hx⟩
      obtain ⟨-, h2, h3, -⟩ := off_support hx
      simp [h2, h3]
  have hF : Integrable (fun x => p (v x) * fderiv ℝ φ x e) := by
    rw [← integrableOn_univ]
    refine integrableOn_aux (S := Ω) (K := tsupport φ) ?_ hc hs .univ ?_
    · have h2 := hpc.comp_continuousOn hvc
      have h4 : Continuous (fun x => fderiv ℝ φ x e) := by fun_prop
      exact h2.mul h4.continuousOn
    · rintro x ⟨-, hx⟩
      obtain ⟨-, h2, h3, -⟩ := off_support hx
      simp [h2]
  have hd : ∀ x, HasLineDerivAt ℝ (fun x => p (v x) * fderiv ℝ φ x e)
      (deriv p (v x) * fderiv ℝ v x e * fderiv ℝ φ x e
        + p (v x) * fderiv ℝ (fderiv ℝ φ) x e e) x e := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hvx : HasFDerivAt v (fderiv ℝ v x) x :=
        ((hv x (hs hx)).differentiableAt (hΩ.mem_nhds (hs hx))).hasFDerivAt
      have hpx : HasDerivAt p (deriv p (v x)) (v x) :=
        (hp.differentiable (by norm_num) _).hasDerivAt
      have h1 := hpx.comp_hasFDerivAt x hvx
      have h2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
        (hφ1.differentiable (by norm_num) x).hasFDerivAt
      have h3 := h2.clm_apply (hasFDerivAt_const e x)
      have h4 := (h1.mul h3).hasLineDerivAt e
      have h5 : deriv p (v x) * fderiv ℝ v x e * fderiv ℝ φ x e
          + p (v x) * fderiv ℝ (fderiv ℝ φ) x e e =
          (((p ∘ v) x • (fderiv ℝ φ x ∘SL (0 : EuclideanSpace ℝ (Fin N) →L[ℝ]
            EuclideanSpace ℝ (Fin N)) + (fderiv ℝ (fderiv ℝ φ) x).flip e) +
            (fderiv ℝ φ x) e • deriv p (v x) • fderiv ℝ v x) e) := by
        simp
        ring
      rw [h5]
      exact h4
    · obtain ⟨-, h2, h3, h4⟩ := off_support hx
      have h5 : (fun x => p (v x) * fderiv ℝ φ x e) =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [h4] with y hy
        simp [hy]
      have h6 := ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq h5).hasLineDerivAt e
      have h7 : deriv p (v x) * fderiv ℝ v x e * fderiv ℝ φ x e
          + p (v x) * fderiv ℝ (fderiv ℝ φ) x e e =
          (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) e := by
        simp [h2, h3]
      rw [h7]
      exact h6
  refine ⟨hH.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
      (f := fun _ : EuclideanSpace ℝ (Fin N) => (1 : ℝ)) (f' := fun _ => (0 : ℝ))
      (g := fun x => p (v x) * fderiv ℝ φ x e)
      (g' := fun x => deriv p (v x) * fderiv ℝ v x e * fderiv ℝ φ x e
        + p (v x) * fderiv ℝ (fderiv ℝ φ) x e e) (v := e) (B := ContinuousLinearMap.mul ℝ ℝ)
      (by simp) (by simpa using hH) (by simpa using hF)
      (fun x _ => by
        simpa using (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).hasLineDerivAt e) (fun x _ => hd x)
    simpa using this
  · intro x hx
    obtain ⟨-, h2, h3, -⟩ := off_support (fun h => hx (hs h))
    simp [h2, h3]

lemma grad_cont {X : Type*} [TopologicalSpace X] {T : Set X}
    {f : X → EuclideanSpace ℝ (Fin N) → ℝ} {g : X → EuclideanSpace ℝ (Fin N)}
    (h : ContinuousOn (fun z => ∇ (f z) (g z)) T) :
    ContinuousOn (fun z => fderiv ℝ (f z) (g z)) T := by
  have := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).continuous.comp_continuousOn h
  refine this.congr fun z _ => ?_
  simp [gradient]

lemma slice {Ω : Set (EuclideanSpace ℝ (Fin N))} {p : ℝ → ℝ}
    {φ v : EuclideanSpace ℝ (Fin N) → ℝ} (hΩ : IsOpen Ω) (hp : ContDiff ℝ 2 p)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω)
    (hv : DifferentiableOn ℝ v Ω) (hv' : ContinuousOn (fun x => ∇ v x) Ω)
    (hA : IntegrableOn (fun x => p (v x) * (-(Δ φ x))) Ω)
    (hD : IntegrableOn (fun x => φ x * deriv (deriv p) (v x) * ‖∇ v x‖ ^ 2) Ω) :
    ∫ x in Ω, inner ℝ (∇ v x) (∇ (fun y => φ y * deriv p (v y)) x) =
      (∫ x in Ω, p (v x) * (-(Δ φ x))) +
        ∫ x in Ω, φ x * deriv (deriv p) (v x) * ‖∇ v x‖ ^ 2 := by
  have hv'' : ContinuousOn (fderiv ℝ v) Ω := grad_cont (f := fun _ => v) (g := fun x => x) hv'
  have key := fun i => part_int hΩ hp hφ hc hs hv hv'' (EuclideanSpace.basisFun (Fin N) ℝ i)
  have hp1 : ContDiff ℝ 1 (deriv p) := hp.deriv' 
  rw [← integral_add hA hD]
  have h0 : ∫ x in Ω, ∑ i, (deriv p (v x) * fderiv ℝ v x (EuclideanSpace.basisFun (Fin N) ℝ i)
      * fderiv ℝ φ x (EuclideanSpace.basisFun (Fin N) ℝ i)
      + p (v x) * fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.basisFun (Fin N) ℝ i)
        (EuclideanSpace.basisFun (Fin N) ℝ i)) = 0 := by
    rw [integral_finsetSum _ fun i _ => (key i).1]
    exact Finset.sum_eq_zero fun i _ => (key i).2
  have hAD : Integrable (fun x => p (v x) * (-(Δ φ x)) +
      φ x * deriv (deriv p) (v x) * ‖∇ v x‖ ^ 2) (volume.restrict Ω) := hA.add hD
  have h00 := integral_add (integrable_finsetSum Finset.univ fun i _ => (key i).1) hAD
  rw [h0, zero_add] at h00
  rw [← h00]
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
  have hvx : HasFDerivAt v (fderiv ℝ v x) x :=
    ((hv x hx).differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt
  have hpx : HasDerivAt (deriv p) (deriv (deriv p) (v x)) (v x) :=
    (hp1.differentiable (by norm_num) _).hasDerivAt
  have hφx : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ.differentiable (by norm_num) x).hasFDerivAt
  have hg : fderiv ℝ (fun y => φ y * deriv p (v y)) x
      = φ x • (deriv (deriv p) (v x) • fderiv ℝ v x) + deriv p (v x) • fderiv ℝ φ x :=
    (hφx.mul (hpx.comp_hasFDerivAt x hvx)).fderiv
  have hin : inner ℝ (∇ v x) (∇ φ x) = ∑ i, fderiv ℝ v x (EuclideanSpace.basisFun (Fin N) ℝ i)
      * fderiv ℝ φ x (EuclideanSpace.basisFun (Fin N) ℝ i) := by
    rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_gradient_left, inner_gradient_right]
    simp
  have hgr : ∇ (fun y => φ y * deriv p (v y)) x
      = φ x • (deriv (deriv p) (v x) • ∇ v x) + deriv p (v x) • ∇ φ x := by
    simp only [gradient, hg, map_add, map_smulₛₗ]
    simp
  beta_reduce
  rw [hgr, lap_eq, Finset.sum_add_distrib, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, hin, real_inner_self_eq_norm_sq, ← Finset.mul_sum]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

end OMA.P_mo_331213_c2

open MeasureTheory Set OMA.P_mo_331213_c2 in
open scoped Gradient Laplacian in
theorem OMA.solution : type_of% @OMA.S_mo_331213_c2.main := by
  intro N Ω δ t p φ u hΩ hδ hp hφ hc hs hu huc hgc
  have hp1 : ContDiff ℝ 1 (deriv p) := hp.deriv'
  have hp2 : Continuous (deriv (deriv p)) := hp1.continuous_deriv (by norm_num)
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hφ2 : Continuous (fderiv ℝ (fderiv ℝ φ)) := hφ1.continuous_fderiv (by norm_num)
  have hΔ : Continuous (fun x => Δ φ x) := by
    simp only [lap_eq]
    fun_prop
  have hΔ0 : ∀ x, x ∉ tsupport φ → Δ φ x = 0 := by
    intro x hx
    rw [lap_eq]
    simp [(off_support hx).2.2.1]
  have hφc := hφ.continuous
  have hA : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin N) => p (u z.1 z.2) * (-(Δ φ z.2)))
      (Icc δ t ×ˢ Ω) :=
    (hp.continuous.comp_continuousOn huc).mul (by fun_prop)
  have hD : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin N) =>
      φ z.2 * deriv (deriv p) (u z.1 z.2) * ‖∇ (u z.1) z.2‖ ^ 2) (Icc δ t ×ˢ Ω) :=
    ((by fun_prop : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin N) => φ z.2) _).mul
      (hp2.comp_continuousOn huc)).mul (hgc.norm.pow 2)
  have hsl : ∀ s ∈ Icc δ t, ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) => (s, x)) Ω ∧
      MapsTo (fun x : EuclideanSpace ℝ (Fin N) => (s, x)) Ω (Icc δ t ×ˢ Ω) :=
    fun s h => ⟨by fun_prop, fun x hx => ⟨h, hx⟩⟩
  have time : ∀ G : ℝ × EuclideanSpace ℝ (Fin N) → ℝ, ContinuousOn G (Icc δ t ×ˢ Ω) →
      (∀ z, z.2 ∉ tsupport φ → G z = 0) →
      IntervalIntegrable (fun s => ∫ x in Ω, G (s, x)) volume δ t := by
    intro G hG h0
    have h1 : IntegrableOn G (Icc δ t ×ˢ Ω) (volume.prod volume) :=
      integrableOn_aux hG (isCompact_Icc.prod hc) (prod_mono le_rfl hs)
        (measurableSet_Icc.prod hΩ.measurableSet)
        (fun z hz => h0 z fun h => hz.2 ⟨hz.1.1, h⟩)
    rw [IntegrableOn, ← Measure.prod_restrict] at h1
    have h2 := h1.integral_prod_left
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hδ]
    exact h2
  have space : ∀ G : ℝ × EuclideanSpace ℝ (Fin N) → ℝ, ContinuousOn G (Icc δ t ×ˢ Ω) →
      (∀ z, z.2 ∉ tsupport φ → G z = 0) → ∀ s ∈ Icc δ t,
      IntegrableOn (fun x => G (s, x)) Ω volume := by
    intro G hG h0 s hst
    exact integrableOn_aux (hG.comp (hsl s hst).1 (hsl s hst).2) hc hs hΩ.measurableSet
      (fun x hx => h0 (s, x) hx.2)
  have hA0 : ∀ z : ℝ × EuclideanSpace ℝ (Fin N), z.2 ∉ tsupport φ →
      p (u z.1 z.2) * (-(Δ φ z.2)) = 0 := fun z hz => by simp [hΔ0 _ hz]
  have hD0 : ∀ z : ℝ × EuclideanSpace ℝ (Fin N), z.2 ∉ tsupport φ →
      φ z.2 * deriv (deriv p) (u z.1 z.2) * ‖∇ (u z.1) z.2‖ ^ 2 = 0 :=
    fun z hz => by simp [(off_support hz).1]
  have main : (∫ s in δ..t, ∫ x in Ω, inner ℝ (∇ (u s) x) (∇ (fun y => φ y * deriv p (u s y)) x)) =
        (∫ s in δ..t, ∫ x in Ω, p (u s x) * (-(Δ φ x))) +
          ∫ s in δ..t, ∫ x in Ω, φ x * deriv (deriv p) (u s x) * ‖∇ (u s) x‖ ^ 2 := by
    rw [← intervalIntegral.integral_add (time _ hA hA0) (time _ hD hD0)]
    refine intervalIntegral.integral_congr fun s hst => ?_
    rw [uIcc_of_le hδ] at hst
    exact slice hΩ hp hφ hc hs (hu s hst) (hgc.comp (hsl s hst).1 (hsl s hst).2)
      (space _ hA hA0 s hst) (space _ hD hD0 s hst)
  refine ⟨main, fun hconv h0 => ?_⟩
  rw [main]
  have hmono : Monotone (deriv p) := by
    have := hconv.monotoneOn_deriv (fun x _ => hp.differentiable (by norm_num) x)
    exact monotoneOn_univ.1 this
  have : 0 ≤ ∫ s in δ..t, ∫ x in Ω, φ x * deriv (deriv p) (u s x) * ‖∇ (u s) x‖ ^ 2 := by
    refine intervalIntegral.integral_nonneg hδ fun s _ => integral_nonneg fun x => ?_
    exact mul_nonneg (mul_nonneg (h0 x) hmono.deriv_nonneg) (by positivity)
  linarith
