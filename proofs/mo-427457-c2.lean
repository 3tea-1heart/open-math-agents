import OMAStatements.S_mo_427457_c2
open scoped ContDiff Manifold Convolution Topology
open MeasureTheory OMA.S_mo_427457_c2

namespace OMA.P_mo_427457_c2


lemma param_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun z => ∫ t in (0:ℝ)..1, F (z, t)) := by
  let ρ : ContDiffBump (0:ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  let f : ℝ → ℝ := Set.indicator (Set.Ioc 0 1) (fun _ => 1)
  let g : E → ℝ → ℝ := fun z u => ρ u * F (z, -u)
  have hf : LocallyIntegrable f volume := by
    apply Integrable.locallyIntegrable
    rw [integrable_indicator_iff measurableSet_Ioc]
    simp
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := by
    have h1 : ContDiff ℝ ∞ (fun p : E × ℝ => ρ p.2) := ρ.contDiff.comp contDiff_snd
    exact h1.mul (hF.comp (contDiff_fst.prodMk contDiff_snd.neg))
  have key := contDiffOn_convolution_right_with_param (𝕜 := ℝ) (n := ⊤) (f := f) (g := g)
    (μ := volume) (ContinuousLinearMap.mul ℝ ℝ) (s := Set.univ) (k := Metric.closedBall 0 3)
    isOpen_univ (isCompact_closedBall 0 3)
    (by
      intro p x _ hx
      have : ρ x = 0 := ρ.zero_of_le_dist (by
        simp only [Metric.mem_closedBall, not_le] at hx
        exact hx.le)
      simp [g, this]) hf hg.contDiffOn
  rw [Set.univ_prod_univ, contDiffOn_univ] at key
  have h2 := key.comp (contDiff_id.prodMk (contDiff_const (c := (0:ℝ))) : ContDiff ℝ ∞ (fun z : E => (z, (0:ℝ))))
  convert h2 using 1
  funext z
  simp only [Function.comp, convolution_def, id]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Set.Ioc (0:ℝ) 1
  · have : ρ (-t) = 1 := ρ.one_of_mem_closedBall (by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_neg, Real.norm_eq_abs]
      rw [abs_of_pos ht.1]; exact ht.2.trans one_le_two)
    simp [f, g, ht, this]
  · simp [f, ht]

lemma hadamard {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ) (hG : ContDiff ℝ ∞ G)
    (a : EuclideanSpace ℝ (Fin n)) :
    ∃ h : Fin n → EuclideanSpace ℝ (Fin n) → ℝ, (∀ i, ContDiff ℝ ∞ (h i)) ∧
      (∀ i, h i a = fderiv ℝ G a (EuclideanSpace.single i 1)) ∧
      ∀ z, G z = G a + ∑ i, (z i - a i) * h i z := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  have hF : ∀ v, ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      fderiv ℝ G (a + p.2 • (p.1 - a)) v) := fun v =>
    (hd.comp (by fun_prop)).clm_apply contDiff_const
  refine ⟨fun i z => ∫ t in (0:ℝ)..1, fderiv ℝ G (a + t • (z - a)) (EuclideanSpace.single i 1),
    fun i => param_smooth _ (hF _), fun i => by simp, fun z => ?_⟩
  have h1 : ∫ t in (0:ℝ)..1, fderiv ℝ G (a + t • (z - a)) (z - a) = G z - G a := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun t : ℝ => G (a + t • (z - a)))
      (f' := fun t => fderiv ℝ G (a + t • (z - a)) (z - a)) (by
        intro t _
        have h := (hG.differentiable (by simp) (a + t • (z - a))).hasFDerivAt
        have h2 : HasDerivAt (fun t : ℝ => a + t • (z - a)) (z - a) t := by
          simpa using ((hasDerivAt_id t).smul_const (z - a)).const_add a
        exact h.comp_hasDerivAt t h2)
      (((hF (z - a)).continuous.comp (by fun_prop : Continuous fun t : ℝ => (z, t))).intervalIntegrable _ _)
    simpa using this
  have h2 : z - a = ∑ i, (z i - a i) • (EuclideanSpace.single i (1:ℝ) : EuclideanSpace ℝ (Fin n)) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h3 : ∀ t : ℝ, fderiv ℝ G (a + t • (z - a)) (z - a) =
      ∑ i, (z i - a i) * fderiv ℝ G (a + t • (z - a)) (EuclideanSpace.single i 1) := by
    intro t
    have h4 := congrArg (fderiv ℝ G (a + t • (z - a))) h2
    rw [map_sum] at h4
    simpa only [map_smul, smul_eq_mul] using h4
  simp_rw [h3] at h1
  rw [intervalIntegral.integral_finsetSum] at h1
  · simp_rw [intervalIntegral.integral_const_mul] at h1
    linarith
  · intro i _
    exact (((hF _).continuous.comp (by fun_prop : Continuous fun t : ℝ => (z, t))).const_smul (z i - a i)).intervalIntegrable _ _

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

lemma local_deriv [T2Space M] [IsManifold (𝓡 n) ∞ M] (x : M) (D : Smooth n M →ₗ[ℝ] ℝ)
    (hD : ∀ u v : Smooth n M, D (u * v) = D u * v x + u x * D v)
    (g g' : Smooth n M) (h : ∀ᶠ y in 𝓝 x, g y = g' y) : D g = D g' := by
  obtain ⟨ψ, -, hψ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.1 h
  let ψ' : Smooth n M := ⟨ψ, ψ.contMDiff⟩
  have h1 : (g - g') * ψ' = 0 := by
    ext y
    change (g y - g' y) * ψ y = 0
    by_cases hy : y ∈ tsupport ψ
    · have : g y = g' y := hψ hy
      simp [this]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have h2 := hD (g - g') ψ'
  have h3 : ψ' x = 1 := ψ.eq_one
  have h4 : (g - g') x = 0 := by
    change g x - g' x = 0
    rw [h.self_of_nhds, sub_self]
  rw [h1, h3, h4, map_zero, map_sub] at h2
  linarith

lemma mfderiv_formula [IsManifold (𝓡 n) ∞ M] (x : M) (g : Smooth n M)
    (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ∀ᶠ z in 𝓝 (extChartAt (𝓡 n) x x), g ((extChartAt (𝓡 n) x).symm z) = G z) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) g x = fderiv ℝ G (extChartAt (𝓡 n) x x) := by
  have hg : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) g x := (g.contMDiff.mdifferentiable (by simp)) x
  rw [hg.mfderiv]
  have : Set.range (𝓡 n) = Set.univ := by simp
  rw [this, fderivWithin_univ]
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [h] with z hz
  exact hz

lemma coords [T2Space M] [IsManifold (𝓡 n) ∞ M] (x : M) :
    ∃ f : Fin n → Smooth n M, (∀ i, mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (f i) x ≠ 0) ∧
      ∀ g : Smooth n M, ∃ c : Fin n → ℝ, (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) g x = 0 → ∀ i, c i = 0) ∧
        ∀ D : Smooth n M →ₗ[ℝ] ℝ, (∀ u v : Smooth n M, D (u * v) = D u * v x + u x * D v) →
          D g = ∑ i, c i * D (f i) := by
  let φ := extChartAt (𝓡 n) x
  let a := φ x
  obtain ⟨χ, -, -⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.1
    (Filter.univ_mem : Set.univ ∈ 𝓝 x)
  have hL : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ u →
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => χ y • u (φ y)) := fun u hu =>
    χ.contMDiff_smul (hu.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt)
  let L : (u : EuclideanSpace ℝ (Fin n) → ℝ) → ContDiff ℝ ∞ u → Smooth n M := fun u hu => ⟨_, hL u hu⟩
  have hLe : ∀ u hu, ∀ᶠ y in 𝓝 x, L u hu y = u (φ y) := by
    intro u hu
    filter_upwards [χ.eventuallyEq_one] with y hy
    change χ y • u (φ y) = _
    simp [hy]
  have hLx : ∀ u hu, L u hu x = u a := fun u hu => (hLe u hu).self_of_nhds
  have hc : ∀ i : Fin n, ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) => z i - a i) := by
    intro i; fun_prop
  have hsymm : Filter.Tendsto φ.symm (𝓝 a) (𝓝 x) := by
    have := (continuousAt_extChartAt_symm (I := 𝓡 n) x).tendsto
    rwa [extChartAt_to_inv] at this
  have htar : φ.target ∈ 𝓝 a := extChartAt_target_mem_nhds x
  refine ⟨fun i => L _ (hc i), fun i h0 => ?_, fun g => ?_⟩
  · have h1 := mfderiv_formula x (L _ (hc i)) (fun z => z i - a i) (by
      filter_upwards [hsymm.eventually (hLe _ (hc i)), htar] with z hz hz2
      rw [hz, φ.right_inv hz2])
    rw [h0] at h1
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => z i - a i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (φ x) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.sub_const _
    rw [h2.fderiv] at h1
    have h3 := congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => T (EuclideanSpace.single i 1)) h1
    have h4 : (0:ℝ) = 1 := h3.trans (by simp)
    exact zero_ne_one h4
  · obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 htar
    let ρ : ContDiffBump a := ⟨r / 4, r / 2, by positivity, by linarith⟩
    let G : EuclideanSpace ℝ (Fin n) → ℝ := fun z => ρ z * g (φ.symm z)
    have hG : ContDiff ℝ ∞ G := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : z ∈ φ.target
      · have h1 : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun z => g (φ.symm z)) φ.target :=
          g.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)
        have h2 : ContDiffAt ℝ ∞ (fun z => g (φ.symm z)) z :=
          (contMDiffOn_iff_contDiffOn.1 h1).contDiffAt ((isOpen_extChartAt_target x).mem_nhds hz)
        exact ρ.contDiffAt.mul h2
      · have h1 : z ∉ tsupport ρ := by
          intro h
          rw [ρ.tsupport_eq] at h
          exact hz (hrs (Metric.closedBall_subset_ball (by change r / 2 < r; linarith) h))
        have h2 : G =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds h1] with w hw
          simp [G, image_eq_zero_of_notMem_tsupport hw]
        exact contDiffAt_const.congr_of_eventuallyEq h2
    have hGe : ∀ᶠ z in 𝓝 a, g (φ.symm z) = G z := by
      filter_upwards [ρ.eventuallyEq_one] with z hz
      simp [G, hz]
    obtain ⟨h, hh, hha, hhG⟩ := hadamard G hG a
    refine ⟨fun i => h i a, fun h0 i => ?_, fun D hD => ?_⟩
    · have h1 := mfderiv_formula x g G hGe
      rw [h0] at h1
      change h i a = 0
      rw [hha i]
      exact (congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => T (EuclideanSpace.single i 1)) h1).symm
    · have hone : D 1 = 0 := by
        have := hD 1 1
        have h1 : (1 : Smooth n M) x = 1 := rfl
        rw [h1, mul_one] at this
        linarith
      have h1 : D g = D ((G a) • (1 : Smooth n M) + ∑ i, L _ (hc i) * L _ (hh i)) := by
        apply local_deriv x D hD
        have hcont : Filter.Tendsto φ (𝓝 x) (𝓝 a) := continuousAt_extChartAt (I := 𝓡 n) x
        have e1 : ∀ᶠ y in 𝓝 x, ∀ i, L _ (hc i) y = φ y i - a i :=
          Filter.eventually_all.2 fun i => hLe _ (hc i)
        have e2 : ∀ᶠ y in 𝓝 x, ∀ i, L _ (hh i) y = h i (φ y) :=
          Filter.eventually_all.2 fun i => hLe _ (hh i)
        filter_upwards [hcont.eventually hGe, e1, e2, extChartAt_source_mem_nhds (I := 𝓡 n) x]
          with y h1 h2 h3 h4
        rw [φ.left_inv h4, hhG] at h1
        have : ((G a) • (1 : Smooth n M) + ∑ i, L _ (hc i) * L _ (hh i) : Smooth n M) y
            = G a + ∑ i, L _ (hc i) y * L _ (hh i) y := by
          rw [ContMDiffMap.coe_add, Pi.add_apply]
          congr 1
          · change G a • (1:ℝ) = _
            simp
          · exact map_sum (ContMDiffMap.evalRingHom y : Smooth n M →+* ℝ) _ _
        rw [this, h1]
        simp_rw [h2, h3]
      rw [h1, map_add, map_smul, hone, smul_zero, zero_add, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have aux : ∀ p q q' r s : ℝ, q = q' → r = 0 → p * q + r * s = q' * p := by
        intro p q q' r s h1 h2
        rw [h1, h2]; ring
      exact (hD _ _).trans (aux _ _ _ _ _ (hLx _ (hh i)) ((hLx _ (hc i)).trans (sub_self _)))

lemma poly_zero (n : ℕ) (c : Fin n → ℝ) (h : ∀ t : ℝ, ∑ i : Fin n, t ^ (i:ℕ) * c i = 0) (i : Fin n) : c i = 0 := by
  have h1 : (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i:ℕ)) = (0 : Polynomial ℝ) := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← h t]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have h2 := congrArg (fun p => Polynomial.coeff p (i:ℕ)) h1
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj] using h2

end OMA.P_mo_427457_c2

open OMA.P_mo_427457_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_427457_c2.main := by
  intro n M _ _ _ _ _ _ B₀ hn hP hN hall
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨f, hf, hfg⟩ := coords (n := n) x
  let H : TimeSmooth n M := ⟨fun p => ∑ i : Fin n, p.2 ^ (i:ℕ) * f i p.1, by
    apply ContMDiff.sum
    intro i _
    exact ((contDiff_id.pow (i:ℕ)).contMDiff.comp contMDiff_snd).mul ((f i).contMDiff.comp contMDiff_fst)⟩
  obtain ⟨K, B, hB, -, hE⟩ := hall H
  have hs : ∀ t, slice H t = ∑ i : Fin n, t ^ (i:ℕ) • f i := by
    intro t
    ext y
    change ∑ i : Fin n, t ^ (i:ℕ) * f i y = _
    exact (map_sum (ContMDiffMap.evalRingHom y : Smooth n M →+* ℝ)
      (fun i : Fin n => t ^ (i:ℕ) • f i) Finset.univ).symm
  let ev : Smooth n M →ₗ[ℝ] ℝ :=
    { toFun := fun g => g x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hev : ∀ g : Smooth n M, ev g = g x := fun _ => rfl
  have hexp : ∀ t g, (B t K g) x = ∑ i : Fin n, t ^ (i:ℕ) * (B₀ (f i) g) x := by
    intro t g
    rw [← hE, hs, ← hev, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, map_smul, hev, smul_eq_mul]
  have hder : ∀ A : Smooth n M →ₗ[ℝ] Smooth n M →ₗ[ℝ] Smooth n M, IsPoisson A → ∀ u v w : Smooth n M,
      (A u (v * w)) x = (A u v) x * w x + v x * (A u w) x := by
    intro A hA u v w
    rw [hA.leibniz]; rfl
  have hanti : ∀ A : Smooth n M →ₗ[ℝ] Smooth n M →ₗ[ℝ] Smooth n M, IsPoisson A → ∀ u v : Smooth n M,
      (A u v) x = -(A v u) x := by
    intro A hA u v
    rw [hA.antisymm]; rfl
  -- `K` commutes with every `f i` at `x`
  have h1 : ∀ i, (B₀ (f i) K) x = 0 := poly_zero n _ fun t => by
    rw [← hexp]
    have := hanti (B t) (hB t) K K
    linarith
  -- so the differential of `K` vanishes at `x`
  have h2 : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) K x = 0 := by
    by_contra h
    obtain ⟨g, hg⟩ := hN K x h
    obtain ⟨c, -, hc⟩ := hfg g
    apply hg
    have := hc (ev ∘ₗ B₀ K) (hder B₀ hP K)
    simp only [LinearMap.comp_apply, hev] at this
    rw [this]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hanti B₀ hP, h1]; simp
  -- so all brackets of `K` vanish at `x`
  have h3 : ∀ t g, (B t K g) x = 0 := by
    intro t g
    obtain ⟨c, hc0, hc⟩ := hfg K
    have := hc (ev ∘ₗ B t g) (hder (B t) (hB t) g)
    simp only [LinearMap.comp_apply, hev] at this
    rw [hanti (B t) (hB t), this]
    simp [hc0 h2]
  obtain ⟨g, hg⟩ := hN (f ⟨0, hn⟩) x (hf _)
  exact hg (poly_zero n (fun i => (B₀ (f i) g) x) (fun t => by rw [← hexp, h3]) ⟨0, hn⟩)
