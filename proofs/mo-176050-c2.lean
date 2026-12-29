import OMAStatements.S_mo_176050_c2

namespace OMA.P_mo_176050_c2

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace
open OMA.S_mo_176050_c2

variable {d : ℕ} {Ω : Set (E d)}

lemma t_mul {u v : E d → ℝ} (hu : IsTest Ω u) (hv : IsTest Ω v) :
    IsTest Ω (fun x => u x * v x) :=
  ⟨hu.1.mul hv.1, hu.2.1.mul_right, (tsupport_mul_subset_left).trans hu.2.2⟩

lemma t_memLp {u : E d → ℝ} (hu : IsTest Ω u) (p : ENNReal) :
    MemLp u p (volume.restrict Ω) :=
  (hu.1.continuous.memLp_of_hasCompactSupport hu.2.1).restrict _

lemma lap_eq (u : E d → ℝ) : Laplacian.laplacian u = fun x =>
    ∑ i, iteratedFDeriv ℝ 2 u x ![(stdOrthonormalBasis ℝ (E d)) i, (stdOrthonormalBasis ℝ (E d)) i] :=
  InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis u

lemma lap_support (u : E d → ℝ) : Function.support (Laplacian.laplacian u) ⊆ tsupport u := by
  intro x hx
  by_contra h
  apply hx
  have h2 : iteratedFDeriv ℝ 2 u x = 0 := by
    by_contra h3
    exact h (support_iteratedFDeriv_subset 2 h3)
  rw [lap_eq]
  simp [h2]

lemma t_lap {u : E d → ℝ} (hu : IsTest Ω u) : IsTest Ω (Laplacian.laplacian u) := by
  have hs : tsupport (Laplacian.laplacian u) ⊆ tsupport u :=
    closure_minimal (lap_support u) (isClosed_tsupport u)
  refine ⟨?_, hu.2.1.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hu.2.2⟩
  rw [lap_eq]
  refine ContDiff.sum fun i _ => ?_
  have h1 : ContDiff ℝ ∞ (iteratedFDeriv ℝ 2 u) :=
    hu.1.iteratedFDeriv_right le_rfl
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E d) ℝ _).contDiff.comp h1

lemma inner_eq (f : Lp ℝ 2 (volume.restrict Ω)) {u : E d → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) :
    ⟪f, hu.toLp u⟫_ℝ = ∫ x in Ω, f x * u x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [hx]
  simp [mul_comm]

lemma inner_eq' (f g : Lp ℝ 2 (volume.restrict Ω)) :
    ⟪f, g⟫_ℝ = ∫ x in Ω, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [mul_comm]

variable {b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))} {lam : ℕ → ℝ}

lemma sq_summable (f : Lp ℝ 2 (volume.restrict Ω)) : Summable fun k => ⟪b k, f⟫_ℝ ^ 2 := by
  refine (b.summable_inner_mul_inner f f).congr fun k => ?_
  rw [real_inner_comm, sq]

/-- The coefficients of `T u`. -/
lemma coeff (h : IsDirichletEigenbasis Ω b lam) {u : E d → ℝ} (hu : IsTest Ω u) (k : ℕ) :
    ⟪b k, sqrtLap b lam u⟫_ℝ = Real.sqrt (lam k) * ∫ x in Ω, b k x * u x := by
  have hs : Summable fun k => (Real.sqrt (lam k) * ∫ x in Ω, b k x * u x) ^ 2 := by
    have h1 := sq_summable (b := b) ((t_memLp hu 2).toLp u)
    have h2 := sq_summable (b := b) ((t_memLp (t_lap hu) 2).toLp _)
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) (h1.add h2)
    rw [inner_eq, inner_eq, h.eigen k u hu, mul_pow, Real.sq_sqrt (h.nonneg k)]
    have := h.nonneg k
    nlinarith [mul_nonneg (sq_nonneg (∫ x in Ω, b k x * u x)) (sq_nonneg (lam k - 1)),
      mul_nonneg (sq_nonneg (∫ x in Ω, b k x * u x)) this]
  have hm : Memℓp (fun k => Real.sqrt (lam k) * ∫ x in Ω, b k x * u x) 2 := by
    refine memℓp_gen ?_
    refine hs.congr fun k => ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs]
  have hq := (b.hasSum_repr_symm ⟨_, hm⟩).tsum_eq
  have hq' : sqrtLap b lam u = b.repr.symm ⟨_, hm⟩ := hq
  rw [hq', ← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]

/-- `⟨T u, T v⟩ = ⟨-Δ u, v⟩`. -/
lemma TT (h : IsDirichletEigenbasis Ω b lam) {u v : E d → ℝ} (hu : IsTest Ω u) (hv : IsTest Ω v) :
    ∫ x in Ω, sqrtLap b lam u x * sqrtLap b lam v x =
      - ∫ x in Ω, Laplacian.laplacian u x * v x := by
  have e : ∫ x in Ω, Laplacian.laplacian u x * v x =
      ⟪(t_memLp (t_lap hu) 2).toLp _, (t_memLp hv 2).toLp v⟫_ℝ := by
    rw [inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [(t_memLp (t_lap hu) 2).coeFn_toLp] with x hx
    rw [hx]
  rw [e, ← inner_eq', ← b.tsum_inner_mul_inner, ← b.tsum_inner_mul_inner, ← tsum_neg]
  refine tsum_congr fun k => ?_
  rw [real_inner_comm, coeff h hu, coeff h hv, real_inner_comm, inner_eq, inner_eq, h.eigen k u hu]
  linear_combination (∫ x in Ω, b k x * u x) * (∫ x in Ω, b k x * v x) * Real.mul_self_sqrt (h.nonneg k)

/-- `T` is symmetric. -/
lemma Tsymm (h : IsDirichletEigenbasis Ω b lam) {u v : E d → ℝ} (hu : IsTest Ω u)
    (hv : IsTest Ω v) :
    ∫ x in Ω, sqrtLap b lam u x * v x = ∫ x in Ω, sqrtLap b lam v x * u x := by
  rw [← inner_eq _ (t_memLp hv 2), ← inner_eq _ (t_memLp hu 2), ← b.tsum_inner_mul_inner,
    ← b.tsum_inner_mul_inner]
  refine tsum_congr fun k => ?_
  rw [real_inner_comm, coeff h hu, real_inner_comm (b k) (sqrtLap b lam v), coeff h hv,
    inner_eq, inner_eq]
  ring

lemma int1 (f : Lp ℝ 2 (volume.restrict Ω)) {u : E d → ℝ} (hu : IsTest Ω u) :
    Integrable (fun x => f x * u x) (volume.restrict Ω) :=
  (Lp.memLp f).integrable_mul (t_memLp hu 2)

/-- Smooth cutoff functions. -/
lemma cutoff (hΩ : IsOpen Ω) {K : Set (E d)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ χ : E d → ℝ, IsTest Ω χ ∧ ∀ᶠ x in 𝓝ˢ K, χ x = 1 := by
  obtain ⟨L, hL, hKL, hLΩ⟩ := exists_compact_between hK hΩ hKΩ
  obtain ⟨f, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ (E d)) (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hs : tsupport f ⊆ L := by
    refine closure_minimal (fun x hx => ?_) hL.isClosed
    by_contra hxL
    exact hx (h0 x hxL)
  exact ⟨f, ⟨f.contMDiff.contDiff, hL.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hLΩ⟩, h1⟩

/-- The Laplacian of a function that is `‖x - x₀‖²` near `x₀`. -/
lemma lap_sq (hd : 0 < d) (x₀ : E d) {v : E d → ℝ}
    (hv : v =ᶠ[𝓝 x₀] fun x => ‖x - x₀‖ ^ 2) : Laplacian.laplacian v x₀ ≠ 0 := by
  rw [(InnerProductSpace.laplacian_congr_nhds hv).eq_of_nhds, lap_eq]
  have h1 : ∀ x : E d, HasFDerivAt (fun x : E d => ‖x - x₀‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - x₀)) x := by
    intro x
    have := ((hasFDerivAt_id x).sub_const x₀).norm_sq
    refine this.congr_fderiv ?_
    ext y
    simp
  have h2 : fderiv ℝ (fun x : E d => ‖x - x₀‖ ^ 2) = fun x => (2 : ℝ) • innerSL ℝ (x - x₀) :=
    funext fun x => (h1 x).fderiv
  have h3 : HasFDerivAt (fun x : E d => (2 : ℝ) • innerSL ℝ (x - x₀))
      ((2 : ℝ) • (innerSL ℝ : E d →L[ℝ] E d →L[ℝ] ℝ)) x₀ := by
    have h := (((2 : ℝ) • (innerSL ℝ : E d →L[ℝ] E d →L[ℝ] ℝ)).hasFDerivAt (x := x₀)).sub_const
      ((2 : ℝ) • innerSL ℝ x₀)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp only [map_sub, smul_sub, smul_apply]
  have h4 : ∀ i, iteratedFDeriv ℝ 2 (fun x : E d => ‖x - x₀‖ ^ 2) x₀
      ![(stdOrthonormalBasis ℝ (E d)) i, (stdOrthonormalBasis ℝ (E d)) i] = 2 := by
    intro i
    rw [iteratedFDeriv_two_apply, h2, h3.fderiv]
    have h5 : ⟪(stdOrthonormalBasis ℝ (E d)) i, (stdOrthonormalBasis ℝ (E d)) i⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one, one_pow]
    change (2 : ℝ) * ⟪(stdOrthonormalBasis ℝ (E d)) i, (stdOrthonormalBasis ℝ (E d)) i⟫_ℝ = 2
    rw [h5, mul_one]
  simp only [h4]
  simp
  omega

lemma core (hd : 0 < d) (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (h : IsDirichletEigenbasis Ω b lam)
    (DC : ∀ u v w : E d → ℝ, IsTest Ω u → IsTest Ω v → IsTest Ω w →
        ∀ᵐ x ∂(volume.restrict Ω),
          u x * comm b lam v w x - comm b lam v (fun y => u y * w y) x = 0) : False := by
  -- the double commutator identity in weak form
  have A : ∀ u v w z : E d → ℝ, IsTest Ω u → IsTest Ω v → IsTest Ω w → IsTest Ω z →
      (∫ x in Ω, sqrtLap b lam w x * (v x * (u x * z x))) -
        (∫ x in Ω, sqrtLap b lam (fun y => v y * w y) x * (u x * z x)) =
      (∫ x in Ω, sqrtLap b lam (fun y => u y * w y) x * (v x * z x)) -
        (∫ x in Ω, sqrtLap b lam (fun y => v y * (u y * w y)) x * z x) := by
    intro u v w z hu hv hw hz
    rw [← integral_sub (int1 _ (t_mul hv (t_mul hu hz))) (int1 _ (t_mul hu hz)),
      ← integral_sub (int1 _ (t_mul hv hz)) (int1 _ hz)]
    refine integral_congr_ae ?_
    filter_upwards [DC u v w hu hv hw] with x hx
    simp only [OMA.S_mo_176050_c2.comm] at hx
    linear_combination z x * hx
  -- `T` commutes with multiplication by test functions, in weak form
  have B : ∀ v w z : E d → ℝ, IsTest Ω v → IsTest Ω w → IsTest Ω z →
      ∫ x in Ω, sqrtLap b lam w x * (v x * z x) =
        ∫ x in Ω, sqrtLap b lam (fun y => v y * w y) x * z x := by
    intro v w z hv hw hz
    obtain ⟨χ, hχ, hχ1⟩ := cutoff hΩ (hw.2.1.isCompact.union hz.2.1.isCompact)
      (Set.union_subset hw.2.2 hz.2.2)
    have hχ2 := hχ1.self_of_nhdsSet
    have ew : (fun y => w y * χ y) = w := by
      funext y
      by_cases hy : w y = 0
      · simp [hy]
      · rw [hχ2 y (Or.inl (subset_tsupport _ hy)), mul_one]
    have ez : (fun y => z y * χ y) = z := by
      funext y
      by_cases hy : z y = 0
      · simp [hy]
      · rw [hχ2 y (Or.inr (subset_tsupport _ hy)), mul_one]
    have a1 := A w v χ z hw hv hχ hz
    have a2 := A z v χ w hz hv hχ hw
    have ew' : (fun y => v y * (w y * χ y)) = fun y => v y * w y := by
      funext y; rw [congrFun ew y]
    have ez' : (fun y => v y * (z y * χ y)) = fun y => v y * z y := by
      funext y; rw [congrFun ez y]
    rw [ew, ew'] at a1
    rw [ez, ez'] at a2
    have c : ∀ x, w x * z x = z x * w x := fun x => mul_comm _ _
    simp only [c] at a1
    have s1 := Tsymm h hz (t_mul hv hw)
    have s2 := Tsymm h (t_mul hv hz) hw
    linarith
  -- the same almost everywhere
  have C : ∀ v w : E d → ℝ, IsTest Ω v → IsTest Ω w →
      ∀ᵐ x ∂(volume.restrict Ω),
        sqrtLap b lam (fun y => v y * w y) x = v x * sqrtLap b lam w x := by
    intro v w hv hw
    have hl : LocallyIntegrableOn (fun x => sqrtLap b lam w x * v x -
        sqrtLap b lam (fun y => v y * w y) x) Ω volume := by
      refine locallyIntegrableOn_of_locallyIntegrable_restrict ?_
      exact (int1 _ hv).locallyIntegrable.sub ((Lp.memLp _).locallyIntegrable (by norm_num))
    have := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl fun g g1 g2 g3 => by
      have hg : IsTest Ω g := ⟨g1, g2, g3⟩
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun hx' => hx (g3 hx'), zero_smul]]
      have e := B v w g hv hw hg
      rw [← sub_eq_zero, ← integral_sub (int1 _ (t_mul hv hg)) (int1 _ hg)] at e
      rw [← e]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul]
      ring
    rw [ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [this] with x hx hxΩ
    linarith [hx hxΩ]
  -- hence the Laplacian commutes with multiplication by test functions
  have L : ∀ v w z : E d → ℝ, IsTest Ω v → IsTest Ω w → IsTest Ω z →
      ∫ x in Ω, Laplacian.laplacian (fun y => v y * w y) x * z x =
        ∫ x in Ω, Laplacian.laplacian w x * (v x * z x) := by
    intro v w z hv hw hz
    have e1 := TT h (t_mul hv hw) hz
    have e2 := TT h hw (t_mul hv hz)
    have e3 : ∫ x in Ω, sqrtLap b lam (fun y => v y * w y) x * sqrtLap b lam z x =
        ∫ x in Ω, sqrtLap b lam w x * sqrtLap b lam (fun y => v y * z y) x := by
      refine integral_congr_ae ?_
      filter_upwards [C v w hv hw, C v z hv hz] with x h1 h2
      rw [h1, h2]
      ring
    linarith
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hx₀)
  obtain ⟨χ, hχ, hχ1⟩ := cutoff hΩ (isCompact_closedBall x₀ r) hrΩ
  obtain ⟨ζ, hζ, hζ1⟩ := cutoff (Metric.isOpen_ball (x := x₀) (ε := r)) (isCompact_singleton (x := x₀))
    (Set.singleton_subset_iff.2 (Metric.mem_ball_self hr))
  rw [nhdsSet_singleton] at hζ1
  have hsub : tsupport (fun x => ζ x * ‖x - x₀‖ ^ 2) ⊆ Metric.ball x₀ r :=
    (tsupport_mul_subset_left).trans hζ.2.2
  have hv : IsTest Ω (fun x => ζ x * ‖x - x₀‖ ^ 2) :=
    ⟨hζ.1.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ), hζ.2.1.mul_right,
      hsub.trans (Metric.ball_subset_closedBall.trans hrΩ)⟩
  have hlap : Laplacian.laplacian (fun x => ζ x * ‖x - x₀‖ ^ 2) x₀ ≠ 0 := by
    refine lap_sq hd x₀ ?_
    filter_upwards [hζ1] with x hx
    rw [hx, one_mul]
  generalize (fun x => ζ x * ‖x - x₀‖ ^ 2) = v at hsub hv hlap
  have key := L v χ _ hv hχ (t_lap hv)
  have e1 : (fun y => v y * χ y) = v := by
    funext y
    by_cases hy : v y = 0
    · simp [hy]
    · rw [hχ1.self_of_nhdsSet y (Metric.ball_subset_closedBall (hsub (subset_tsupport _ hy))),
        mul_one]
  have e2 : ∀ x, Laplacian.laplacian χ x * (v x * Laplacian.laplacian v x) = 0 := by
    intro x
    by_cases hy : v x = 0
    · simp [hy]
    · have hx : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
        (eventually_nhdsSet_iff_forall.1 hχ1) x
          (Metric.ball_subset_closedBall (hsub (subset_tsupport _ hy)))
      rw [(InnerProductSpace.laplacian_congr_nhds hx).eq_of_nhds,
        InnerProductSpace.laplacian_const]
      simp
  rw [e1] at key
  simp only [e2, integral_zero] at key
  have ht := t_lap hv
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun hx' => hx (ht.2.2 hx'), zero_mul]] at key
  have pos := (ht.1.continuous.mul ht.1.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := volume) ht.2.1.mul_right (fun x => mul_self_nonneg _) (x := x₀)
    (mul_ne_zero hlap hlap)
  exact pos.ne' key

end OMA.P_mo_176050_c2

theorem OMA.solution : type_of% @OMA.S_mo_176050_c2.main := by
  intro d hd Ω hΩ _ hne b lam h
  refine ⟨fun H => ?_, fun H => OMA.P_mo_176050_c2.core hd hΩ hne h H⟩
  refine OMA.P_mo_176050_c2.core hd hΩ hne h fun u v w hu hv hw => ?_
  have huw := OMA.P_mo_176050_c2.t_mul hu hw
  filter_upwards [H v w hv hw, H u w hu hw, H v _ hv huw] with x h1 h2 h3
  simp only [OMA.S_mo_176050_c2.comm]
  rw [h1, h3, h2]
  ring
