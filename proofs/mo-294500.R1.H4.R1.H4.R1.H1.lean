import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_294500_R1_H4_R1_H4_R1.H1` (Zygmund's 1974 `n = 2` Fourier restriction theorem).

We decompose the super-Stein-Tomas `n = 2` restriction estimate (`6/5 < p < 4/3`, `1 ≤ q < 2`,
`3(1 - p⁻¹) ≤ q⁻¹`) into three independent components:
- `H1`: 1D Hardy-Littlewood-Sobolev bilinear inequality for general `0 < α < 1`.
- `H2`: 2D Hausdorff-Young inequality for `1 < r' < 2`.
- `H3`: single-arc Zygmund `L^{p'}` extension estimate from 1D HLS and 2D Hausdorff-Young.
-/

namespace OMA.R_mo_294500_R1_H4_R1_H4_R1_H1_R1

open OMA.S_mo_294500 MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform Topology

private noncomputable def lowerTriEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E →L[ℝ] ℝ) {b : ℝ} (hb : b ≠ 0) : (E × ℝ) ≃L[ℝ] (E × ℝ) where
  toFun p := (p.1, a p.1 + b * p.2)
  invFun p := (p.1, b⁻¹ * (p.2 - a p.1))
  map_add' p q := by
    ext
    · rfl
    · simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
  map_smul' c p := by
    ext
    · rfl
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]; ring
  left_inv p := by
    ext
    · rfl
    · simp only; field_simp [hb]; ring
  right_inv p := by
    ext
    · rfl
    · simp only; field_simp [hb]; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma lintegral_biUnion_finset_le {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) (t : Finset β) (s : β → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ t, s i, f x ∂μ ≤ ∑ i ∈ t, ∫⁻ x in s i, f x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hunion : (⋃ i ∈ insert a t, s i) = s a ∪ ⋃ i ∈ t, s i := by ext x; simp
    rw [hunion]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

private noncomputable def frameEquiv2 (τ ν : Space 2) (hτ : ‖τ‖ = 1) (hν : ‖ν‖ = 1)
    (horth : ⟪τ, ν⟫ = 0) : Space 2 ≃ₗᵢ[ℝ] Space 2 := by
  let L : Space 2 →ₗᵢ[ℝ] Space 2 :=
    { toLinearMap :=
        { toFun := fun w => WithLp.ofLp w 0 • τ + WithLp.ofLp w 1 • ν
          map_add' := fun w₁ w₂ => by
            change (WithLp.ofLp w₁ 0 + WithLp.ofLp w₂ 0) • τ +
                (WithLp.ofLp w₁ 1 + WithLp.ofLp w₂ 1) • ν = _
            rw [add_smul, add_smul]; abel
          map_smul' := fun c w => by
            change (c * WithLp.ofLp w 0) • τ + (c * WithLp.ofLp w 1) • ν = _
            rw [mul_smul, mul_smul, smul_add]; rfl }
      norm_map' := fun w => by
        have hsq1 : ‖WithLp.ofLp w 0 • τ + WithLp.ofLp w 1 • ν‖ ^ 2 =
            (WithLp.ofLp w 0) ^ 2 + (WithLp.ofLp w 1) ^ 2 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, hτ, hν, mul_one, mul_one,
            inner_smul_left, inner_smul_right, horth]
          simp [Real.norm_eq_abs, sq_abs]
        have hsq2 : ‖w‖ ^ 2 = (WithLp.ofLp w 0) ^ 2 + (WithLp.ofLp w 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]
        change ‖WithLp.ofLp w 0 • τ + WithLp.ofLp w 1 • ν‖ = ‖w‖
        nlinarith [norm_nonneg (WithLp.ofLp w 0 • τ + WithLp.ofLp w 1 • ν), norm_nonneg w] }
  exact L.toLinearIsometryEquiv rfl

private lemma exists_schwartz_fourier_affine_isometry {m : ℕ} (p : ℝ≥0∞)
    (x₀ : Space m) (U : Space m ≃ₗᵢ[ℝ] Space m) (f : SchwartzMap (Space m) ℂ) :
    ∃ g : SchwartzMap (Space m) ℂ,
      eLpNorm (g : Space m → ℂ) p volume = eLpNorm (f : Space m → ℂ) p volume ∧
      ∀ ξ : Space m, 𝓕 (g : Space m → ℂ) ξ = 𝓕 (f : Space m → ℂ) (x₀ + U ξ) := by
  let T : Space m → Space m := fun ξ => x₀ + U ξ
  have hT_tg : T.HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const x₀).add U.toContinuousLinearMap.hasTemperateGrowth
  have hT_anti : AntilipschitzWith 1 T := ((isometry_add_left x₀).comp U.isometry).antilipschitz
  let h : SchwartzMap (Space m) ℂ := SchwartzMap.compCLMOfAntilipschitz ℂ hT_tg hT_anti (𝓕 f)
  let g : SchwartzMap (Space m) ℂ := 𝓕⁻ h
  have hg_fourier : ∀ ξ : Space m, 𝓕 (g : Space m → ℂ) ξ = 𝓕 (f : Space m → ℂ) (x₀ + U ξ) := by
    intro ξ
    have hinv : 𝓕 g = h := FourierTransform.fourier_fourierInv_eq h
    have hval := congrArg (fun φ : SchwartzMap (Space m) ℂ => φ ξ) hinv
    simpa [SchwartzMap.fourier_coe, h, T] using hval
  have hg_norm : ∀ x : Space m, ‖(g : Space m → ℂ) x‖ = ‖(f : Space m → ℂ) (U x)‖ := by
    intro x
    let e : Space m ≃ᵐ Space m :=
      U.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addLeft x₀)
    have he_apply : ∀ ξ : Space m, e ξ = T ξ := fun _ => rfl
    have he_symm : ∀ η : Space m, e.symm η = U.symm (η - x₀) := by
      intro η; simp [e, sub_eq_add_neg, add_comm]
    have hT_mp : MeasurePreserving e volume volume :=
      (MeasureTheory.measurePreserving_add_left volume x₀).comp U.measurePreserving
    have hg_eq : (g : Space m → ℂ) x =
        ∫ ξ : Space m, Real.fourierChar ⟪ξ, x⟫ • (𝓕 (f : Space m → ℂ)) (T ξ) := by
      have h1 : (g : Space m → ℂ) = 𝓕⁻ (h : Space m → ℂ) := SchwartzMap.fourierInv_coe h
      rw [h1]
      exact Real.fourierInv_eq (h : Space m → ℂ) x
    have hchg :
        ∫ ξ : Space m, Real.fourierChar ⟪ξ, x⟫ • (𝓕 (f : Space m → ℂ)) (T ξ) =
        ∫ η : Space m,
          Real.fourierChar ⟪U.symm (η - x₀), x⟫ • (𝓕 (f : Space m → ℂ)) η := by
      have h1 := (hT_mp.symm e).integral_comp' (g := fun ξ =>
        Real.fourierChar ⟪ξ, x⟫ • (𝓕 (f : Space m → ℂ)) (T ξ))
      rw [← h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      dsimp only
      have hTe : T (e.symm η) = η := by rw [← he_apply, e.apply_symm_apply]
      rw [hTe, he_symm η]
    have hinner : ∀ η : Space m, ⟪U.symm (η - x₀), x⟫ = -⟪x₀, U x⟫ + ⟪η, U x⟫ := by
      intro η
      have h1 : ⟪U.symm (η - x₀), x⟫ = ⟪η - x₀, U x⟫ := by
        simpa using (U.inner_map_map (U.symm (η - x₀)) x).symm
      rw [h1, inner_sub_left]; ring
    let c : ℂ := (Real.fourierChar (-⟪x₀, U x⟫) : ℂ)
    have hfactor :
        ∫ η : Space m,
          Real.fourierChar ⟪U.symm (η - x₀), x⟫ • (𝓕 (f : Space m → ℂ)) η =
        c * ∫ η : Space m, Real.fourierChar ⟪η, U x⟫ • (𝓕 (f : Space m → ℂ)) η := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      dsimp only [c]
      rw [hinner η, AddChar.map_add_eq_mul, mul_smul, Circle.smul_def, smul_eq_mul]
    have hinv_f :
        ∫ η : Space m, Real.fourierChar ⟪η, U x⟫ • (𝓕 (f : Space m → ℂ)) η =
        (f : Space m → ℂ) (U x) := by
      have h1 : (𝓕⁻ (𝓕 f) : SchwartzMap (Space m) ℂ) = f :=
        FourierTransform.fourierInv_fourier_eq f
      have h2 : ((𝓕⁻ (𝓕 f) : SchwartzMap (Space m) ℂ) : Space m → ℂ) (U x) =
          (f : Space m → ℂ) (U x) :=
        congrArg (fun φ : SchwartzMap (Space m) ℂ => (φ : Space m → ℂ) (U x)) h1
      rw [SchwartzMap.fourierInv_coe (𝓕 f), SchwartzMap.fourier_coe f] at h2
      exact (Real.fourierInv_eq (𝓕 (f : Space m → ℂ)) (U x)).symm.trans h2
    rw [hg_eq, hchg, hfactor, hinv_f, norm_mul, Circle.norm_coe, one_mul]
  have heLp : eLpNorm (g : Space m → ℂ) p volume = eLpNorm (f : Space m → ℂ) p volume := by
    rw [eLpNorm_congr_norm_ae (Filter.Eventually.of_forall hg_norm)]
    exact eLpNorm_comp_measurePreserving f.continuous.aestronglyMeasurable U.measurePreserving
  exact ⟨g, heLp, hg_fourier⟩

private lemma contDiffAt_deriv_infty {g : ℝ → ℝ} {t : ℝ} (hg : ContDiffAt ℝ ∞ g t) :
    ContDiffAt ℝ ∞ (deriv g) t := by
  have heq : deriv g = (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ g := rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp t
    (hg.fderiv_right (m := ∞) (by simp))

private lemma local_curved_arc {S : Set (Space 2)} (hS : CurvedHypersurface S)
    {x : Space 2} (hx : x ∈ S) :
    ∃ (V : Set (Space 2)) (τ ν : Space 2) (ψ : ℝ → ℝ) (r c M : ℝ),
      IsOpen V ∧ x ∈ V ∧ 0 < r ∧ 0 < c ∧ 0 < M ∧
      ‖τ‖ = 1 ∧ ‖ν‖ = 1 ∧ ⟪τ, ν⟫ = 0 ∧
      ContDiffOn ℝ ∞ ψ (Ioo (-(2 * r)) (2 * r)) ∧
      (∀ t ∈ Ioo (-(2 * r)) (2 * r), ∀ s ∈ Ioo (-(2 * r)) (2 * r),
        c * |t - s| ≤ |deriv ψ t - deriv ψ s|) ∧
      (∀ A : Set (Space 2), MeasurableSet A →
        Measure.hausdorffMeasure ((2 : ℝ) - 1) (S ∩ V ∩ A) ≤
          ENNReal.ofReal M *
            volume {t ∈ Ioo (-(r / 2)) (r / 2) | x + t • τ + ψ t • ν ∈ A}) := by
  obtain ⟨U, F, G, hU_open, hxU, hF_cd, _hG_cd, hSU, hCurv, _hbdry⟩ := hS.2.2 x hx
  have hFx : F x = 0 := ((hSU x hxU).mp hx).1
  obtain ⟨hDF_ne, hHess_nd⟩ := hCurv
  let g : Space 2 := (InnerProductSpace.toDual ℝ (Space 2)).symm (fderiv ℝ F x)
  have hg_inner : ∀ v : Space 2, ⟪g, v⟫ = fderiv ℝ F x v := fun _ =>
    InnerProductSpace.toDual_symm_apply
  have hg_ne : g ≠ 0 := by
    intro hg0; apply hDF_ne; ext v; rw [← hg_inner v, hg0, inner_zero_left]; rfl
  have hgn_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  let ν : Space 2 := ‖g‖⁻¹ • g
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgn_pos.le), inv_mul_cancel₀ hgn_pos.ne']
  have hDF_eq : ∀ v : Space 2, fderiv ℝ F x v = ‖g‖ * ⟪ν, v⟫ := by
    intro v
    rw [← hg_inner v, show ⟪ν, v⟫ = ‖g‖⁻¹ * ⟪g, v⟫ by simp [ν, inner_smul_left]]
    field_simp [hgn_pos.ne']
  have hDF_ν : fderiv ℝ F x ν = ‖g‖ := by
    rw [hDF_eq ν, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
  let τ : Space 2 := WithLp.toLp 2 ![-(WithLp.ofLp ν 1), WithLp.ofLp ν 0]
  have hτ_norm : ‖τ‖ = 1 := by
    have hsq : ‖τ‖ ^ 2 = ‖ν‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [τ, Real.norm_eq_abs, sq_abs]
      ring
    rw [hν_norm, one_pow] at hsq
    nlinarith [norm_nonneg τ]
  have horth : ⟪τ, ν⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [τ]; ring
  have hDF_τ : fderiv ℝ F x τ = 0 := by
    rw [hDF_eq τ, real_inner_comm, horth, mul_zero]
  have hν_inner : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν_norm, one_pow]
  have hτ_inner : ⟪τ, τ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hτ_norm, one_pow]
  let E : (ℝ × ℝ) ≃L[ℝ] Space 2 :=
    { toFun := fun p => p.1 • τ + p.2 • ν
      invFun := fun w => (⟪w, τ⟫, ⟪w, ν⟫)
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add]
      left_inv := fun ⟨a, b⟩ => by
        refine Prod.ext ?_ ?_
        · dsimp only
          rw [inner_add_left, inner_smul_left, inner_smul_left, hτ_inner, real_inner_comm, horth]
          simp
        · dsimp only
          rw [inner_add_left, inner_smul_left, inner_smul_left, horth, hν_inner]; simp
      right_inv := fun w => by
        have h1 : ⟪w, τ⟫ = -(WithLp.ofLp ν 1) * WithLp.ofLp w 0 + WithLp.ofLp ν 0 * WithLp.ofLp w 1 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [τ]
        have h2 : ⟪w, ν⟫ = WithLp.ofLp ν 0 * WithLp.ofLp w 0 + WithLp.ofLp ν 1 * WithLp.ofLp w 1 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
        have hνsq : (WithLp.ofLp ν 0) ^ 2 + (WithLp.ofLp ν 1) ^ 2 = 1 := by
          have h := EuclideanSpace.norm_sq_eq ν
          rw [hν_norm, one_pow, Fin.sum_univ_two] at h
          simpa [Real.norm_eq_abs, sq_abs] using h.symm
        ext i
        fin_cases i
        · change ⟪w, τ⟫ * -(WithLp.ofLp ν 1) + ⟪w, ν⟫ * WithLp.ofLp ν 0 = WithLp.ofLp w 0
          rw [h1, h2]
          linear_combination WithLp.ofLp w 0 * hνsq
        · change ⟪w, τ⟫ * WithLp.ofLp ν 0 + ⟪w, ν⟫ * WithLp.ofLp ν 1 = WithLp.ofLp w 1
          rw [h1, h2]
          linear_combination WithLp.ofLp w 1 * hνsq
      continuous_toFun := by fun_prop
      continuous_invFun := (continuous_id.inner continuous_const).prodMk
        (continuous_id.inner continuous_const) }
  have hsurj : ∀ w : Space 2, fderiv ℝ F x w = 0 → ∃ t : ℝ, t • τ = w := by
    intro w hw
    have hwν : ⟪w, ν⟫ = 0 := by
      rw [hDF_eq w, real_inner_comm] at hw
      exact (mul_eq_zero.mp hw).resolve_left hgn_pos.ne'
    refine ⟨⟪w, τ⟫, ?_⟩
    have := E.right_inv w
    change ⟪w, τ⟫ • τ + ⟪w, ν⟫ • ν = w at this
    rwa [hwν, zero_smul, add_zero] at this
  let P : ℝ × ℝ → Space 2 := fun p => x + E p
  have hP_cd : ContDiff ℝ ∞ P := contDiff_const.add E.toContinuousLinearMap.contDiff
  have hP_fderiv : ∀ p, HasFDerivAt P (E : ℝ × ℝ →L[ℝ] Space 2) p := fun p =>
    (E.toContinuousLinearMap.hasFDerivAt (x := p)).const_add x
  have hP0 : P (0, 0) = x := by simp [P]
  let H : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, F (P p))
  let W₀ : Set (ℝ × ℝ) := P ⁻¹' U
  have hW₀_open : IsOpen W₀ := hU_open.preimage hP_cd.continuous
  have h0_W₀ : ((0 : ℝ), (0 : ℝ)) ∈ W₀ := by simpa [W₀, hP0] using hxU
  have hH_cd : ContDiffOn ℝ ∞ H W₀ :=
    contDiffOn_fst.prodMk (hF_cd.comp hP_cd.contDiffOn (Set.mapsTo_preimage P U))
  let τMap : ℝ →L[ℝ] Space 2 := (ContinuousLinearMap.id ℝ ℝ).smulRight τ
  have hH_fderiv : ∀ p ∈ W₀, ∀ hb : fderiv ℝ F (P p) ν ≠ 0,
      HasFDerivAt H
        (lowerTriEquiv ((fderiv ℝ F (P p)).comp τMap) hb : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := by
    intro p hp hb
    have hF_diff : DifferentiableAt ℝ F (P p) :=
      (hF_cd.contDiffAt (hU_open.mem_nhds hp)).differentiableAt (by simp)
    have hFP : HasFDerivAt (fun q => F (P q)) ((fderiv ℝ F (P p)).comp E.toContinuousLinearMap) p :=
      hF_diff.hasFDerivAt.comp p (hP_fderiv p)
    have hprod := hasFDerivAt_fst.prodMk hFP
    have hL_eq :
        (lowerTriEquiv ((fderiv ℝ F (P p)).comp τMap) hb : ℝ × ℝ →L[ℝ] ℝ × ℝ) =
        (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((fderiv ℝ F (P p)).comp E.toContinuousLinearMap) := by
      refine ContinuousLinearMap.ext fun ⟨du, dt⟩ => Prod.ext rfl ?_
      change fderiv ℝ F (P p) (du • τ) + fderiv ℝ F (P p) ν * dt = fderiv ℝ F (P p) (du • τ + dt • ν)
      rw [map_add, ContinuousLinearMap.map_smul _ dt ν, smul_eq_mul]; ring
    rw [hL_eq]; exact hprod
  have hH_cd0 : ContDiffAt ℝ ∞ H (0, 0) := hH_cd.contDiffAt (hW₀_open.mem_nhds h0_W₀)
  have hDF_ν0 : fderiv ℝ F (P (0, 0)) ν ≠ 0 := by rw [hP0, hDF_ν]; exact hgn_pos.ne'
  let e := hH_cd0.toOpenPartialHomeomorph H (hH_fderiv (0, 0) h0_W₀ hDF_ν0) (by simp)
  have he_coe : (e : ℝ × ℝ → ℝ × ℝ) = H := rfl
  have h0_src : ((0 : ℝ), (0 : ℝ)) ∈ e.source :=
    hH_cd0.mem_toOpenPartialHomeomorph_source (hH_fderiv (0, 0) h0_W₀ hDF_ν0) (by simp)
  have hH0 : H (0, 0) = (0, 0) := by simp [H, hP0, hFx]
  have h0_tgt : ((0 : ℝ), (0 : ℝ)) ∈ e.target := by
    rw [← hH0]
    exact hH_cd0.image_mem_toOpenPartialHomeomorph_target (hH_fderiv (0, 0) h0_W₀ hDF_ν0) (by simp)
  have he_symm0 : e.symm (0, 0) = (0, 0) := by
    simpa [he_coe, hH0] using e.left_inv h0_src
  have hDF_cont : ContinuousOn (fun p => fderiv ℝ F (P p) ν) W₀ :=
    (ContinuousLinearMap.apply ℝ ℝ ν).continuous.comp_continuousOn
      ((hF_cd.continuousOn_fderiv_of_isOpen hU_open (by simp)).comp
        hP_cd.continuous.continuousOn (Set.mapsTo_preimage P U))
  let W₁ : Set (ℝ × ℝ) := e.source ∩ (W₀ ∩ {p | fderiv ℝ F (P p) ν ≠ 0})
  have hW₁_open : IsOpen W₁ :=
    e.open_source.inter (hDF_cont.isOpen_inter_preimage hW₀_open isOpen_ne)
  have h0_W₁ : ((0 : ℝ), (0 : ℝ)) ∈ W₁ := ⟨h0_src, h0_W₀, hDF_ν0⟩
  let T₁ : Set (ℝ × ℝ) := e.target ∩ e.symm ⁻¹' W₁
  have hT₁_open : IsOpen T₁ := e.continuousOn_symm.isOpen_inter_preimage e.open_target hW₁_open
  have h0_T₁ : ((0 : ℝ), (0 : ℝ)) ∈ T₁ := ⟨h0_tgt, by simpa [he_symm0] using h0_W₁⟩
  have he_symm_cd : ContDiffOn ℝ ∞ e.symm T₁ := by
    rw [hT₁_open.contDiffOn_iff]
    intro q hq
    exact e.contDiffAt_symm hq.1 (hH_fderiv (e.symm q) hq.2.2.1 hq.2.2.2)
      (hH_cd.contDiffAt (hW₀_open.mem_nhds hq.2.2.1))
  let ψ : ℝ → ℝ := fun t => (e.symm (t, 0)).2
  let U_t : Set ℝ := (fun t : ℝ => (t, (0 : ℝ))) ⁻¹' T₁
  have hUt_open : IsOpen U_t := hT₁_open.preimage (continuous_id.prodMk continuous_const)
  have h0_Ut : (0 : ℝ) ∈ U_t := h0_T₁
  have hψ_cd_Ut : ContDiffOn ℝ ∞ ψ U_t :=
    contDiff_snd.comp_contDiffOn
      (he_symm_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (Set.mapsTo_preimage _ _))
  have hψ0 : ψ 0 = 0 := by simp [ψ, he_symm0]
  have he_symm_fst : ∀ t ∈ U_t, (e.symm (t, 0)).1 = t := fun t ht => by
    simpa [he_coe, H] using congrArg Prod.fst (e.right_inv ht.1)
  let Φ : ℝ → Space 2 := fun t => x + t • τ + ψ t • ν
  have hΦ_eq_P : ∀ t ∈ U_t, Φ t = P (e.symm (t, 0)) := fun t ht => by
    have hpair : e.symm (t, 0) = (t, ψ t) := Prod.ext (he_symm_fst t ht) rfl
    simp [Φ, P, E, hpair, add_assoc]
  have hΦ_mem_U : ∀ t ∈ U_t, Φ t ∈ U := fun t ht => by rw [hΦ_eq_P t ht]; exact ht.2.2.1
  have hF_Φ : ∀ t ∈ U_t, F (Φ t) = 0 := fun t ht => by
    rw [hΦ_eq_P t ht]; simpa [he_coe, H] using congrArg Prod.snd (e.right_inv ht.1)
  have hΦ0 : Φ 0 = x := by simp [Φ, hψ0]
  have hΦ_cd_Ut : ContDiffOn ℝ ∞ Φ U_t :=
    (contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const)).add
      (hψ_cd_Ut.smul contDiffOn_const)
  have hΦ_deriv : ∀ t ∈ U_t, HasDerivAt Φ (τ + deriv ψ t • ν) t := fun t ht => by
    have hψ_diff : DifferentiableAt ℝ ψ t :=
      (hψ_cd_Ut.contDiffAt (hUt_open.mem_nhds ht)).differentiableAt (by simp)
    have h1 : HasDerivAt (fun s : ℝ => x + s • τ) τ t := by
      simpa using ((hasDerivAt_id t).smul_const τ).const_add x
    exact h1.add (hψ_diff.hasDerivAt.smul_const ν)
  have hfirst : ∀ t ∈ U_t, fderiv ℝ F (Φ t) τ + deriv ψ t * fderiv ℝ F (Φ t) ν = 0 := fun t ht => by
    have hF_diff : DifferentiableAt ℝ F (Φ t) :=
      (hF_cd.contDiffAt (hU_open.mem_nhds (hΦ_mem_U t ht))).differentiableAt (by simp)
    have hcomp := hF_diff.hasFDerivAt.comp_hasDerivAt t (hΦ_deriv t ht)
    have hloc : (F ∘ Φ) =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U_t, hUt_open.mem_nhds ht, fun z hz => hF_Φ z hz⟩
    have h0 := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hloc
    have heq := hcomp.unique h0
    simpa [map_add, map_smul, smul_eq_mul] using heq
  have hDψ0 : deriv ψ 0 = 0 := by
    have h := hfirst 0 h0_Ut
    rw [hΦ0, hDF_τ, zero_add, hDF_ν] at h
    exact (mul_eq_zero.mp h).resolve_right hgn_pos.ne'
  have hsecond : fderiv ℝ (fderiv ℝ F) x τ τ + deriv (deriv ψ) 0 * ‖g‖ = 0 := by
    have hF_cd_x : ContDiffAt ℝ ∞ F x := hF_cd.contDiffAt (hU_open.mem_nhds hxU)
    have hDF_diff_x : DifferentiableAt ℝ (fderiv ℝ F) x :=
      (hF_cd_x.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hψ_cd_0 : ContDiffAt ℝ ∞ ψ 0 := hψ_cd_Ut.contDiffAt (hUt_open.mem_nhds h0_Ut)
    have hDψ_diff_0 : DifferentiableAt ℝ (deriv ψ) 0 :=
      (contDiffAt_deriv_infty hψ_cd_0).differentiableAt (by simp)
    have hΦ_d0 : HasDerivAt Φ τ 0 := by simpa [hDψ0] using hΦ_deriv 0 h0_Ut
    have hDF_Φ0 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) (Φ 0) := by
      rw [hΦ0]; exact hDF_diff_x.hasFDerivAt
    have hDFΦ : HasDerivAt (fun t => fderiv ℝ F (Φ t)) (fderiv ℝ (fderiv ℝ F) x τ) 0 :=
      hDF_Φ0.comp_hasDerivAt 0 hΦ_d0
    have hterm1 : HasDerivAt (fun t => fderiv ℝ F (Φ t) τ) (fderiv ℝ (fderiv ℝ F) x τ τ) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ τ).hasFDerivAt.comp_hasDerivAt 0 hDFΦ
    have hDFΦν : DifferentiableAt ℝ (fun t => fderiv ℝ F (Φ t) ν) 0 :=
      ((ContinuousLinearMap.apply ℝ ℝ ν).hasFDerivAt.comp_hasDerivAt 0 hDFΦ).differentiableAt
    have hsum := hterm1.add (hDψ_diff_0.hasDerivAt.mul hDFΦν.hasDerivAt)
    have hloc : (fun t => fderiv ℝ F (Φ t) τ + deriv ψ t * fderiv ℝ F (Φ t) ν) =ᶠ[𝓝 0]
        fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U_t, hUt_open.mem_nhds h0_Ut, fun z hz => hfirst z hz⟩
    have heq := hsum.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hloc)
    simp only [hDψ0, hΦ0, hDF_ν, zero_mul, add_zero] at heq
    exact heq
  have hD2ψ0_ne : deriv (deriv ψ) 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero] at hsecond
    have hτ_zero : τ = 0 := by
      refine hHess_nd τ hDF_τ fun w hw => ?_
      obtain ⟨s, rfl⟩ := hsurj w hw
      rw [map_smul, smul_eq_mul, hsecond, mul_zero]
    rw [hτ_zero, norm_zero] at hτ_norm
    norm_num at hτ_norm
  let c₀ : ℝ := |deriv (deriv ψ) 0|
  have hc₀_pos : 0 < c₀ := abs_pos.mpr hD2ψ0_ne
  have hDψ_cont : ContinuousAt (deriv (deriv ψ)) 0 := by
    have hψ_cd_0 : ContDiffAt ℝ ∞ ψ 0 := hψ_cd_Ut.contDiffAt (hUt_open.mem_nhds h0_Ut)
    exact (contDiffAt_deriv_infty (contDiffAt_deriv_infty hψ_cd_0)).continuousAt
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), |deriv (deriv ψ) t - deriv (deriv ψ) 0| < c₀ / 2 :=
    Metric.tendsto_nhds.mp hDψ_cont (c₀ / 2) (half_pos hc₀_pos)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨r_u, hru_pos, hru_sub⟩ := Metric.isOpen_iff.mp hUt_open 0 h0_Ut
  have hW₁_nhds : W₁ ∈ 𝓝 (0 : ℝ) ×ˢ 𝓝 (0 : ℝ) := by
    rw [← nhds_prod_eq]; exact hW₁_open.mem_nhds h0_W₁
  obtain ⟨t₁, ht₁, t₂, ht₂, hW₁_prod⟩ := Filter.mem_prod_iff.mp hW₁_nhds
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp ht₁
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp ht₂
  let r : ℝ := min (min (r₁ / 2) (r_u / 3)) r₂
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have h2r_le_r1 : 2 * r ≤ r₁ := by
    have : r ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have h2r_lt_ru : 2 * r < r_u := by
    have : r ≤ r_u / 3 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have hr_le_r2 : r ≤ r₂ := min_le_right _ _
  have hI2r_eq : Ioo (-(2 * r)) (2 * r) = Metric.ball (0 : ℝ) (2 * r) := by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
  have hIr2_eq : Ioo (-(r / 2)) (r / 2) = Metric.ball (0 : ℝ) (r / 2) := by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
  have hball_sub_Ut : Ioo (-(2 * r)) (2 * r) ⊆ U_t := by
    rw [hI2r_eq]; exact (Metric.ball_subset_ball h2r_lt_ru.le).trans hru_sub
  have hclosed_sub_Ut : Metric.closedBall (0 : ℝ) r ⊆ U_t :=
    (Metric.closedBall_subset_ball (by linarith : r < r_u)).trans hru_sub
  have hψ_cd_I : ContDiffOn ℝ ∞ ψ (Ioo (-(2 * r)) (2 * r)) := hψ_cd_Ut.mono hball_sub_Ut
  have hmono : ∀ t ∈ Ioo (-(2 * r)) (2 * r), ∀ s ∈ Ioo (-(2 * r)) (2 * r),
      (c₀ / 2) * |t - s| ≤ |deriv ψ t - deriv ψ s| := by
    intro t ht s hs
    have hDψ_diff : ∀ u ∈ Ioo (-(2 * r)) (2 * r), DifferentiableAt ℝ (deriv ψ) u := fun u hu =>
      (contDiffAt_deriv_infty (hψ_cd_Ut.contDiffAt (hUt_open.mem_nhds (hball_sub_Ut hu)))).differentiableAt
        (by simp)
    have hD2_ge : ∀ u ∈ Ioo (-(2 * r)) (2 * r), c₀ / 2 ≤ |deriv (deriv ψ) u| := fun u hu => by
      have hu1 : u ∈ Metric.ball (0 : ℝ) r₁ :=
        Metric.ball_subset_ball h2r_le_r1 (hI2r_eq ▸ hu)
      have hlt : |deriv (deriv ψ) u - deriv (deriv ψ) 0| < c₀ / 2 := hr₁_sub hu1
      have htri : |deriv (deriv ψ) 0| ≤ |deriv (deriv ψ) u| +
          |deriv (deriv ψ) u - deriv (deriv ψ) 0| := by
        have := abs_sub_abs_le_abs_sub (deriv (deriv ψ) 0) (deriv (deriv ψ) u)
        rw [abs_sub_comm] at this; linarith
      dsimp [c₀] at *; linarith
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · have hsubI : Icc s t ⊆ Ioo (-(2 * r)) (2 * r) := fun u hu => ⟨by linarith [hs.1, hu.1], by linarith [ht.2, hu.2]⟩
      obtain ⟨u, huI, hu_eq⟩ := exists_deriv_eq_slope (deriv ψ) hlt
        (fun u hu => (hDψ_diff u (hsubI hu)).continuousAt.continuousWithinAt)
        (fun u hu => (hDψ_diff u (hsubI ⟨hu.1.le, hu.2.le⟩)).differentiableWithinAt)
      have hts_pos : 0 < t - s := sub_pos.mpr hlt
      have hdiff : deriv ψ t - deriv ψ s = deriv (deriv ψ) u * (t - s) := by
        rw [hu_eq, div_mul_cancel₀ _ hts_pos.ne']
      rw [hdiff, abs_mul, abs_of_pos hts_pos]
      exact mul_le_mul_of_nonneg_right (hD2_ge u (hsubI ⟨huI.1.le, huI.2.le⟩)) hts_pos.le
    · simp
    · have hsubI : Icc t s ⊆ Ioo (-(2 * r)) (2 * r) := fun u hu => ⟨by linarith [ht.1, hu.1], by linarith [hs.2, hu.2]⟩
      obtain ⟨u, huI, hu_eq⟩ := exists_deriv_eq_slope (deriv ψ) hgt
        (fun u hu => (hDψ_diff u (hsubI hu)).continuousAt.continuousWithinAt)
        (fun u hu => (hDψ_diff u (hsubI ⟨hu.1.le, hu.2.le⟩)).differentiableWithinAt)
      have hst_pos : 0 < s - t := sub_pos.mpr hgt
      have hdiff : deriv ψ s - deriv ψ t = deriv (deriv ψ) u * (s - t) := by
        rw [hu_eq, div_mul_cancel₀ _ hst_pos.ne']
      rw [abs_sub_comm (deriv ψ t), abs_sub_comm t s, hdiff, abs_mul, abs_of_pos hst_pos]
      exact mul_le_mul_of_nonneg_right (hD2_ge u (hsubI ⟨huI.1.le, huI.2.le⟩)) hst_pos.le
  let V : Set (Space 2) :=
    (fun y => E.symm (y - x)) ⁻¹' (Metric.ball (0 : ℝ) (r / 2) ×ˢ Metric.ball (0 : ℝ) δ)
  have hV_open : IsOpen V :=
    (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage
      (E.symm.continuous.comp (continuous_id.sub continuous_const))
  have hx_V : x ∈ V := by
    simp only [V, Set.mem_preimage, sub_self, map_zero, Set.mem_prod]
    exact ⟨Metric.mem_ball_self (by positivity), Metric.mem_ball_self hδ_pos⟩
  have hSV_sub : S ∩ V ⊆ Φ '' Ioo (-(r / 2)) (r / 2) := by
    intro y ⟨hyS, hyV⟩
    let p : ℝ × ℝ := E.symm (y - x)
    have hp1 : p.1 ∈ Metric.ball (0 : ℝ) (r / 2) := hyV.1
    have hp2 : p.2 ∈ Metric.ball (0 : ℝ) δ := hyV.2
    have hp_W₁ : p ∈ W₁ :=
      hW₁_prod ⟨hr₂_sub (Metric.ball_subset_ball (by linarith : r / 2 ≤ r₂) hp1), hδ_sub hp2⟩
    have hy_eq : y = P p := by simp [P, p]
    have hFy : F y = 0 := ((hSU y (by rw [hy_eq]; exact hp_W₁.2.1)).mp hyS).1
    have he_p : e p = (p.1, 0) := by change (p.1, F (P p)) = (p.1, 0); rw [← hy_eq, hFy]
    have hp2_eq : p.2 = ψ p.1 := congrArg Prod.snd (by rw [← he_p, e.left_inv hp_W₁.1])
    refine ⟨p.1, hIr2_eq.symm ▸ hp1, ?_⟩
    rw [hy_eq]; change x + p.1 • τ + ψ p.1 • ν = x + (p.1 • τ + p.2 • ν); rw [← hp2_eq, add_assoc]
  have hDψ_cont_cb : ContinuousOn (deriv ψ) (Metric.closedBall (0 : ℝ) r) := by
    intro t ht
    exact (contDiffAt_deriv_infty (hψ_cd_Ut.contDiffAt (hUt_open.mem_nhds (hclosed_sub_Ut ht)))).continuousAt.continuousWithinAt
  obtain ⟨L_real, hL_bound⟩ :=
    (isCompact_closedBall (0 : ℝ) r).exists_bound_of_continuousOn hDψ_cont_cb
  let L : ℝ≥0 := Real.toNNReal (max L_real 0)
  have hψ_lip : LipschitzOnWith L ψ (Metric.ball (0 : ℝ) (r / 2)) := by
    refine Convex.lipschitzOnWith_of_nnnorm_deriv_le ?_ ?_ (convex_ball 0 (r / 2))
    · intro u hu
      exact (hψ_cd_Ut.contDiffAt (hUt_open.mem_nhds
        (hclosed_sub_Ut (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu))))).differentiableAt (by simp)
    · intro u hu
      have h1 : ‖deriv ψ u‖ ≤ L_real := hL_bound u
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu))
      have h2 : ‖deriv ψ u‖ ≤ (L : ℝ) := (h1.trans (le_max_left _ _)).trans (le_max_left _ _)
      exact_mod_cast h2
  have hΦ_lip : LipschitzOnWith (1 + L) Φ (Ioo (-(r / 2)) (r / 2)) := by
    rw [hIr2_eq, lipschitzOnWith_iff_norm_sub_le]
    intro u hu v hv
    have hψ_sub : ‖ψ u - ψ v‖ ≤ (L : ℝ) * ‖u - v‖ :=
      lipschitzOnWith_iff_norm_sub_le.mp hψ_lip hu hv
    have hΦ_sub : Φ u - Φ v = (u - v) • τ + (ψ u - ψ v) • ν := by
      simp only [Φ, sub_smul]; abel
    rw [hΦ_sub]
    calc ‖(u - v) • τ + (ψ u - ψ v) • ν‖
        ≤ ‖(u - v) • τ‖ + ‖(ψ u - ψ v) • ν‖ := norm_add_le _ _
      _ = ‖u - v‖ + ‖ψ u - ψ v‖ := by rw [norm_smul, norm_smul, hτ_norm, hν_norm, mul_one, mul_one]
      _ ≤ ‖u - v‖ + (L : ℝ) * ‖u - v‖ := by linarith
      _ = ((1 + L : ℝ≥0) : ℝ) * ‖u - v‖ := by push_cast; ring
  let M : ℝ := (1 + (L : ℝ)) + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  refine ⟨V, τ, ν, ψ, r, c₀ / 2, M, hV_open, hx_V, hr_pos, half_pos hc₀_pos, hM_pos,
    hτ_norm, hν_norm, horth, hψ_cd_I, hmono, ?_⟩
  intro A _hA
  let B : Set ℝ := {t ∈ Ioo (-(r / 2)) (r / 2) | Φ t ∈ A}
  have hSVA_sub : S ∩ V ∩ A ⊆ Φ '' B := by
    intro y ⟨hySV, hyA⟩
    obtain ⟨t, ht, hteq⟩ := hSV_sub hySV
    exact ⟨t, ⟨ht, hteq.symm ▸ hyA⟩, hteq⟩
  have h1 : ((2 : ℝ) - 1) = (1 : ℝ) := by norm_num
  have hB_sub : B ⊆ Ioo (-(r / 2)) (r / 2) := fun _ ht => ht.1
  have hstep1 := (hΦ_lip.mono hB_sub).hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1)
  have hH1_real : (Measure.hausdorffMeasure (1 : ℝ) : Measure ℝ) B = volume B := by
    rw [hausdorffMeasure_real]
  have hconst_le : ((1 + L : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal M := by
    rw [show ((1 + L : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 + (L : ℝ)) by
      simp [ENNReal.ofReal_add, ENNReal.ofReal_coe_nnreal]]
    exact ENNReal.ofReal_le_ofReal (by dsimp [M]; linarith)
  rw [h1]
  calc Measure.hausdorffMeasure (1 : ℝ) (S ∩ V ∩ A)
      ≤ Measure.hausdorffMeasure (1 : ℝ) (Φ '' B) := measure_mono hSVA_sub
    _ ≤ ((1 + L : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) * Measure.hausdorffMeasure (1 : ℝ) B := hstep1
    _ = ((1 + L : ℝ≥0) : ℝ≥0∞) * volume B := by rw [ENNReal.rpow_one, hH1_real]
    _ ≤ ENNReal.ofReal M * volume B := by gcongr

private lemma continuousOn_indicator_measurable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [Zero E] {s : Set ℝ} (hs : IsOpen s) {f : ℝ → E} (hf : ContinuousOn f s) :
    Measurable (Set.indicator s f) := by
  refine measurable_of_isOpen fun W hW => ?_
  have hpre : Set.indicator s f ⁻¹' W = (s ∩ f ⁻¹' W) ∪ (sᶜ ∩ {t : ℝ | (0 : E) ∈ W}) := by
    ext t
    by_cases ht : t ∈ s <;> simp [ht]
  rw [hpre]
  have h1 : IsOpen (s ∩ f ⁻¹' W) := hf.isOpen_inter_preimage hs hW
  have h2 : MeasurableSet (sᶜ ∩ {t : ℝ | (0 : E) ∈ W}) := by
    by_cases h0 : (0 : E) ∈ W
    · simp [h0, hs.measurableSet.compl]
    · simp [h0]
  exact h1.measurableSet.union h2

/-- General 1D Hardy-Littlewood-Sobolev bilinear inequality for `0 < α < 1`. -/
def H1 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
    let a : ℝ := 2 / (2 - α)
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t * g s ≤
        ENNReal.ofReal C * (∫⁻ t : ℝ, g t ^ a) ^ (2 / a)

/-- 2D Hausdorff-Young inequality for `1 < r' < 2` and `r = r' / (r' - 1)`. -/
def H2 : Prop :=
  ∀ r' : ℝ, 1 < r' → r' < 2 →
    let r : ℝ := r' / (r' - 1)
    ∃ C : ℝ, 0 < C ∧ ∀ H : Space 2 → ℂ,
      Measurable H → Integrable H → MemLp H 2 →
        ∫⁻ x : Space 2, ‖𝓕 H x‖ₑ ^ r ≤
          ENNReal.ofReal C * (∫⁻ y : Space 2, ‖H y‖ₑ ^ r') ^ (r - 1)

/-- Single-arc Zygmund `L^{p'}` extension estimate in `ℝ^2` (`4 < p' < 6`) from 1D HLS and 2D
Hausdorff-Young. -/
def H3 : Prop :=
  ∀ (p' r c : ℝ), 4 < p' → p' < 6 → 0 < r → 0 < c →
    ∀ ψ : ℝ → ℝ, ContDiffOn ℝ ∞ ψ (Ioo (-(2 * r)) (2 * r)) →
      (∀ t ∈ Ioo (-(2 * r)) (2 * r), ∀ s ∈ Ioo (-(2 * r)) (2 * r),
        c * |t - s| ≤ |deriv ψ t - deriv ψ s|) →
      (let α : ℝ := p' / (p' - 2) - 1
       let a : ℝ := 2 / (2 - α)
       ∃ Chls : ℝ, 0 < Chls ∧ ∀ g : ℝ → ℝ≥0∞, Measurable g →
         ∫⁻ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t * g s ≤
           ENNReal.ofReal Chls * (∫⁻ t : ℝ, g t ^ a) ^ (2 / a)) →
      (let r' : ℝ := p' / (p' - 2)
       let r0 : ℝ := r' / (r' - 1)
       ∃ Chy : ℝ, 0 < Chy ∧ ∀ H : Space 2 → ℂ,
         Measurable H → Integrable H → MemLp H 2 →
           ∫⁻ x : Space 2, ‖𝓕 H x‖ₑ ^ r0 ≤
             ENNReal.ofReal Chy * (∫⁻ y : Space 2, ‖H y‖ₑ ^ r') ^ (r0 - 1)) →
      ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ → ℂ, Measurable g → (∃ B : ℝ, ∀ t, ‖g t‖ ≤ B) →
        (∫⁻ x : Space 2,
          ‖∫ t in Ioo (-(r / 2)) (r / 2),
            Real.fourierChar (-(WithLp.ofLp x 0 * t + WithLp.ofLp x 1 * ψ t)) • g t‖ₑ ^ p') ^
          (1 / p') ≤
        ENNReal.ofReal C *
          (∫⁻ t in Ioo (-(r / 2)) (r / 2), ‖g t‖ₑ ^ (p' / (p' - 3))) ^ ((p' - 3) / p')

theorem main : H1 → H2 → H3 → OMA.R_mo_294500_R1_H4_R1_H4_R1.H1 := by
  classical
  intro hH1 hH2 hH3 p q hp_gt hp_lt hq1 hq_lt2 hknapp S hS
  have hp_ne_top : p ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hp_lt le_top)
  have hp_ne_zero : p ≠ 0 := by
    have hpos : (0 : ℝ≥0∞) < (6 : ℝ≥0∞) / 5 := by
      rw [show (6 : ℝ≥0∞) / 5 = ENNReal.ofReal ((6 : ℝ) / 5) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    exact (hpos.trans hp_gt).ne'
  have hp_r_gt : (6 : ℝ) / 5 < p.toReal := by
    have h65 : (6 : ℝ≥0∞) / 5 = ENNReal.ofReal ((6 : ℝ) / 5) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    have h := ENNReal.toReal_strict_mono hp_ne_top hp_gt
    rwa [h65, ENNReal.toReal_ofReal (by norm_num)] at h
  have hp_r_lt : p.toReal < (4 : ℝ) / 3 := by
    have h43 : (4 : ℝ≥0∞) / 3 = ENNReal.ofReal ((4 : ℝ) / 3) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    have h43_ne : (4 : ℝ≥0∞) / 3 ≠ ⊤ := by rw [h43]; exact ENNReal.ofReal_ne_top
    have h := ENNReal.toReal_strict_mono h43_ne hp_lt
    rwa [h43, ENNReal.toReal_ofReal (by norm_num)] at h
  have hp_gt1 : 1 < p.toReal := by linarith
  have hq_ne_zero : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hq_ne_top : q ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hq_lt2 le_top)
  have hq_r_ge1 : 1 ≤ q.toReal := by
    have h := ENNReal.toReal_mono hq_ne_top hq1; simpa using h
  have hq_r_pos : 0 < q.toReal := by linarith
  let p' : ℝ := p.toReal / (p.toReal - 1)
  have hp'_gt4 : 4 < p' := by dsimp [p']; rw [lt_div_iff₀ (by linarith)]; linarith
  have hp'_lt6 : p' < 6 := by dsimp [p']; rw [div_lt_iff₀ (by linarith)]; linarith
  have hpp' : p.toReal.HolderConjugate p' := by
    rw [Real.holderConjugate_iff]; refine ⟨hp_gt1, ?_⟩; dsimp [p']; field_simp; ring
  let q_crit : ℝ := p' / 3
  have hqc_gt1 : 1 < q_crit := by dsimp [q_crit]; linarith
  have hqc_pos : 0 < q_crit := by linarith
  have hq_le_qc : q.toReal ≤ q_crit := by
    have hR_ne_top : q⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hq_ne_zero
    have hm := ENNReal.toReal_mono hR_ne_top hknapp
    have hp1_le : (1 : ℝ≥0∞) ≤ p := by
      calc (1 : ℝ≥0∞) ≤ (6 : ℝ≥0∞) / 5 := by
            rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
                show (6 : ℝ≥0∞) / 5 = ENNReal.ofReal (6 / 5) by
                  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
            exact ENNReal.ofReal_le_ofReal (by norm_num)
        _ ≤ p := hp_gt.le
    rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr hp1_le) (by simp),
      ENNReal.toReal_inv, ENNReal.toReal_inv] at hm
    simp only [ENNReal.toReal_ofNat, ENNReal.toReal_one] at hm
    have h1p : 1 - (p.toReal)⁻¹ = 1 / p' := by dsimp [p']; field_simp
    rw [h1p] at hm
    have hle : (q_crit)⁻¹ ≤ (q.toReal)⁻¹ := by
      dsimp [q_crit]; rw [inv_div]; linarith [show 3 * (1 / p') = 3 / p' by ring]
    exact (inv_le_inv₀ hqc_pos hq_r_pos).mp hle
  let r' : ℝ := p' / (p' - 2)
  have hr'_gt1 : 1 < r' := by dsimp [r']; rw [one_lt_div (by linarith)]; linarith
  have hr'_lt2 : r' < 2 := by dsimp [r']; rw [div_lt_iff₀ (by linarith)]; linarith
  let α : ℝ := r' - 1
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  have hloc : ∀ x ∈ S, ∃ (V : Set (Space 2)) (C : ℝ),
      IsOpen V ∧ x ∈ V ∧ 0 < C ∧ ∀ f : SchwartzMap (Space 2) ℂ,
        ∫⁻ ξ in S ∩ V, ‖𝓕 (f : Space 2 → ℂ) ξ‖ₑ ^ q.toReal
          ∂(Measure.hausdorffMeasure ((2 : ℝ) - 1)) ≤
        ENNReal.ofReal C * (eLpNorm (f : Space 2 → ℂ) p volume) ^ q.toReal := by
    intro x hx
    obtain ⟨V, τ, ν, ψ, r, c, M, hV_open, hxV, hr, hc, hM, hτ, hν, horth, hψ_cd, hmono, hmeas⟩ :=
      local_curved_arc hS hx
    obtain ⟨Cext, hCext_pos, hCext⟩ :=
      hH3 p' r c hp'_gt4 hp'_lt6 hr hc ψ hψ_cd hmono (hH1 α hα0 hα1) (hH2 r' hr'_gt1 hr'_lt2)
    let I : Set ℝ := Ioo (-(r / 2)) (r / 2)
    have hI_meas : MeasurableSet I := measurableSet_Ioo
    have hvol_I : volume I = ENNReal.ofReal r := by
      dsimp [I]; rw [Real.volume_Ioo]; congr 1; ring
    have hvol_I_lt : volume I < ⊤ := by rw [hvol_I]; exact ENNReal.ofReal_lt_top
    -- Canonical single-arc restriction at q_crit via duality from hCext
    have hcanon_qc : ∀ f : SchwartzMap (Space 2) ℂ,
        (∫⁻ t in I, ‖𝓕 (f : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t])‖ₑ ^ q_crit) ^ (1 / q_crit) ≤
        ENNReal.ofReal Cext * eLpNorm (f : Space 2 → ℂ) p volume := by
      intro f
      let h : ℝ → ℂ := fun t => 𝓕 (f : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t])
      have hcont_Ff : Continuous (𝓕 (f : Space 2 → ℂ)) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (continuous_inner (𝕜 := ℝ)) f.integrable
      have hψ_contOn : ContinuousOn ψ (Icc (-(r / 2)) (r / 2)) :=
        hψ_cd.continuousOn.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h_contOn : ContinuousOn h (Icc (-(r / 2)) (r / 2)) := by
        refine hcont_Ff.comp_continuousOn ?_
        have hmap : ContinuousOn (fun t : ℝ => (![t, ψ t] : Fin 2 → ℝ)) (Icc (-(r / 2)) (r / 2)) := by
          rw [continuousOn_pi]
          intro i
          fin_cases i
          · exact continuousOn_id
          · exact hψ_contOn
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn hmap
      obtain ⟨Bh, hBh⟩ := isCompact_Icc.exists_bound_of_continuousOn h_contOn
      have hBh_nn : 0 ≤ max Bh 0 := le_max_right _ _
      let g : ℝ → ℂ := Set.indicator I fun t =>
        if h t = 0 then 0 else ((‖h t‖ ^ (q_crit - 2) : ℝ) : ℂ) * starRingEnd ℂ (h t)
      have h_meas_I : Measurable (Set.indicator I h) :=
        continuousOn_indicator_measurable isOpen_Ioo (h_contOn.mono Ioo_subset_Icc_self)
      have hg_meas : Measurable g := by
        have h1 : Measurable (fun t =>
            if Set.indicator I h t = 0 then (0 : ℂ)
            else ((‖Set.indicator I h t‖ ^ (q_crit - 2) : ℝ) : ℂ) *
              starRingEnd ℂ (Set.indicator I h t)) := by
          refine Measurable.ite (measurableSet_eq_fun h_meas_I measurable_const) measurable_const ?_
          exact (Complex.continuous_ofReal.measurable.comp
            (h_meas_I.norm.pow_const _)).mul (Complex.continuous_conj.measurable.comp h_meas_I)
        convert h1 using 1
        ext t
        by_cases ht : t ∈ I
        · simp [g, ht]
        · simp [g, ht]
      have hg_norm : ∀ t ∈ I, ‖g t‖ = ‖h t‖ ^ (q_crit - 1) := by
        intro t ht
        simp only [g, Set.indicator_of_mem ht]
        by_cases h0 : h t = 0
        · rw [if_pos h0, h0, norm_zero, Real.zero_rpow (by linarith)]
        · rw [if_neg h0, norm_mul, Complex.norm_real, RCLike.norm_conj,
            Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          have hpos : 0 < ‖h t‖ := norm_pos_iff.mpr h0
          conv_lhs => rhs; rw [← Real.rpow_one ‖h t‖]
          rw [← Real.rpow_add hpos]; congr 1; ring
      have hg_bdd : ∃ B : ℝ, ∀ t, ‖g t‖ ≤ B := by
        refine ⟨(max Bh 0) ^ (q_crit - 1), fun t => ?_⟩
        by_cases ht : t ∈ I
        · rw [hg_norm t ht]
          exact Real.rpow_le_rpow (norm_nonneg _)
            ((hBh t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)) (by linarith)
        · simp only [g, Set.indicator_of_notMem ht, norm_zero]
          exact Real.rpow_nonneg hBh_nn _
      have hg_mul : ∀ t ∈ I, g t * h t = ((‖h t‖ ^ q_crit : ℝ) : ℂ) := by
        intro t ht
        simp only [g, Set.indicator_of_mem ht]
        by_cases h0 : h t = 0
        · rw [if_pos h0, h0, zero_mul, norm_zero, Real.zero_rpow hqc_pos.ne', Complex.ofReal_zero]
        · rw [if_neg h0, mul_assoc, Complex.conj_mul']
          have hpos : 0 < ‖h t‖ := norm_pos_iff.mpr h0
          rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
          congr 1
          rw [← Real.rpow_natCast ‖h t‖ 2, ← Real.rpow_add hpos]
          congr 1; push_cast; ring
      -- Fubini: ∫ t in I, g t * h t = ∫ x, f x * E g x
      let E : Space 2 → ℂ := fun x =>
        ∫ t in I, Real.fourierChar (-(WithLp.ofLp x 0 * t + WithLp.ofLp x 1 * ψ t)) • g t
      have hfubini : ∫ t in I, g t * h t = ∫ x : Space 2, (f : Space 2 → ℂ) x * E x := by
        have hF_int : Integrable (fun z : ℝ × Space 2 =>
            g z.1 * (Real.fourierChar (-⟪z.2, WithLp.toLp 2 ![z.1, ψ z.1]⟫) •
              (f : Space 2 → ℂ) z.2)) ((volume.restrict I).prod volume) := by
          obtain ⟨Bg, hBg⟩ := hg_bdd
          have hdom : Integrable (fun z : ℝ × Space 2 => Bg * ‖(f : Space 2 → ℂ) z.2‖)
              ((volume.restrict I).prod volume) := by
            have h1 : Integrable (fun _ : ℝ => Bg) (volume.restrict I) :=
              integrableOn_const (hs := hvol_I_lt.ne)
            exact h1.mul_prod f.integrable.norm
          refine hdom.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
          · have hψ_meas : Measurable (Set.indicator I ψ) :=
              continuousOn_indicator_measurable isOpen_Ioo (hψ_contOn.mono Ioo_subset_Icc_self)
            have hchar_cont : Continuous (fun t : ℝ => (Real.fourierChar t : ℂ)) :=
              continuous_subtype_val.comp Real.continuous_fourierChar
            have hpair_ae : AEStronglyMeasurable
                (fun z : ℝ × Space 2 => (Real.fourierChar
                  (-(WithLp.ofLp z.2 0 * z.1 + WithLp.ofLp z.2 1 * Set.indicator I ψ z.1)) : ℂ))
                ((volume.restrict I).prod volume) := by
              have harg : Measurable (fun z : ℝ × Space 2 =>
                  -(WithLp.ofLp z.2 0 * z.1 + WithLp.ofLp z.2 1 * Set.indicator I ψ z.1)) := by
                have h0 : Measurable (fun x : Space 2 => WithLp.ofLp x 0) :=
                  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
                have h1 : Measurable (fun x : Space 2 => WithLp.ofLp x 1) :=
                  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
                exact (((h0.comp measurable_snd).mul measurable_fst).add
                  ((h1.comp measurable_snd).mul (hψ_meas.comp measurable_fst))).neg
              exact (hchar_cont.measurable.comp harg).aestronglyMeasurable
            have hchar_ae : AEStronglyMeasurable
                (fun z : ℝ × Space 2 =>
                  g z.1 * (Real.fourierChar (-⟪z.2, WithLp.toLp 2 ![z.1, ψ z.1]⟫) •
                    (f : Space 2 → ℂ) z.2)) ((volume.restrict I).prod volume) := by
              refine ((hg_meas.comp measurable_fst).aestronglyMeasurable.mul
                (hpair_ae.mul (f.continuous.measurable.comp measurable_snd).aestronglyMeasurable)).congr ?_
              have hmem : ∀ᵐ z : ℝ × Space 2 ∂((volume.restrict I).prod volume), z.1 ∈ I :=
                Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI_meas)
              filter_upwards [hmem] with z hz
              dsimp only [Function.comp_apply, Pi.mul_apply]
              have hinner : ⟪z.2, WithLp.toLp 2 ![z.1, ψ z.1]⟫ =
                  WithLp.ofLp z.2 0 * z.1 + WithLp.ofLp z.2 1 * ψ z.1 := by
                rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
              rw [Set.indicator_of_mem hz, hinner, Circle.smul_def, smul_eq_mul]
            exact hchar_ae
          · rw [norm_mul, Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
            exact mul_le_mul_of_nonneg_right (hBg z.1) (norm_nonneg _)
        calc ∫ t in I, g t * h t
            = ∫ t in I, ∫ x : Space 2,
                g t * (Real.fourierChar (-⟪x, WithLp.toLp 2 ![t, ψ t]⟫) • (f : Space 2 → ℂ) x) := by
                refine setIntegral_congr_fun hI_meas fun t _ => ?_
                change g t * 𝓕 (f : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t]) = _
                rw [Real.fourier_eq, integral_const_mul]
          _ = ∫ x : Space 2, ∫ t in I,
                g t * (Real.fourierChar (-⟪x, WithLp.toLp 2 ![t, ψ t]⟫) • (f : Space 2 → ℂ) x) :=
                integral_integral_swap hF_int
          _ = ∫ x : Space 2, (f : Space 2 → ℂ) x * E x := by
                refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
                dsimp [E]
                rw [← integral_const_mul]
                refine setIntegral_congr_fun hI_meas fun t _ => ?_
                have hinner : ⟪x, WithLp.toLp 2 ![t, ψ t]⟫ =
                    WithLp.ofLp x 0 * t + WithLp.ofLp x 1 * ψ t := by
                  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
                rw [hinner, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring
      let J : ℝ≥0∞ := ∫⁻ t in I, ‖h t‖ₑ ^ q_crit
      have hJ_lt_top : J < ⊤ := by
        have hle : J ≤ ∫⁻ _t in I, ENNReal.ofReal ((max Bh 0) ^ q_crit) := by
          refine setLIntegral_mono' hI_meas fun t ht => ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqc_pos.le]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _)
            ((hBh t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)) hqc_pos.le)
        calc J ≤ ENNReal.ofReal ((max Bh 0) ^ q_crit) * volume I := by
              simpa [setLIntegral_const] using hle
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_I_lt
      have hJ_eq_norm : J = ‖∫ t in I, g t * h t‖ₑ := by
        have hreal : ∫ t in I, g t * h t = ((∫ t in I, ‖h t‖ ^ q_crit : ℝ) : ℂ) := by
          have h1 : ∫ t in I, ((‖h t‖ ^ q_crit : ℝ) : ℂ) = ((∫ t in I, ‖h t‖ ^ q_crit : ℝ) : ℂ) :=
            integral_ofReal
          rw [← h1]
          exact setIntegral_congr_fun hI_meas hg_mul
        have hint : IntegrableOn (fun t => ‖h t‖ ^ q_crit) I volume := by
          refine Integrable.mono' (integrableOn_const (C := (max Bh 0) ^ q_crit) (hs := hvol_I_lt.ne))
            (((h_contOn.mono Ioo_subset_Icc_self).norm.rpow_const (fun _ _ => Or.inr hqc_pos.le)).aestronglyMeasurable hI_meas) ?_
          filter_upwards [ae_restrict_mem hI_meas] with t ht
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _)
            ((hBh t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)) hqc_pos.le
        have hnn : 0 ≤ᵐ[volume.restrict I] fun t => ‖h t‖ ^ q_crit :=
          Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _
        have hnonneg : 0 ≤ ∫ t in I, ‖h t‖ ^ q_crit := integral_nonneg_of_ae hnn
        rw [hreal, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hnonneg,
          ofReal_integral_eq_lintegral_ofReal hint hnn]
        refine setLIntegral_congr_fun hI_meas fun t _ => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqc_pos.le]
      have hE_meas : AEMeasurable (fun x : Space 2 => ‖E x‖ₑ) volume := by
        have hcontE : Continuous E := by
          obtain ⟨Bg, hBg⟩ := hg_bdd
          refine continuous_of_dominated (bound := fun _ => Bg) ?_ ?_ ?_ ?_
          · intro x
            have hψ_meas : Measurable (Set.indicator I ψ) :=
              continuousOn_indicator_measurable isOpen_Ioo (hψ_contOn.mono Ioo_subset_Icc_self)
            have hchar_cont : Continuous (fun t : ℝ => (Real.fourierChar t : ℂ)) :=
              continuous_subtype_val.comp Real.continuous_fourierChar
            have harg : Measurable (fun t : ℝ =>
                -(WithLp.ofLp x 0 * t + WithLp.ofLp x 1 * Set.indicator I ψ t)) :=
              ((measurable_const.mul measurable_id).add (measurable_const.mul hψ_meas)).neg
            refine ((hchar_cont.measurable.comp harg).aestronglyMeasurable.mul
              hg_meas.aestronglyMeasurable).congr ?_
            filter_upwards [ae_restrict_mem hI_meas] with t ht
            dsimp only [Function.comp_apply, Pi.mul_apply]
            rw [Set.indicator_of_mem ht, Circle.smul_def, smul_eq_mul]
          · intro x
            filter_upwards [ae_restrict_mem hI_meas] with t _
            rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
            exact hBg t
          · exact integrableOn_const (hs := hvol_I_lt.ne)
          · filter_upwards [ae_restrict_mem hI_meas] with t _
            have harg : Continuous (fun x : Space 2 =>
                -(WithLp.ofLp x 0 * t + WithLp.ofLp x 1 * ψ t)) := by
              have h0 : Continuous (fun x : Space 2 => WithLp.ofLp x 0) :=
                (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
              have h1 : Continuous (fun x : Space 2 => WithLp.ofLp x 1) :=
                (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
              exact ((h0.mul continuous_const).add (h1.mul continuous_const)).neg
            exact (Real.continuous_fourierChar.comp harg).smul continuous_const
        exact (continuous_enorm.comp hcontE).aemeasurable
      have hJ_le_holder : J ≤ eLpNorm (f : Space 2 → ℂ) p volume *
          (∫⁻ x : Space 2, ‖E x‖ₑ ^ p') ^ (1 / p') := by
        have hp_norm_eq : (∫⁻ x : Space 2, ‖(f : Space 2 → ℂ) x‖ₑ ^ p.toReal) ^ (1 / p.toReal) =
            eLpNorm (f : Space 2 → ℂ) p volume :=
          (eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top).symm
        calc J = ‖∫ x : Space 2, (f : Space 2 → ℂ) x * E x‖ₑ := by rw [hJ_eq_norm, hfubini]
          _ ≤ ∫⁻ x : Space 2, ‖(f : Space 2 → ℂ) x * E x‖ₑ := enorm_integral_le_lintegral_enorm _
          _ = ∫⁻ x : Space 2, ‖(f : Space 2 → ℂ) x‖ₑ * ‖E x‖ₑ := by
              simp_rw [enorm_mul]
          _ ≤ (∫⁻ x : Space 2, ‖(f : Space 2 → ℂ) x‖ₑ ^ p.toReal) ^ (1 / p.toReal) *
                (∫⁻ x : Space 2, ‖E x‖ₑ ^ p') ^ (1 / p') :=
              ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpp'
                (continuous_enorm.comp f.continuous).aemeasurable hE_meas
          _ = eLpNorm (f : Space 2 → ℂ) p volume * (∫⁻ x : Space 2, ‖E x‖ₑ ^ p') ^ (1 / p') := by
              rw [hp_norm_eq]
      have hg_lp_eq :
          (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ ((p' - 3) / p') = J ^ (1 - 1 / q_crit) := by
        have hexp1 : (q_crit - 1) * (p' / (p' - 3)) = q_crit := by
          dsimp [q_crit]; field_simp [show p' - 3 ≠ 0 by linarith]
        have hexp2 : (p' - 3) / p' = 1 - 1 / q_crit := by
          dsimp [q_crit]; field_simp [show p' ≠ 0 by linarith]
        rw [hexp2]
        congr 1
        refine setLIntegral_congr_fun hI_meas fun t ht => ?_
        rw [← ofReal_norm, hg_norm t ht, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
          ← ENNReal.rpow_mul, hexp1, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqc_pos.le,
          ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqc_pos.le]
      have hJ_bound : J ≤ ENNReal.ofReal Cext * eLpNorm (f : Space 2 → ℂ) p volume *
          J ^ (1 - 1 / q_crit) := by
        calc J ≤ eLpNorm (f : Space 2 → ℂ) p volume * (∫⁻ x : Space 2, ‖E x‖ₑ ^ p') ^ (1 / p') :=
              hJ_le_holder
          _ ≤ eLpNorm (f : Space 2 → ℂ) p volume *
                (ENNReal.ofReal Cext * (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ ((p' - 3) / p')) := by
              gcongr
              exact hCext g hg_meas hg_bdd
          _ = ENNReal.ofReal Cext * eLpNorm (f : Space 2 → ℂ) p volume * J ^ (1 - 1 / q_crit) := by
              rw [hg_lp_eq]; ring
      by_cases hJ0 : J = 0
      · change J ^ (1 / q_crit) ≤ _
        rw [hJ0, ENNReal.zero_rpow_of_pos (by positivity)]
        exact zero_le
      · change J ^ (1 / q_crit) ≤ ENNReal.ofReal Cext * eLpNorm (f : Space 2 → ℂ) p volume
        have hJ_split : J = J ^ (1 / q_crit) * J ^ (1 - 1 / q_crit) := by
          rw [← ENNReal.rpow_add _ _ hJ0 hJ_lt_top.ne, add_sub_cancel, ENNReal.rpow_one]
        have hJpow_ne0 : J ^ (1 - 1 / q_crit) ≠ 0 :=
          (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hJ0) hJ_lt_top.ne).ne'
        have hJpow_ne_top : J ^ (1 - 1 / q_crit) ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg (by rw [sub_nonneg, div_le_one hqc_pos]; exact hqc_gt1.le)
            hJ_lt_top.ne
        conv_lhs at hJ_bound => rw [hJ_split]
        exact (ENNReal.mul_le_mul_iff_left hJpow_ne0 hJpow_ne_top).mp hJ_bound
    -- Step down from q_crit to q via Hölder on I, rotate/translate via U, and dominate H^1 on S ∩ V
    let α_q : ℝ := 1 / q.toReal - 1 / q_crit
    have hαq_nn : 0 ≤ α_q := by
      dsimp [α_q]; rw [sub_nonneg]; exact one_div_le_one_div_of_le hq_r_pos hq_le_qc
    let Cq : ℝ := Cext * r ^ α_q
    have hCq_pos : 0 < Cq := mul_pos hCext_pos (Real.rpow_pos_of_pos hr _)
    refine ⟨V, M * Cq ^ q.toReal, hV_open, hxV,
      mul_pos hM (Real.rpow_pos_of_pos hCq_pos _), fun f => ?_⟩
    let U := frameEquiv2 τ ν hτ hν horth
    obtain ⟨gS, hgS_norm, hgS_fourier⟩ := exists_schwartz_fourier_affine_isometry p x U f
    have hU_pt : ∀ t : ℝ, x + U (WithLp.toLp 2 ![t, ψ t]) = x + t • τ + ψ t • ν := by
      intro t
      change x + (WithLp.ofLp (WithLp.toLp 2 ![t, ψ t]) 0 • τ +
        WithLp.ofLp (WithLp.toLp 2 ![t, ψ t]) 1 • ν) = x + t • τ + ψ t • ν
      simp [add_assoc]
    have hcanon_q :
        (∫⁻ t in I, ‖𝓕 (gS : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t])‖ₑ ^ q.toReal) ^ (1 / q.toReal) ≤
        ENNReal.ofReal Cq * eLpNorm (gS : Space 2 → ℂ) p volume := by
      let μI : Measure ℝ := volume.restrict I
      have hle_exp : q ≤ ENNReal.ofReal q_crit := by
        rw [← ENNReal.ofReal_toReal hq_ne_top]
        exact ENNReal.ofReal_le_ofReal hq_le_qc
      have hcont_gS : Continuous (𝓕 (gS : Space 2 → ℂ)) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (continuous_inner (𝕜 := ℝ)) gS.integrable
      have hψ_contI : ContinuousOn ψ I :=
        hψ_cd.continuousOn.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hmeas_g : AEStronglyMeasurable (fun t : ℝ => 𝓕 (gS : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t])) μI := by
        have hmap : ContinuousOn (fun t : ℝ => WithLp.toLp 2 ![t, ψ t]) I := by
          refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn ?_
          rw [continuousOn_pi]; intro i; fin_cases i
          · exact continuousOn_id
          · exact hψ_contI
        exact (hcont_gS.comp_continuousOn hmap).aestronglyMeasurable hI_meas
      have hstep := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μI) hle_exp hmeas_g
      have hq1_eq : eLpNorm (fun t : ℝ => 𝓕 (gS : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t])) q μI =
          (∫⁻ t in I, ‖𝓕 (gS : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t])‖ₑ ^ q.toReal) ^ (1 / q.toReal) :=
        eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne_zero hq_ne_top
      have hqc_ne0 : ENNReal.ofReal q_crit ≠ 0 := (ENNReal.ofReal_pos.mpr hqc_pos).ne'
      have hq2_eq : eLpNorm (fun t : ℝ => 𝓕 (gS : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t]))
            (ENNReal.ofReal q_crit) μI =
          (∫⁻ t in I, ‖𝓕 (gS : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t])‖ₑ ^ q_crit) ^ (1 / q_crit) := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hqc_ne0 ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hqc_pos.le]
      have hμI_univ : μI Set.univ = ENNReal.ofReal r := by
        simp [μI, hvol_I]
      rw [hq1_eq, hq2_eq, ENNReal.toReal_ofReal hqc_pos.le, hμI_univ] at hstep
      calc (∫⁻ t in I, ‖𝓕 (gS : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t])‖ₑ ^ q.toReal) ^ (1 / q.toReal)
          ≤ (∫⁻ t in I, ‖𝓕 (gS : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t])‖ₑ ^ q_crit) ^ (1 / q_crit) *
              (ENNReal.ofReal r) ^ α_q := hstep
        _ ≤ (ENNReal.ofReal Cext * eLpNorm (gS : Space 2 → ℂ) p volume) *
              (ENNReal.ofReal r) ^ α_q := by gcongr; exact hcanon_qc gS
        _ = ENNReal.ofReal Cq * eLpNorm (gS : Space 2 → ℂ) p volume := by
            dsimp [Cq]
            rw [ENNReal.ofReal_mul hCext_pos.le, ENNReal.ofReal_rpow_of_pos hr]
            ring
    let Φ : ℝ → Space 2 := fun t => x + t • τ + ψ t • ν
    let Φ' : ℝ → Space 2 := fun t => if t ∈ I then Φ t else x
    have hΦ_contOn : ContinuousOn Φ I :=
      (continuousOn_const.add (continuousOn_id.smul continuousOn_const)).add
        ((hψ_cd.continuousOn.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).smul
          continuousOn_const)
    have hΦ'_meas : Measurable Φ' := by
      refine measurable_of_isOpen fun W hW => ?_
      have hpre : Φ' ⁻¹' W = (I ∩ Φ ⁻¹' W) ∪ (Iᶜ ∩ {t : ℝ | x ∈ W}) := by
        ext t
        by_cases ht : t ∈ I
        · simp [Φ', ht]
        · simp [Φ', ht]
      rw [hpre]
      have h1 : IsOpen (I ∩ Φ ⁻¹' W) := hΦ_contOn.isOpen_inter_preimage isOpen_Ioo hW
      have h2 : MeasurableSet (Iᶜ ∩ {t : ℝ | x ∈ W}) := by
        by_cases hxW : x ∈ W
        · simp [hxW, hI_meas.compl]
        · simp [hxW]
      exact h1.measurableSet.union h2
    let μ₁ : Measure (Space 2) := (Measure.hausdorffMeasure ((2 : ℝ) - 1)).restrict (S ∩ V)
    let μ₂ : Measure (Space 2) := ENNReal.ofReal M • Measure.map Φ' (volume.restrict I)
    have hμ_le : μ₁ ≤ μ₂ := by
      refine Measure.le_iff.mpr fun A hA => ?_
      simp only [μ₁, μ₂, Measure.restrict_apply hA, Measure.smul_apply, smul_eq_mul,
        Measure.map_apply hΦ'_meas hA, Measure.restrict_apply (hΦ'_meas hA)]
      have hset_eq : Φ' ⁻¹' A ∩ I = {t ∈ I | Φ t ∈ A} := by
        ext t
        by_cases ht : t ∈ I <;> simp [Φ', ht]
      rw [hset_eq, Set.inter_comm A (S ∩ V)]
      exact hmeas A hA
    have hcont_Ff : Continuous (𝓕 (f : Space 2 → ℂ)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (continuous_inner (𝕜 := ℝ)) f.integrable
    have hmeas_Ff : Measurable (fun ξ : Space 2 => ‖𝓕 (f : Space 2 → ℂ) ξ‖ₑ ^ q.toReal) :=
      (continuous_enorm.comp hcont_Ff).measurable.pow_const q.toReal
    have hqpow :
        ∫⁻ t in I, ‖𝓕 (f : Space 2 → ℂ) (Φ t)‖ₑ ^ q.toReal ≤
        ENNReal.ofReal (Cq ^ q.toReal) * (eLpNorm (f : Space 2 → ℂ) p volume) ^ q.toReal := by
      have h := ENNReal.rpow_le_rpow hcanon_q hq_r_pos.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_r_pos.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hq_r_pos.le, ENNReal.ofReal_rpow_of_pos hCq_pos,
        hgS_norm] at h
      have heq : ∫⁻ t in I, ‖𝓕 (f : Space 2 → ℂ) (Φ t)‖ₑ ^ q.toReal =
          ∫⁻ t in I, ‖𝓕 (gS : Space 2 → ℂ) (WithLp.toLp 2 ![t, ψ t])‖ₑ ^ q.toReal := by
        refine setLIntegral_congr_fun hI_meas fun t _ => ?_
        rw [hgS_fourier, hU_pt t]
      rwa [heq]
    calc ∫⁻ ξ in S ∩ V, ‖𝓕 (f : Space 2 → ℂ) ξ‖ₑ ^ q.toReal
          ∂(Measure.hausdorffMeasure ((2 : ℝ) - 1))
        ≤ ∫⁻ ξ, ‖𝓕 (f : Space 2 → ℂ) ξ‖ₑ ^ q.toReal ∂μ₂ := lintegral_mono' hμ_le le_rfl
      _ = ENNReal.ofReal M * ∫⁻ t in I, ‖𝓕 (f : Space 2 → ℂ) (Φ' t)‖ₑ ^ q.toReal := by
          dsimp [μ₂]; rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hmeas_Ff hΦ'_meas]
      _ = ENNReal.ofReal M * ∫⁻ t in I, ‖𝓕 (f : Space 2 → ℂ) (Φ t)‖ₑ ^ q.toReal := by
          congr 1; refine setLIntegral_congr_fun hI_meas fun t ht => by simp [Φ', ht]
      _ ≤ ENNReal.ofReal M *
            (ENNReal.ofReal (Cq ^ q.toReal) * (eLpNorm (f : Space 2 → ℂ) p volume) ^ q.toReal) := by
          gcongr
      _ = ENNReal.ofReal (M * Cq ^ q.toReal) * (eLpNorm (f : Space 2 → ℂ) p volume) ^ q.toReal := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hM.le]
  choose V C hV_open hV_mem hC_pos hC_bound using hloc
  have hcov : S ⊆ ⋃ x : S, V x.1 x.2 := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hV_mem x hx⟩
  obtain ⟨t, ht⟩ := hS.2.1.elim_finite_subcover (fun x : S => V x.1 x.2)
    (fun x => hV_open x.1 x.2) hcov
  have hsub : S ⊆ ⋃ x ∈ t, (S ∩ V x.1 x.2) := by
    intro y hy
    obtain ⟨x, hxt, hyV⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact Set.mem_iUnion₂.mpr ⟨x, hxt, hy, hyV⟩
  let Csum : ℝ := (∑ x ∈ t, C x.1 x.2) + 1
  have hCsum_pos : 0 < Csum := by
    have hnn : 0 ≤ ∑ x ∈ t, C x.1 x.2 := Finset.sum_nonneg fun x _ => (hC_pos x.1 x.2).le
    linarith
  refine ⟨Csum ^ (1 / q.toReal), Real.rpow_pos_of_pos hCsum_pos _, fun f => ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne_zero hq_ne_top]
  have hsum_le : ∫⁻ ξ in S, ‖𝓕 (f : Space 2 → ℂ) ξ‖ₑ ^ q.toReal
        ∂(Measure.hausdorffMeasure ((2 : ℝ) - 1)) ≤
      ENNReal.ofReal Csum * (eLpNorm (f : Space 2 → ℂ) p volume) ^ q.toReal := by
    calc ∫⁻ ξ in S, ‖𝓕 (f : Space 2 → ℂ) ξ‖ₑ ^ q.toReal
            ∂(Measure.hausdorffMeasure ((2 : ℝ) - 1))
        ≤ ∫⁻ ξ in ⋃ x ∈ t, (S ∩ V x.1 x.2), ‖𝓕 (f : Space 2 → ℂ) ξ‖ₑ ^ q.toReal
            ∂(Measure.hausdorffMeasure ((2 : ℝ) - 1)) := lintegral_mono_set hsub
      _ ≤ ∑ x ∈ t, ∫⁻ ξ in S ∩ V x.1 x.2, ‖𝓕 (f : Space 2 → ℂ) ξ‖ₑ ^ q.toReal
            ∂(Measure.hausdorffMeasure ((2 : ℝ) - 1)) := lintegral_biUnion_finset_le _ t _ _
      _ ≤ ∑ x ∈ t, ENNReal.ofReal (C x.1 x.2) *
            (eLpNorm (f : Space 2 → ℂ) p volume) ^ q.toReal :=
          Finset.sum_le_sum fun x _ => hC_bound x.1 x.2 f
      _ = (∑ x ∈ t, ENNReal.ofReal (C x.1 x.2)) *
            (eLpNorm (f : Space 2 → ℂ) p volume) ^ q.toReal := (Finset.sum_mul _ _ _).symm
      _ ≤ ENNReal.ofReal Csum * (eLpNorm (f : Space 2 → ℂ) p volume) ^ q.toReal := by
          gcongr
          rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => (hC_pos x.1 x.2).le)]
          exact ENNReal.ofReal_le_ofReal (by dsimp [Csum]; linarith)
  calc (∫⁻ ξ in S, ‖𝓕 (f : Space 2 → ℂ) ξ‖ₑ ^ q.toReal
          ∂(Measure.hausdorffMeasure ((2 : ℝ) - 1))) ^ (1 / q.toReal)
      ≤ (ENNReal.ofReal Csum *
          (eLpNorm (f : Space 2 → ℂ) p volume) ^ q.toReal) ^ (1 / q.toReal) :=
        ENNReal.rpow_le_rpow hsum_le (by positivity)
    _ = (ENNReal.ofReal Csum) ^ (1 / q.toReal) *
          ((eLpNorm (f : Space 2 → ℂ) p volume) ^ q.toReal) ^ (1 / q.toReal) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (Csum ^ (1 / q.toReal)) *
          eLpNorm (f : Space 2 → ℂ) p volume := by
        rw [ENNReal.ofReal_rpow_of_pos hCsum_pos, ← ENNReal.rpow_mul,
          mul_one_div_cancel hq_r_pos.ne', ENNReal.rpow_one]

end OMA.R_mo_294500_R1_H4_R1_H4_R1_H1_R1

namespace Child0

-- Credit: @bigdegenenergy

namespace OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H1

open MeasureTheory Set Filter
open scoped ENNReal Topology

-- 1. Finite 1D Vitali 3x covering lemma for open intervals

private lemma vitali_three_finite {ι : Type*} [DecidableEq ι] (s : Finset ι) (c r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 < r i) :
    ∃ t : Finset ι, t ⊆ s ∧
      Set.Pairwise (t : Set ι)
        (fun i j => Disjoint (Ioo (c i - r i) (c i + r i)) (Ioo (c j - r j) (c j + r j))) ∧
      (⋃ i ∈ s, Ioo (c i - r i) (c i + r i)) ⊆
        ⋃ j ∈ t, Ioo (c j - 3 * r j) (c j + 3 * r j) := by
  classical
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | h k ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    · obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image s r hs
      let s' : Finset ι :=
        s.filter (fun i =>
          Disjoint (Ioo (c i - r i) (c i + r i)) (Ioo (c m - r m) (c m + r m)))
      have hs'_sub : s' ⊆ s := Finset.filter_subset _ s
      have hm_not_mem : m ∉ s' := by
        intro hm'
        have hdisj : Disjoint (Ioo (c m - r m) (c m + r m)) (Ioo (c m - r m) (c m + r m)) :=
          (Finset.mem_filter.mp hm').2
        have hcm : c m ∈ Ioo (c m - r m) (c m + r m) := by
          have hrm := hr m hm_mem
          exact ⟨by linarith, by linarith⟩
        exact Set.disjoint_left.mp hdisj hcm hcm
      have hs'_lt : s'.card < k := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hs'_sub, fun h => hm_not_mem (h ▸ hm_mem)⟩)
      obtain ⟨t', ht'_sub, ht'_disj, ht'_cov⟩ :=
        ih s'.card hs'_lt s' (fun i hi => hr i (hs'_sub hi)) rfl
      refine ⟨insert m t', Finset.insert_subset hm_mem (ht'_sub.trans hs'_sub), ?_, ?_⟩
      · rw [Finset.coe_insert]
        refine ht'_disj.insert fun j hj _ => ?_
        have hdisj := (Finset.mem_filter.mp (ht'_sub hj)).2
        exact ⟨hdisj.symm, hdisj⟩
      · intro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨i, hi_mem, hx_i⟩
        by_cases hi' : i ∈ s'
        · have hx' : x ∈ ⋃ j ∈ t', Ioo (c j - 3 * r j) (c j + 3 * r j) :=
            ht'_cov (Set.mem_iUnion₂.mpr ⟨i, hi', hx_i⟩)
          rcases Set.mem_iUnion₂.mp hx' with ⟨j, hj, hxj⟩
          exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hj, hxj⟩
        · have hnotdisj :
              ¬ Disjoint (Ioo (c i - r i) (c i + r i)) (Ioo (c m - r m) (c m + r m)) := by
            intro hdisj
            exact hi' (Finset.mem_filter.mpr ⟨hi_mem, hdisj⟩)
          rw [Set.not_disjoint_iff] at hnotdisj
          rcases hnotdisj with ⟨y, hy_i, hy_m⟩
          have hri_le : r i ≤ r m := hm_max i hi_mem
          refine Set.mem_iUnion₂.mpr ⟨m, Finset.mem_insert_self m t', ?_⟩
          exact ⟨by linarith [hx_i.1, hy_i.2, hy_m.1], by linarith [hx_i.2, hy_i.1, hy_m.2]⟩

-- 2. 1D Hardy-Littlewood maximal function and weak-type (1, 1)

private noncomputable def hlMax (g : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ y in Ioo (x - r) (x + r), g y

private lemma lintegral_Ioo_le_hlMax (g : ℝ → ℝ≥0∞) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in Ioo (x - r) (x + r), g y ≤ ENNReal.ofReal (2 * r) * hlMax g x := by
  have h2r_pos : (0 : ℝ) < 2 * r := by positivity
  have hle : (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ y in Ioo (x - r) (x + r), g y ≤ hlMax g x :=
    le_iSup₂_of_le r hr le_rfl
  calc ∫⁻ y in Ioo (x - r) (x + r), g y
      = ENNReal.ofReal (2 * r) * ((ENNReal.ofReal (2 * r))⁻¹ *
          ∫⁻ y in Ioo (x - r) (x + r), g y) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h2r_pos).ne'
          ENNReal.ofReal_ne_top, one_mul]
    _ ≤ ENNReal.ofReal (2 * r) * hlMax g x := by gcongr

private lemma isOpen_hlMax_gt (g : ℝ → ℝ≥0∞) (a : ℝ≥0∞) :
    IsOpen {x : ℝ | a < hlMax g x} := by
  rw [Metric.isOpen_iff]
  intro x hx
  change a < hlMax g x at hx
  rcases lt_iSup_iff.mp hx with ⟨r, hxr⟩
  rcases lt_iSup_iff.mp hxr with ⟨hr, hlt⟩
  let I : ℝ≥0∞ := ∫⁻ y in Ioo (x - r) (x + r), g y
  change a < (ENNReal.ofReal (2 * r))⁻¹ * I at hlt
  have ha_ne_top : a ≠ ⊤ := ne_top_of_lt hlt
  have hstep : ∃ δ : ℝ, 0 < δ ∧ a < (ENNReal.ofReal (2 * (r + δ)))⁻¹ * I := by
    by_cases hI : I = ⊤
    · refine ⟨1, zero_lt_one, ?_⟩
      have hpos : (ENNReal.ofReal (2 * (r + 1)))⁻¹ ≠ 0 := by
        exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
      rw [hI, ENNReal.mul_top hpos]
      exact lt_top_iff_ne_top.mpr ha_ne_top
    · by_cases ha0 : a = 0
      · refine ⟨1, zero_lt_one, ?_⟩
        rw [ha0]
        have hI0 : I ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hlt
          exact not_lt_zero hlt
        exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) hI0
      · have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 ha_ne_top
        have h2r_pos : 0 < 2 * r := by positivity
        have hprod_lt : a * ENNReal.ofReal (2 * r) < I := by
          calc a * ENNReal.ofReal (2 * r)
              < ((ENNReal.ofReal (2 * r))⁻¹ * I) * ENNReal.ofReal (2 * r) :=
                ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr h2r_pos).ne'
                  ENNReal.ofReal_ne_top hlt
            _ = I := by
                rw [mul_comm, ← mul_assoc,
                  ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h2r_pos).ne'
                    ENNReal.ofReal_ne_top, one_mul]
        have hreal_lt : a.toReal * (2 * r) < I.toReal := by
          have h := ENNReal.toReal_strict_mono hI hprod_lt
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal h2r_pos.le] at h
        let δ : ℝ := (I.toReal / (2 * a.toReal) - r) / 2
        have hδ_pos : 0 < δ := by
          dsimp [δ]
          have h1 : r < I.toReal / (2 * a.toReal) := by
            rw [lt_div_iff₀ (by positivity)]
            linarith
          linarith
        refine ⟨δ, hδ_pos, ?_⟩
        have h2rd_pos : 0 < 2 * (r + δ) := by linarith
        have hreal_lt2 : a.toReal * (2 * (r + δ)) < I.toReal := by
          dsimp [δ]
          have h1 : a.toReal * (2 * (r + (I.toReal / (2 * a.toReal) - r) / 2)) =
              (a.toReal * (2 * r) + I.toReal) / 2 := by
            field_simp [ha_pos.ne']
            ring
          linarith
        have hprod_lt2 : a * ENNReal.ofReal (2 * (r + δ)) < I := by
          have hI_pos : 0 < I.toReal := lt_trans (mul_pos ha_pos h2rd_pos) hreal_lt2
          rw [← ENNReal.ofReal_toReal ha_ne_top, ← ENNReal.ofReal_toReal hI,
            ← ENNReal.ofReal_mul ha_pos.le]
          exact (ENNReal.ofReal_lt_ofReal_iff hI_pos).mpr hreal_lt2
        calc a = (ENNReal.ofReal (2 * (r + δ)))⁻¹ * (a * ENNReal.ofReal (2 * (r + δ))) := by
              rw [mul_comm a, ← mul_assoc,
                ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h2rd_pos).ne'
                  ENNReal.ofReal_ne_top, one_mul]
          _ < (ENNReal.ofReal (2 * (r + δ)))⁻¹ * I :=
              ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
                (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr h2rd_pos).ne') hprod_lt2
  rcases hstep with ⟨δ, hδ_pos, hδ_lt⟩
  refine ⟨δ, hδ_pos, fun y hy => ?_⟩
  have hyx : |y - x| < δ := by simpa [Real.dist_eq] using hy
  have hsub : Ioo (x - r) (x + r) ⊆ Ioo (y - (r + δ)) (y + (r + δ)) := by
    intro z hz
    have h1 := abs_lt.mp hyx
    exact ⟨by linarith [hz.1, h1.2], by linarith [hz.2, h1.1]⟩
  calc a < (ENNReal.ofReal (2 * (r + δ)))⁻¹ * I := hδ_lt
    _ ≤ (ENNReal.ofReal (2 * (r + δ)))⁻¹ * ∫⁻ z in Ioo (y - (r + δ)) (y + (r + δ)), g z := by
        gcongr
        exact lintegral_mono_set hsub
    _ ≤ hlMax g y := le_iSup₂_of_le (r + δ) (by linarith) le_rfl

private lemma measurable_hlMax (g : ℝ → ℝ≥0∞) : Measurable (hlMax g) :=
  measurable_of_Ioi fun a => (isOpen_hlMax_gt g a).measurableSet

private lemma hlMax_add_le {g₁ g₂ : ℝ → ℝ≥0∞} (hg₁ : Measurable g₁) (x : ℝ) :
    hlMax (fun y => g₁ y + g₂ y) x ≤ hlMax g₁ x + hlMax g₂ x := by
  refine iSup₂_le fun r hr => ?_
  rw [lintegral_add_left hg₁, mul_add]
  exact add_le_add (le_iSup₂_of_le r hr le_rfl) (le_iSup₂_of_le r hr le_rfl)

private lemma hlMax_le_const {g : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (hg : ∀ y, g y ≤ c) (x : ℝ) :
    hlMax g x ≤ c := by
  refine iSup₂_le fun r hr => ?_
  have h2r : 0 < 2 * r := by positivity
  calc (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ y in Ioo (x - r) (x + r), g y
      ≤ (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ _y in Ioo (x - r) (x + r), c := by
        gcongr
        exact hg _
    _ = (ENNReal.ofReal (2 * r))⁻¹ * (c * volume (Ioo (x - r) (x + r))) := by
        rw [setLIntegral_const]
    _ = (ENNReal.ofReal (2 * r))⁻¹ * (c * ENNReal.ofReal (2 * r)) := by
        rw [Real.volume_Ioo]
        ring_nf
    _ = c := by
        rw [mul_comm c, ← mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h2r).ne' ENNReal.ofReal_ne_top, one_mul]

private lemma hlMax_weak_type_one (g : ℝ → ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    volume {x : ℝ | ENNReal.ofReal t < hlMax g x} ≤
      ENNReal.ofReal (3 / t) * ∫⁻ y : ℝ, g y := by
  let U : Set ℝ := {x : ℝ | ENNReal.ofReal t < hlMax g x}
  have hU_open : IsOpen U := isOpen_hlMax_gt g (ENNReal.ofReal t)
  rw [hU_open.measure_eq_iSup_isCompact volume]
  refine iSup₂_le fun K hKU => iSup_le fun hK => ?_
  have hex : ∀ x : K, ∃ r : ℝ, 0 < r ∧
      ENNReal.ofReal t < (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ y in Ioo (x.1 - r) (x.1 + r), g y := by
    intro x
    have hx : ENNReal.ofReal t < hlMax g x.1 := hKU x.2
    rcases lt_iSup_iff.mp hx with ⟨r, hxr⟩
    rcases lt_iSup_iff.mp hxr with ⟨hr, hlt⟩
    exact ⟨r, hr, hlt⟩
  choose r hr_pos hr_lt using hex
  have hcov : K ⊆ ⋃ x : K, Ioo (x.1 - r x) (x.1 + r x) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by linarith [hr_pos ⟨x, hx⟩], by linarith [hr_pos ⟨x, hx⟩]⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => Ioo (x.1 - r x) (x.1 + r x))
    (fun _ => isOpen_Ioo) hcov
  obtain ⟨t', ht'_sub, ht'_disj, ht'_cov⟩ :=
    vitali_three_finite s (fun x : K => x.1) r (fun x _ => hr_pos x)
  have hK_sub : K ⊆ ⋃ j ∈ t', Ioo (j.1 - 3 * r j) (j.1 + 3 * r j) :=
    hs.trans ht'_cov
  have hmeas_I : ∀ j ∈ t',
      volume (Ioo (j.1 - 3 * r j) (j.1 + 3 * r j)) ≤
        ENNReal.ofReal (3 / t) * ∫⁻ y in Ioo (j.1 - r j) (j.1 + r j), g y := by
    intro j _
    have hrj : 0 < r j := hr_pos j
    have h2rj : 0 < 2 * r j := by positivity
    have hbound : ENNReal.ofReal t * ENNReal.ofReal (2 * r j) ≤
        ∫⁻ y in Ioo (j.1 - r j) (j.1 + r j), g y := by
      calc ENNReal.ofReal t * ENNReal.ofReal (2 * r j)
          ≤ ((ENNReal.ofReal (2 * r j))⁻¹ *
              ∫⁻ y in Ioo (j.1 - r j) (j.1 + r j), g y) * ENNReal.ofReal (2 * r j) := by
            gcongr
            exact (hr_lt j).le
        _ = ∫⁻ y in Ioo (j.1 - r j) (j.1 + r j), g y := by
            rw [mul_comm, ← mul_assoc,
              ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h2rj).ne' ENNReal.ofReal_ne_top,
              one_mul]
    calc volume (Ioo (j.1 - 3 * r j) (j.1 + 3 * r j))
        = ENNReal.ofReal (6 * r j) := by
          rw [Real.volume_Ioo]
          ring_nf
      _ = ENNReal.ofReal (3 / t) * (ENNReal.ofReal t * ENNReal.ofReal (2 * r j)) := by
          rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp [ht.ne']
          ring
      _ ≤ ENNReal.ofReal (3 / t) * ∫⁻ y in Ioo (j.1 - r j) (j.1 + r j), g y := by
          gcongr
  calc volume K
      ≤ volume (⋃ j ∈ t', Ioo (j.1 - 3 * r j) (j.1 + 3 * r j)) := measure_mono hK_sub
    _ ≤ ∑ j ∈ t', volume (Ioo (j.1 - 3 * r j) (j.1 + 3 * r j)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ t', ENNReal.ofReal (3 / t) * ∫⁻ y in Ioo (j.1 - r j) (j.1 + r j), g y :=
        Finset.sum_le_sum hmeas_I
    _ = ENNReal.ofReal (3 / t) * ∑ j ∈ t', ∫⁻ y in Ioo (j.1 - r j) (j.1 + r j), g y :=
        (Finset.mul_sum _ _ _).symm
    _ = ENNReal.ofReal (3 / t) *
          ∫⁻ y in ⋃ j ∈ t', Ioo (j.1 - r j) (j.1 + r j), g y := by
        rw [lintegral_biUnion_finset ht'_disj (fun _ _ => measurableSet_Ioo)]
    _ ≤ ENNReal.ofReal (3 / t) * ∫⁻ y : ℝ, g y := by
        gcongr
        exact Measure.restrict_le_self

-- 3. ENNReal layercake formula and strong-type (p, p) for hlMax

private lemma lintegral_Ioo_rpow_of_pos {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) :
    ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (p - 1)) = ENNReal.ofReal (r ^ p / p) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Real.zero_rpow hp.ne']
  · have hIoc : Ioc (0 : ℝ) r = Ioo (0 : ℝ) r ∪ {r} := by
      ext t
      simp only [mem_Ioc, mem_union, mem_Ioo, mem_singleton_iff]
      constructor
      · rintro ⟨ht0, htr⟩
        rcases htr.eq_or_lt with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨ht0, hlt⟩
      · rintro (⟨ht0, hlt⟩ | rfl)
        · exact ⟨ht0, hlt.le⟩
        · exact ⟨hr_pos, le_rfl⟩
    have hdisj : Disjoint (Ioo (0 : ℝ) r) {r} := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      rw [mem_singleton_iff] at ht2
      linarith [ht1.2]
    have heq : ∫⁻ t in Ioc (0 : ℝ) r, ENNReal.ofReal (t ^ (p - 1)) =
        ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (p - 1)) := by
      rw [hIoc, lintegral_union (measurableSet_singleton r) hdisj,
        Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure, add_zero]
    rw [← heq]
    have h1 : -1 < p - 1 := by linarith
    have hint : IntervalIntegrable (fun t : ℝ => t ^ (p - 1)) volume 0 r :=
      intervalIntegral.intervalIntegrable_rpow' h1
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 r)] fun t : ℝ => t ^ (p - 1) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
      exact Real.rpow_nonneg ht.1.le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn, ← intervalIntegral.integral_of_le hr,
      integral_rpow (Or.inl h1)]
    simp [Real.zero_rpow hp.ne']

private lemma ennreal_rpow_eq_lintegral (a : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    a ^ p = ENNReal.ofReal p *
      ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | ENNReal.ofReal t < a}.indicator (fun t => ENNReal.ofReal (t ^ (p - 1))) t := by
  by_cases ha : a = ⊤
  · subst ha
    rw [ENNReal.top_rpow_of_pos hp]
    have hinf : ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | ENNReal.ofReal t < (⊤ : ℝ≥0∞)}.indicator
          (fun t => ENNReal.ofReal (t ^ (p - 1))) t = ⊤ := by
      have hind : ∀ t : ℝ, {t : ℝ | ENNReal.ofReal t < (⊤ : ℝ≥0∞)}.indicator
          (fun t => ENNReal.ofReal (t ^ (p - 1))) t = ENNReal.ofReal (t ^ (p - 1)) := by
        intro t
        simp [ENNReal.ofReal_lt_top]
      simp_rw [hind]
      rw [eq_top_iff]
      refine le_of_forall_lt fun b hb => ?_
      have hb_ne_top : b ≠ ⊤ := ne_top_of_lt hb
      let R : ℝ := (max (b.toReal * p + 1) 1) ^ (1 / p)
      have hR_pos : 0 < R := by positivity
      have hsub : Ioo (0 : ℝ) R ⊆ Ioi (0 : ℝ) := fun t ht => ht.1
      have hle : ENNReal.ofReal (R ^ p / p) ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) := by
        rw [← lintegral_Ioo_rpow_of_pos hp hR_pos.le]
        exact lintegral_mono_set hsub
      have hRp : R ^ p / p = max (b.toReal * p + 1) 1 / p := by
        dsimp [R]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
      have hblt : b < ENNReal.ofReal (R ^ p / p) := by
        have hb_eq : b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb_ne_top).symm
        rw [hRp]
        conv_lhs => rw [hb_eq]
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        have hmax : b.toReal * p + 1 ≤ max (b.toReal * p + 1) 1 := le_max_left _ _
        rw [lt_div_iff₀ hp]
        linarith
      exact hblt.trans_le hle
    rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne']
  · let r : ℝ := a.toReal
    have hr : 0 ≤ r := ENNReal.toReal_nonneg
    have ha_eq : a = ENNReal.ofReal r := (ENNReal.ofReal_toReal ha).symm
    have hset : Ioi (0 : ℝ) ∩ {t : ℝ | ENNReal.ofReal t < a} = Ioo 0 r := by
      ext t
      simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, mem_Ioo, ha_eq]
      constructor
      · rintro ⟨ht0, htlt⟩
        exact ⟨ht0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).mp htlt⟩
      · rintro ⟨ht0, htr⟩
        exact ⟨ht0, (ENNReal.ofReal_lt_ofReal_iff (ht0.trans htr)).mpr htr⟩
    have hmeas_lt : MeasurableSet {t : ℝ | ENNReal.ofReal t < a} :=
      measurableSet_lt ENNReal.measurable_ofReal measurable_const
    rw [lintegral_indicator hmeas_lt, Measure.restrict_restrict hmeas_lt, Set.inter_comm, hset,
      lintegral_Ioo_rpow_of_pos hp hr, ← ENNReal.ofReal_mul hp.le,
      mul_div_cancel₀ _ hp.ne', ha_eq, ENNReal.ofReal_rpow_of_nonneg hr hp.le]

private lemma lintegral_rpow_eq_layercake {f : ℝ → ℝ≥0∞} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x : ℝ, f x ^ p =
      ENNReal.ofReal p *
        ∫⁻ t in Ioi (0 : ℝ), volume {x : ℝ | ENNReal.ofReal t < f x} * ENNReal.ofReal (t ^ (p - 1)) := by
  simp_rw [ennreal_rpow_eq_lintegral _ hp]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have hmeas_prod : Measurable (Function.uncurry fun x t : ℝ =>
      {t : ℝ | ENNReal.ofReal t < f x}.indicator (fun t => ENNReal.ofReal (t ^ (p - 1))) t) := by
    have hset : MeasurableSet {q : ℝ × ℝ | ENNReal.ofReal q.2 < f q.1} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hf.comp measurable_fst)
    have hfun : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (q.2 ^ (p - 1))) :=
      ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)
    convert hfun.indicator hset using 1
    ext ⟨x, t⟩
    by_cases h : ENNReal.ofReal t < f x <;> simp [Function.uncurry, h]
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hsetx : MeasurableSet {x : ℝ | ENNReal.ofReal t < f x} :=
    measurableSet_lt measurable_const hf
  have hrew : (fun x : ℝ =>
      {t' : ℝ | ENNReal.ofReal t' < f x}.indicator (fun u => ENNReal.ofReal (u ^ (p - 1))) t) =
      {x : ℝ | ENNReal.ofReal t < f x}.indicator (fun _ => ENNReal.ofReal (t ^ (p - 1))) := by
    ext x
    by_cases h : ENNReal.ofReal t < f x <;> simp [h]
  rw [hrew, lintegral_indicator hsetx, setLIntegral_const, mul_comm]

private lemma hlMax_strong_type {p : ℝ} (hp : 1 < p) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : ℝ, hlMax g x ^ p ≤
      ENNReal.ofReal (6 * p * (2 : ℝ) ^ (p - 1) / (p - 1)) * ∫⁻ x : ℝ, g x ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  rw [lintegral_rpow_eq_layercake (measurable_hlMax g) hp0]
  have htail : ∀ t : ℝ, 0 < t →
      volume {x : ℝ | ENNReal.ofReal t < hlMax g x} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ENNReal.ofReal 6 *
          ∫⁻ y : ℝ, {y : ℝ | ENNReal.ofReal (t / 2) < g y}.indicator
            (fun y => g y * ENNReal.ofReal (t ^ (p - 2))) y := by
    intro t ht
    let S : Set ℝ := {y : ℝ | ENNReal.ofReal (t / 2) < g y}
    have hS : MeasurableSet S := measurableSet_lt measurable_const hg
    let g₁ : ℝ → ℝ≥0∞ := S.indicator g
    let g₂ : ℝ → ℝ≥0∞ := Sᶜ.indicator g
    have hg₁_meas : Measurable g₁ := hg.indicator hS
    have hg_eq : g = fun y => g₁ y + g₂ y := by
      ext y
      by_cases hy : y ∈ S <;> simp [g₁, g₂, hy]
    have hg₂_le : ∀ y, g₂ y ≤ ENNReal.ofReal (t / 2) := by
      intro y
      by_cases hy : y ∈ S
      · simp [g₂, hy]
      · simp only [g₂, Set.indicator_of_mem (Set.mem_compl hy)]
        exact le_of_not_gt hy
    have hsub : {x : ℝ | ENNReal.ofReal t < hlMax g x} ⊆
        {x : ℝ | ENNReal.ofReal (t / 2) < hlMax g₁ x} := by
      intro x hx
      change ENNReal.ofReal t < hlMax g x at hx
      change ENNReal.ofReal (t / 2) < hlMax g₁ x
      have hle : hlMax g x ≤ hlMax g₁ x + ENNReal.ofReal (t / 2) := by
        rw [hg_eq]
        exact (hlMax_add_le hg₁_meas x).trans (add_le_add le_rfl (hlMax_le_const hg₂_le x))
      have hhalf : ENNReal.ofReal t = ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
      by_contra hnot
      push Not at hnot
      have hle2 : hlMax g x ≤ ENNReal.ofReal t := by
        rw [hhalf]
        exact hle.trans (add_le_add hnot le_rfl)
      exact (not_le_of_gt hx) hle2
    have hweak := hlMax_weak_type_one g₁ (by linarith : 0 < t / 2)
    have h6 : ENNReal.ofReal (3 / (t / 2)) * ENNReal.ofReal (t ^ (p - 1)) =
        ENNReal.ofReal 6 * ENNReal.ofReal (t ^ (p - 2)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      have hpow : t ^ (p - 1) / t = t ^ (p - 2) := by
        conv_rhs => rw [show p - 2 = (p - 1) - 1 by ring, Real.rpow_sub ht, Real.rpow_one]
      calc 3 / (t / 2) * t ^ (p - 1) = 6 * (t ^ (p - 1) / t) := by field_simp [ht.ne']; ring
        _ = 6 * t ^ (p - 2) := by rw [hpow]
    calc volume {x : ℝ | ENNReal.ofReal t < hlMax g x} * ENNReal.ofReal (t ^ (p - 1))
        ≤ volume {x : ℝ | ENNReal.ofReal (t / 2) < hlMax g₁ x} * ENNReal.ofReal (t ^ (p - 1)) := by
          gcongr
      _ ≤ (ENNReal.ofReal (3 / (t / 2)) * ∫⁻ y : ℝ, g₁ y) * ENNReal.ofReal (t ^ (p - 1)) := by
          gcongr
      _ = (ENNReal.ofReal (3 / (t / 2)) * ENNReal.ofReal (t ^ (p - 1))) * ∫⁻ y : ℝ, g₁ y := by
          ring
      _ = ENNReal.ofReal 6 * ((∫⁻ y : ℝ, g₁ y) * ENNReal.ofReal (t ^ (p - 2))) := by
          rw [h6]; ring
      _ = ENNReal.ofReal 6 *
            ∫⁻ y : ℝ, S.indicator (fun y => g y * ENNReal.ofReal (t ^ (p - 2))) y := by
          congr 1
          rw [← lintegral_mul_const _ hg₁_meas]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ S <;> simp [g₁, hy]
  have hmeas_swap : Measurable (Function.uncurry fun t y : ℝ =>
      {y' : ℝ | ENNReal.ofReal (t / 2) < g y'}.indicator
        (fun y' => g y' * ENNReal.ofReal (t ^ (p - 2))) y) := by
    have hset : MeasurableSet {q : ℝ × ℝ | ENNReal.ofReal (q.1 / 2) < g q.2} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_fst.div_const 2))
        (hg.comp measurable_snd)
    have hfun : Measurable (fun q : ℝ × ℝ => g q.2 * ENNReal.ofReal (q.1 ^ (p - 2))) :=
      (hg.comp measurable_snd).mul
        (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _))
    convert hfun.indicator hset using 1
    ext ⟨t, y⟩
    by_cases h : ENNReal.ofReal (t / 2) < g y <;> simp [Function.uncurry, h]
  have hinner : ∀ y : ℝ,
      ∫⁻ t in Ioi (0 : ℝ),
        {y' : ℝ | ENNReal.ofReal (t / 2) < g y'}.indicator
          (fun y' => g y' * ENNReal.ofReal (t ^ (p - 2))) y =
      ENNReal.ofReal ((2 : ℝ) ^ (p - 1) / (p - 1)) * g y ^ p := by
    intro y
    have hrew : ∀ t ∈ Ioi (0 : ℝ),
        {y' : ℝ | ENNReal.ofReal (t / 2) < g y'}.indicator
          (fun y' => g y' * ENNReal.ofReal (t ^ (p - 2))) y =
        g y * {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal 2 * g y}.indicator
          (fun t => ENNReal.ofReal (t ^ ((p - 1) - 1))) t := by
      intro t ht
      have hiff : ENNReal.ofReal (t / 2) < g y ↔ ENNReal.ofReal t < ENNReal.ofReal 2 * g y := by
        have h2pos : (0 : ℝ≥0∞) < ENNReal.ofReal 2 := ENNReal.ofReal_pos.mpr (by norm_num)
        have ht2 : ENNReal.ofReal t = ENNReal.ofReal 2 * ENNReal.ofReal (t / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
        rw [ht2]
        constructor
        · intro h
          exact ENNReal.mul_lt_mul_right h2pos.ne' ENNReal.ofReal_ne_top h
        · intro h
          by_contra hnot
          push Not at hnot
          exact (not_le_of_gt h) (by gcongr)
      have hexp : p - 2 = (p - 1) - 1 := by ring
      by_cases h : ENNReal.ofReal (t / 2) < g y
      · have h' : t ∈ {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal 2 * g y} := hiff.mp h
        have hy_mem : y ∈ {y' : ℝ | ENNReal.ofReal (t / 2) < g y'} := h
        rw [Set.indicator_of_mem hy_mem, Set.indicator_of_mem h', hexp]
      · have h' : t ∉ {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal 2 * g y} := fun h2 => h (hiff.mpr h2)
        have hy_nmem : y ∉ {y' : ℝ | ENNReal.ofReal (t / 2) < g y'} := h
        rw [Set.indicator_of_notMem hy_nmem, Set.indicator_of_notMem h', mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hrew]
    have hmeas_ind : Measurable (fun t : ℝ =>
        {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal 2 * g y}.indicator
          (fun t => ENNReal.ofReal (t ^ ((p - 1) - 1))) t) :=
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator
        (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    rw [lintegral_const_mul _ hmeas_ind]
    have hpow := ennreal_rpow_eq_lintegral (ENNReal.ofReal 2 * g y) hp1
    have hint_eq : ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal 2 * g y}.indicator
          (fun t => ENNReal.ofReal (t ^ ((p - 1) - 1))) t =
        (ENNReal.ofReal (p - 1))⁻¹ * (ENNReal.ofReal 2 * g y) ^ (p - 1) := by
      rw [hpow, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp1).ne' ENNReal.ofReal_ne_top, one_mul]
    rw [hint_eq, ENNReal.mul_rpow_of_nonneg _ _ hp1.le,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp1.le]
    have hconst : (ENNReal.ofReal (p - 1))⁻¹ * ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) =
        ENNReal.ofReal ((2 : ℝ) ^ (p - 1) / (p - 1)) := by
      rw [← ENNReal.ofReal_inv_of_pos hp1, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hgpow : g y * g y ^ (p - 1) = g y ^ p := by
      conv_lhs => lhs; rw [← ENNReal.rpow_one (g y)]
      rw [← ENNReal.rpow_add_of_nonneg 1 (p - 1) zero_le_one hp1.le]
      congr 1; ring
    calc g y * ((ENNReal.ofReal (p - 1))⁻¹ * (ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * g y ^ (p - 1)))
        = ((ENNReal.ofReal (p - 1))⁻¹ * ENNReal.ofReal ((2 : ℝ) ^ (p - 1))) * (g y * g y ^ (p - 1)) := by
          ring
      _ = ENNReal.ofReal ((2 : ℝ) ^ (p - 1) / (p - 1)) * g y ^ p := by rw [hconst, hgpow]
  calc ENNReal.ofReal p *
          ∫⁻ t in Ioi (0 : ℝ),
            volume {x : ℝ | ENNReal.ofReal t < hlMax g x} * ENNReal.ofReal (t ^ (p - 1))
      ≤ ENNReal.ofReal p *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal 6 *
            ∫⁻ y : ℝ, {y' : ℝ | ENNReal.ofReal (t / 2) < g y'}.indicator
              (fun y' => g y' * ENNReal.ofReal (t ^ (p - 2))) y := by
        exact mul_le_mul_of_nonneg_left
          (setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall htail)) zero_le
    _ = ENNReal.ofReal p * (ENNReal.ofReal 6 *
          ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ,
            {y' : ℝ | ENNReal.ofReal (t / 2) < g y'}.indicator
              (fun y' => g y' * ENNReal.ofReal (t ^ (p - 2))) y) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal p * (ENNReal.ofReal 6 *
          ∫⁻ y : ℝ, ∫⁻ t in Ioi (0 : ℝ),
            {y' : ℝ | ENNReal.ofReal (t / 2) < g y'}.indicator
              (fun y' => g y' * ENNReal.ofReal (t ^ (p - 2))) y) := by
        rw [lintegral_lintegral_swap hmeas_swap.aemeasurable]
    _ = ENNReal.ofReal p * (ENNReal.ofReal 6 *
          ∫⁻ y : ℝ, ENNReal.ofReal ((2 : ℝ) ^ (p - 1) / (p - 1)) * g y ^ p) := by
        simp_rw [hinner]
    _ = ENNReal.ofReal p * (ENNReal.ofReal 6 *
          (ENNReal.ofReal ((2 : ℝ) ^ (p - 1) / (p - 1)) * ∫⁻ y : ℝ, g y ^ p)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (6 * p * (2 : ℝ) ^ (p - 1) / (p - 1)) * ∫⁻ y : ℝ, g y ^ p := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hp0.le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

-- 4. Near and far bounds for Hedberg's inequality

private lemma lintegral_abs_sub_ge_rpow_neg_two (s : ℝ) {R : ℝ} (hR : 0 < R) :
    ∫⁻ t in {t : ℝ | R ≤ |s - t|}, ENNReal.ofReal (|s - t| ^ (-2 : ℝ)) =
      ENNReal.ofReal (2 / R) := by
  have hIoi : ∫⁻ u in Ioi R, ENNReal.ofReal (u ^ (-2 : ℝ)) = ENNReal.ofReal (1 / R) := by
    have hint := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hR
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi R)] fun u : ℝ => u ^ (-2 : ℝ) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      exact Real.rpow_nonneg (hR.trans hu).le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hR]
    congr 1
    have : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [this, Real.rpow_neg_one]
    field_simp [hR.ne']
  have hIci : ∫⁻ u in Ici R, ENNReal.ofReal (u ^ (-2 : ℝ)) = ENNReal.ofReal (1 / R) := by
    have hunion : Ici R = {R} ∪ Ioi R := by
      ext u
      simp only [mem_Ici, mem_union, mem_singleton_iff, mem_Ioi, le_iff_eq_or_lt, eq_comm]
    have hdisjR : Disjoint ({R} : Set ℝ) (Ioi R) := by
      rw [Set.disjoint_left]
      intro u hu1 hu2
      rw [mem_singleton_iff] at hu1
      rw [mem_Ioi] at hu2
      linarith
    rw [hunion, lintegral_union measurableSet_Ioi hdisjR,
      Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure, zero_add, hIoi]
  have hsplit : {t : ℝ | R ≤ |s - t|} = Iic (s - R) ∪ Ici (s + R) := by
    ext t
    simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
    constructor
    · rintro (h | h) <;> [left; right] <;> linarith
    · rintro (h | h) <;> [left; right] <;> linarith
  have hdisj : Disjoint (Iic (s - R)) (Ici (s + R)) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    rw [mem_Iic] at ht1
    rw [mem_Ici] at ht2
    linarith
  rw [hsplit, lintegral_union measurableSet_Ici hdisj]
  have hright : ∫⁻ t in Ici (s + R), ENNReal.ofReal (|s - t| ^ (-2 : ℝ)) =
      ENNReal.ofReal (1 / R) := by
    have hcongr : ∫⁻ t in Ici (s + R), ENNReal.ofReal (|s - t| ^ (-2 : ℝ)) =
        ∫⁻ t in Ici (s + R), ENNReal.ofReal ((t - s) ^ (-2 : ℝ)) := by
      refine setLIntegral_congr_fun measurableSet_Ici fun t ht => ?_
      have hpos : 0 ≤ t - s := by linarith [mem_Ici.mp ht]
      rw [abs_sub_comm, abs_of_nonneg hpos]
    rw [hcongr, ← lintegral_indicator measurableSet_Ici]
    have hshift : ∫⁻ t : ℝ, (Ici (s + R)).indicator (fun t => ENNReal.ofReal ((t - s) ^ (-2 : ℝ))) t =
        ∫⁻ u : ℝ, (Ici R).indicator (fun u => ENNReal.ofReal (u ^ (-2 : ℝ))) u := by
      have h1 := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun u : ℝ => (Ici R).indicator (fun u => ENNReal.ofReal (u ^ (-2 : ℝ))) u) (-s)
      rw [← h1]
      refine lintegral_congr fun t => ?_
      have hiff : t + (-s) ∈ Ici R ↔ t ∈ Ici (s + R) := by
        simp only [mem_Ici]
        constructor <;> intro h <;> linarith
      by_cases ht : t ∈ Ici (s + R)
      · have ht' := hiff.mpr ht
        simp [ht, ht', sub_eq_add_neg]
      · have ht' : t + (-s) ∉ Ici R := fun h => ht (hiff.mp h)
        simp [ht, ht']
    rw [hshift, lintegral_indicator measurableSet_Ici, hIci]
  have hleft : ∫⁻ t in Iic (s - R), ENNReal.ofReal (|s - t| ^ (-2 : ℝ)) =
      ENNReal.ofReal (1 / R) := by
    have hcongr : ∫⁻ t in Iic (s - R), ENNReal.ofReal (|s - t| ^ (-2 : ℝ)) =
        ∫⁻ t in Iic (s - R), ENNReal.ofReal ((s - t) ^ (-2 : ℝ)) := by
      refine setLIntegral_congr_fun measurableSet_Iic fun t ht => ?_
      have hpos : 0 ≤ s - t := by linarith [mem_Iic.mp ht]
      rw [abs_of_nonneg hpos]
    rw [hcongr, ← lintegral_indicator measurableSet_Iic]
    have hshift : ∫⁻ t : ℝ, (Iic (s - R)).indicator (fun t => ENNReal.ofReal ((s - t) ^ (-2 : ℝ))) t =
        ∫⁻ u : ℝ, (Ici R).indicator (fun u => ENNReal.ofReal (u ^ (-2 : ℝ))) u := by
      have hneg := lintegral_sub_left_eq_self (μ := (volume : Measure ℝ))
        (fun u : ℝ => (Ici R).indicator (fun u => ENNReal.ofReal (u ^ (-2 : ℝ))) u) s
      rw [← hneg]
      refine lintegral_congr fun t => ?_
      have hiff : s - t ∈ Ici R ↔ t ∈ Iic (s - R) := by
        simp only [mem_Ici, mem_Iic]
        constructor <;> intro h <;> linarith
      by_cases ht : t ∈ Iic (s - R)
      · have ht' := hiff.mpr ht
        simp [ht, ht']
      · have ht' : s - t ∉ Ici R := fun h => ht (hiff.mp h)
        simp [ht, ht']
    rw [hshift, lintegral_indicator measurableSet_Ici, hIci]
  rw [hleft, hright, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private lemma riesz_near_bound {α R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (g : ℝ → ℝ≥0∞) (s : ℝ) :
    ∫⁻ t in {t : ℝ | |s - t| < R}, ENNReal.ofReal (|s - t| ^ (-α)) * g t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 + α) / (1 - (2 : ℝ) ^ (-(1 - α)))) *
        ENNReal.ofReal (R ^ (1 - α)) * hlMax g s := by
  let A : ℕ → Set ℝ := fun k => {t : ℝ | R / (2 : ℝ) ^ (k + 1) ≤ |s - t| ∧ |s - t| < R / (2 : ℝ) ^ k}
  have hcov : {t : ℝ | |s - t| < R} ⊆ {s} ∪ ⋃ k : ℕ, A k := by
    intro t ht
    by_cases hts : t = s
    · exact Or.inl hts
    · right
      have hpos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hts))
      have hex : ∃ m : ℕ, R / (2 : ℝ) ^ (m + 1) ≤ |s - t| := by
        obtain ⟨m, hm⟩ := exists_nat_gt (R / |s - t|)
        refine ⟨m, ?_⟩
        have h2m : (m : ℝ) < (2 : ℝ) ^ (m + 1) := by
          have : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
          have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
            rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
          linarith
        rw [div_le_iff₀ (by positivity)]
        have h1 : R < (m : ℝ) * |s - t| := (div_lt_iff₀ hpos).mp hm
        nlinarith
      classical
      let k := Nat.find hex
      have hk_lo : R / (2 : ℝ) ^ (k + 1) ≤ |s - t| := Nat.find_spec hex
      have hk_hi : |s - t| < R / (2 : ℝ) ^ k := by
        cases hk : k with
        | zero => simpa using ht
        | succ m =>
          have hlt : m < k := by omega
          have hnot := Nat.find_min hex hlt
          push Not at hnot
          exact hnot
      exact Set.mem_iUnion.mpr ⟨k, hk_lo, hk_hi⟩
  have hshell : ∀ k : ℕ,
      ∫⁻ t in A k, ENNReal.ofReal (|s - t| ^ (-α)) * g t ≤
        ENNReal.ofReal ((2 : ℝ) ^ (1 + α) * R ^ (1 - α)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-(1 - α)))) ^ k * hlMax g s := by
    intro k
    let r : ℝ := R / (2 : ℝ) ^ k
    have hr : 0 < r := by positivity
    have hA_sub : A k ⊆ Ioo (s - r) (s + r) := by
      intro t ht
      have habs : |s - t| < r := ht.2
      have h1 := abs_lt.mp habs
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    have hker : ∀ t ∈ A k,
        ENNReal.ofReal (|s - t| ^ (-α)) * g t ≤
          ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-α)) * g t := by
      intro t ht
      have hle : |s - t| ^ (-α) ≤ (R / (2 : ℝ) ^ (k + 1)) ^ (-α) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) α)
          (Real.rpow_le_rpow (by positivity) ht.1 hα0.le)
      gcongr
    have hprod_eq : (R / (2 : ℝ) ^ (k + 1)) ^ (-α) * (2 * r) =
        (2 : ℝ) ^ (1 + α) * R ^ (1 - α) * ((2 : ℝ) ^ (-(1 - α))) ^ k := by
      dsimp [r]
      have h2pos : (0 : ℝ) < 2 := by norm_num
      have hpow1 : (R / (2 : ℝ) ^ (k + 1)) ^ (-α) =
          R ^ (-α) * (2 : ℝ) ^ (((k : ℝ) + 1) * α) := by
        rw [Real.div_rpow hR.le (by positivity), div_eq_mul_inv,
          ← Real.rpow_neg (by positivity), neg_neg, ← Real.rpow_natCast (2 : ℝ) (k + 1),
          ← Real.rpow_mul h2pos.le]
        push_cast; rfl
      have hpow2 : (2 : ℝ) * (R / (2 : ℝ) ^ k) = R * (2 : ℝ) ^ ((1 : ℝ) - (k : ℝ)) := by
        rw [mul_div_assoc', mul_comm (2 : ℝ) R, mul_div_assoc,
          ← Real.rpow_natCast (2 : ℝ) k, Real.rpow_sub h2pos, Real.rpow_one]
      have hpow3 : ((2 : ℝ) ^ (-(1 - α))) ^ k = (2 : ℝ) ^ ((k : ℝ) * (α - 1)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 - α))) k, ← Real.rpow_mul h2pos.le]
        congr 1; ring
      rw [hpow1, hpow2, hpow3]
      have hR_comb : R ^ (-α) * R = R ^ (1 - α) := by
        conv_lhs => rhs; rw [← Real.rpow_one R]
        rw [← Real.rpow_add hR]
        congr 1; ring
      have h2_comb : (2 : ℝ) ^ (((k : ℝ) + 1) * α) * (2 : ℝ) ^ ((1 : ℝ) - (k : ℝ)) =
          (2 : ℝ) ^ (1 + α) * (2 : ℝ) ^ ((k : ℝ) * (α - 1)) := by
        rw [← Real.rpow_add h2pos, ← Real.rpow_add h2pos]
        congr 1; ring
      calc R ^ (-α) * (2 : ℝ) ^ (((k : ℝ) + 1) * α) * (R * (2 : ℝ) ^ ((1 : ℝ) - (k : ℝ)))
          = (R ^ (-α) * R) * ((2 : ℝ) ^ (((k : ℝ) + 1) * α) * (2 : ℝ) ^ ((1 : ℝ) - (k : ℝ))) := by
            ring
        _ = R ^ (1 - α) * ((2 : ℝ) ^ (1 + α) * (2 : ℝ) ^ ((k : ℝ) * (α - 1))) := by
            rw [hR_comb, h2_comb]
        _ = (2 : ℝ) ^ (1 + α) * R ^ (1 - α) * (2 : ℝ) ^ ((k : ℝ) * (α - 1)) := by ring
    calc ∫⁻ t in A k, ENNReal.ofReal (|s - t| ^ (-α)) * g t
        ≤ ∫⁻ t in A k, ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-α)) * g t :=
          setLIntegral_mono' (measurableSet_le measurable_const
            (measurable_const.sub measurable_id).abs |>.inter
            (measurableSet_lt (measurable_const.sub measurable_id).abs measurable_const)) hker
      _ = ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-α)) * ∫⁻ t in A k, g t :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-α)) * ∫⁻ t in Ioo (s - r) (s + r), g t := by
          gcongr
      _ ≤ ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-α)) * (ENNReal.ofReal (2 * r) * hlMax g s) := by
          gcongr
          exact lintegral_Ioo_le_hlMax g s hr
      _ = ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-α) * (2 * r)) * hlMax g s := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((2 : ℝ) ^ (1 + α) * R ^ (1 - α)) *
            (ENNReal.ofReal ((2 : ℝ) ^ (-(1 - α)))) ^ k * hlMax g s := by
          rw [hprod_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
  have hgeom : ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-(1 - α)))) ^ k =
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(1 - α)))⁻¹) := by
    rw [ENNReal.tsum_geometric]
    have hlt1 : (2 : ℝ) ^ (-(1 - α)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity),
      ← ENNReal.ofReal_inv_of_pos (by linarith)]
  calc ∫⁻ t in {t : ℝ | |s - t| < R}, ENNReal.ofReal (|s - t| ^ (-α)) * g t
      ≤ ∫⁻ t in ({s} ∪ ⋃ k : ℕ, A k), ENNReal.ofReal (|s - t| ^ (-α)) * g t :=
        lintegral_mono_set hcov
    _ ≤ (∫⁻ t in {s}, ENNReal.ofReal (|s - t| ^ (-α)) * g t) +
          ∫⁻ t in ⋃ k : ℕ, A k, ENNReal.ofReal (|s - t| ^ (-α)) * g t :=
        lintegral_union_le _ _ _
    _ = ∫⁻ t in ⋃ k : ℕ, A k, ENNReal.ofReal (|s - t| ^ (-α)) * g t := by
        simp
    _ ≤ ∑' k : ℕ, ∫⁻ t in A k, ENNReal.ofReal (|s - t| ^ (-α)) * g t :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (1 + α) * R ^ (1 - α)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-(1 - α)))) ^ k * hlMax g s) :=
        ENNReal.tsum_le_tsum hshell
    _ = (ENNReal.ofReal ((2 : ℝ) ^ (1 + α) * R ^ (1 - α)) *
          ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-(1 - α)))) ^ k) * hlMax g s := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (1 + α) / (1 - (2 : ℝ) ^ (-(1 - α)))) *
          ENNReal.ofReal (R ^ (1 - α)) * hlMax g s := by
        rw [hgeom, ENNReal.ofReal_mul (by positivity)]
        have h1 : ENNReal.ofReal ((2 : ℝ) ^ (1 + α)) * ENNReal.ofReal (R ^ (1 - α)) *
            ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(1 - α)))⁻¹) =
            ENNReal.ofReal ((2 : ℝ) ^ (1 + α) / (1 - (2 : ℝ) ^ (-(1 - α)))) *
              ENNReal.ofReal (R ^ (1 - α)) := by
          rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
        rw [h1]

private lemma riesz_far_bound {p q α R : ℝ} (hpq : q.HolderConjugate p)
    (hαq : α * q = 2) (hR : 0 < R) {g : ℝ → ℝ≥0∞} (hg : Measurable g) (s : ℝ) :
    ∫⁻ t in {t : ℝ | R ≤ |s - t|}, ENNReal.ofReal (|s - t| ^ (-α)) * g t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 / q)) * ENNReal.ofReal (R ^ (-(1 / q))) *
        (∫⁻ t : ℝ, g t ^ p) ^ (1 / p) := by
  let S : Set ℝ := {t : ℝ | R ≤ |s - t|}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (measurable_const.sub measurable_id).abs
  have hker_meas : Measurable (fun t : ℝ => ENNReal.ofReal (|s - t| ^ (-α))) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).abs.pow_const _)
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) hpq
    hker_meas.aemeasurable hg.aemeasurable
  have hker_eq : ∫⁻ t in S, ENNReal.ofReal (|s - t| ^ (-α)) ^ q = ENNReal.ofReal (2 / R) := by
    have hcongr : ∫⁻ t in S, ENNReal.ofReal (|s - t| ^ (-α)) ^ q =
        ∫⁻ t in S, ENNReal.ofReal (|s - t| ^ (-2 : ℝ)) := by
      refine setLIntegral_congr_fun hS fun t ht => ?_
      have hpos : 0 < |s - t| := hR.trans_le ht
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hpq.nonneg,
        ← Real.rpow_mul hpos.le, neg_mul, hαq]
    rw [hcongr, lintegral_abs_sub_ge_rpow_neg_two s hR]
  have hq_pos : 0 < q := hpq.pos
  have hpow2R : (ENNReal.ofReal (2 / R)) ^ (1 / q) =
      ENNReal.ofReal ((2 : ℝ) ^ (1 / q)) * ENNReal.ofReal (R ^ (-(1 / q))) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.div_rpow (by norm_num) hR.le, div_eq_mul_inv,
      ← Real.rpow_neg hR.le, ENNReal.ofReal_mul (by positivity)]
  calc ∫⁻ t in S, ENNReal.ofReal (|s - t| ^ (-α)) * g t
      ≤ (∫⁻ t in S, ENNReal.ofReal (|s - t| ^ (-α)) ^ q) ^ (1 / q) *
          (∫⁻ t in S, g t ^ p) ^ (1 / p) := hholder
    _ = ENNReal.ofReal ((2 : ℝ) ^ (1 / q)) * ENNReal.ofReal (R ^ (-(1 / q))) *
          (∫⁻ t in S, g t ^ p) ^ (1 / p) := by rw [hker_eq, hpow2R]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / q)) * ENNReal.ofReal (R ^ (-(1 / q))) *
          (∫⁻ t : ℝ, g t ^ p) ^ (1 / p) := by
        have hp_pos : 0 < p := hpq.symm.pos
        gcongr
        exact Measure.restrict_le_self

private lemma hedberg_pointwise {p q α : ℝ} (hpq : q.HolderConjugate p)
    (hα0 : 0 < α) (hα1 : α < 1) (hαq : α * q = 2) (hrel : p * (1 - α) = 1 - p / q)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (hN0 : (∫⁻ t : ℝ, g t ^ p) ^ (1 / p) ≠ 0) (hNt : (∫⁻ t : ℝ, g t ^ p) ^ (1 / p) ≠ ⊤)
    (s : ℝ) :
    ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 + α) / (1 - (2 : ℝ) ^ (-(1 - α))) + (2 : ℝ) ^ (1 / q)) *
        ((∫⁻ t : ℝ, g t ^ p) ^ (1 / p)) ^ (1 - p / q) * (hlMax g s) ^ (p / q) := by
  let N : ℝ≥0∞ := (∫⁻ t : ℝ, g t ^ p) ^ (1 / p)
  let C₁ : ℝ := (2 : ℝ) ^ (1 + α) / (1 - (2 : ℝ) ^ (-(1 - α)))
  let C₂ : ℝ := (2 : ℝ) ^ (1 / q)
  have hC1_pos : 0 < C₁ := by
    have hlt1 : (2 : ℝ) ^ (-(1 - α)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact div_pos (by positivity) (by linarith)
  have hC2_pos : 0 < C₂ := by positivity
  have hp_pos : 0 < p := hpq.symm.pos
  have hq_pos : 0 < q := hpq.pos
  have hpq_pos : 0 < p / q := div_pos hp_pos hq_pos
  have h1mpq : 0 ≤ 1 - p / q := by rw [← hrel]; exact mul_nonneg hp_pos.le (by linarith)
  by_cases hM_top : hlMax g s = ⊤
  · rw [hM_top, ENNReal.top_rpow_of_pos hpq_pos]
    have hne : ENNReal.ofReal (C₁ + C₂) * N ^ (1 - p / q) ≠ 0 := by
      refine (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne' ?_).ne'
      exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hN0) h1mpq).ne'
    rw [ENNReal.mul_top hne]
    exact le_top
  · by_cases hM_zero : hlMax g s = 0
    · have hint_zero : ∫⁻ t : ℝ, g t = 0 := by
        have huniv : (Set.univ : Set ℝ) ⊆ ⋃ k : ℕ, Ioo (s - (k + 1 : ℝ)) (s + (k + 1 : ℝ)) := by
          intro t _
          obtain ⟨k, hk⟩ := exists_nat_gt |t - s|
          refine Set.mem_iUnion.mpr ⟨k, ?_⟩
          have h1 := abs_lt.mp (hk.trans (by linarith : (k : ℝ) < k + 1))
          exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
        have hle : ∫⁻ t : ℝ, g t ≤ 0 := calc
          ∫⁻ t : ℝ, g t = ∫⁻ t in Set.univ, g t := by rw [Measure.restrict_univ]
          _ ≤ ∫⁻ t in ⋃ k : ℕ, Ioo (s - (k + 1 : ℝ)) (s + (k + 1 : ℝ)), g t :=
              lintegral_mono_set huniv
          _ ≤ ∑' k : ℕ, ∫⁻ t in Ioo (s - (k + 1 : ℝ)) (s + (k + 1 : ℝ)), g t :=
              lintegral_iUnion_le _ _
          _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * ((k : ℝ) + 1)) * hlMax g s :=
              ENNReal.tsum_le_tsum fun k => lintegral_Ioo_le_hlMax g s (by positivity)
          _ = 0 := by simp [hM_zero]
        exact le_antisymm hle zero_le
      have hae0 : g =ᵐ[volume] 0 := (lintegral_eq_zero_iff hg).mp hint_zero
      have hlhs0 : ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t = 0 := by
        rw [← lintegral_zero_fun (α := ℝ) (μ := volume)]
        refine lintegral_congr_ae ?_
        filter_upwards [hae0] with t ht
        simp [ht]
      rw [hlhs0]
      exact zero_le
    · have hN_pos : 0 < N.toReal := ENNReal.toReal_pos hN0 hNt
      have hM_pos : 0 < (hlMax g s).toReal := ENNReal.toReal_pos hM_zero hM_top
      have hNt' : N ≠ ⊤ := hNt
      let R : ℝ := (N.toReal / (hlMax g s).toReal) ^ p
      have hR : 0 < R := by positivity
      have hsplit : ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t =
          (∫⁻ t in {t : ℝ | |s - t| < R}, ENNReal.ofReal (|s - t| ^ (-α)) * g t) +
          (∫⁻ t in {t : ℝ | R ≤ |s - t|}, ENNReal.ofReal (|s - t| ^ (-α)) * g t) := by
        have hmeas_lt : MeasurableSet {t : ℝ | |s - t| < R} :=
          measurableSet_lt (measurable_const.sub measurable_id).abs measurable_const
        have hcompl : {t : ℝ | |s - t| < R}ᶜ = {t : ℝ | R ≤ |s - t|} := by
          ext t; simp
        rw [← hcompl, lintegral_add_compl _ hmeas_lt]
      have hterm1 : ENNReal.ofReal (R ^ (1 - α)) * hlMax g s =
          N ^ (1 - p / q) * (hlMax g s) ^ (p / q) := by
        rw [← ENNReal.ofReal_toReal hNt', ← ENNReal.ofReal_toReal hM_top,
          ENNReal.ofReal_rpow_of_nonneg hN_pos.le h1mpq,
          ENNReal.ofReal_rpow_of_nonneg hM_pos.le hpq_pos.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [R]
        rw [← Real.rpow_mul (by positivity), Real.div_rpow hN_pos.le hM_pos.le,
          div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hM_pos.le]
        have hMpow : (hlMax g s).toReal ^ (-(p * (1 - α))) * (hlMax g s).toReal =
            (hlMax g s).toReal ^ (p / q) := by
          conv_lhs => rhs; rw [← Real.rpow_one (hlMax g s).toReal]
          rw [← Real.rpow_add hM_pos]
          congr 1; linarith
        rw [hMpow, hrel]
      have hterm2 : ENNReal.ofReal (R ^ (-(1 / q))) * N =
          N ^ (1 - p / q) * (hlMax g s) ^ (p / q) := by
        rw [← ENNReal.ofReal_toReal hNt', ← ENNReal.ofReal_toReal hM_top,
          ENNReal.ofReal_rpow_of_nonneg hN_pos.le h1mpq,
          ENNReal.ofReal_rpow_of_nonneg hM_pos.le hpq_pos.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [R]
        rw [← Real.rpow_mul (by positivity), Real.div_rpow hN_pos.le hM_pos.le,
          div_eq_mul_inv, ← Real.rpow_neg hM_pos.le]
        have hexp1 : p * -(1 / q) = -(p / q) := by ring
        have hexp2 : -(p * -(1 / q)) = p / q := by ring
        rw [hexp2, hexp1, mul_right_comm]
        have hNpow : N.toReal ^ (-(p / q)) * N.toReal = N.toReal ^ (1 - p / q) := by
          conv_lhs => rhs; rw [← Real.rpow_one N.toReal]
          rw [← Real.rpow_add hN_pos]
          congr 1; ring
        rw [hNpow]
      calc ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t
          = (∫⁻ t in {t : ℝ | |s - t| < R}, ENNReal.ofReal (|s - t| ^ (-α)) * g t) +
            (∫⁻ t in {t : ℝ | R ≤ |s - t|}, ENNReal.ofReal (|s - t| ^ (-α)) * g t) := hsplit
        _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal (R ^ (1 - α)) * hlMax g s +
            ENNReal.ofReal C₂ * ENNReal.ofReal (R ^ (-(1 / q))) * N :=
            add_le_add (riesz_near_bound hα0 hα1 hR g s) (riesz_far_bound hpq hαq hR hg s)
        _ = ENNReal.ofReal C₁ * (N ^ (1 - p / q) * (hlMax g s) ^ (p / q)) +
            ENNReal.ofReal C₂ * (N ^ (1 - p / q) * (hlMax g s) ^ (p / q)) := by
            rw [mul_assoc, hterm1, mul_assoc, hterm2]
        _ = (ENNReal.ofReal C₁ + ENNReal.ofReal C₂) * (N ^ (1 - p / q) * (hlMax g s) ^ (p / q)) :=
            (add_mul _ _ _).symm
        _ = ENNReal.ofReal (C₁ + C₂) * N ^ (1 - p / q) * (hlMax g s) ^ (p / q) := by
            rw [← ENNReal.ofReal_add hC1_pos.le hC2_pos.le, mul_assoc]

end OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H1

open MeasureTheory
open scoped ENNReal

theorem result : OMA.R_mo_294500_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro α hα0 hα1
  dsimp only
  let p : ℝ := 2 / (2 - α)
  let q : ℝ := 2 / α
  have hp_gt1 : 1 < p := by
    dsimp [p]; rw [one_lt_div (by linarith)]; linarith
  have hp_pos : 0 < p := by linarith
  have hq_gt1 : 1 < q := by
    dsimp [q]; rw [one_lt_div hα0]; linarith
  have hq_pos : 0 < q := by linarith
  have hpq : q.HolderConjugate p := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq_gt1, ?_⟩
    dsimp [p, q]
    field_simp [hα0.ne', (show 2 - α ≠ 0 by linarith)]
    ring
  have hαq : α * q = 2 := by
    dsimp [q]; field_simp [hα0.ne']
  have hrel : p * (1 - α) = 1 - p / q := by
    dsimp [p, q]; field_simp [hα0.ne', (show 2 - α ≠ 0 by linarith)]; ring
  let C₁ : ℝ := (2 : ℝ) ^ (1 + α) / (1 - (2 : ℝ) ^ (-(1 - α)))
  let C₂ : ℝ := (2 : ℝ) ^ (1 / q)
  let C_hl : ℝ := 6 * p * (2 : ℝ) ^ (p - 1) / (p - 1)
  let C : ℝ := (C₁ + C₂) * C_hl ^ (1 / q)
  have hC1_pos : 0 < C₁ := by
    have hlt1 : (2 : ℝ) ^ (-(1 - α)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact div_pos (by positivity) (by linarith)
  have hC2_pos : 0 < C₂ := by positivity
  have hChl_pos : 0 < C_hl := by
    dsimp [C_hl]
    exact div_pos (by positivity) (by linarith)
  have hC_pos : 0 < C := mul_pos (by linarith) (by positivity)
  refine ⟨C, hC_pos, fun g hg => ?_⟩
  let N : ℝ≥0∞ := (∫⁻ t : ℝ, g t ^ p) ^ (1 / p)
  have h2p : N ^ (2 : ℝ) = (∫⁻ t : ℝ, g t ^ p) ^ (2 / p) := by
    dsimp [N]
    rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
  by_cases hN0 : N = 0
  · have hgp0 : ∫⁻ t : ℝ, g t ^ p = 0 := by
      by_contra hne
      have hpos : 0 < ∫⁻ t : ℝ, g t ^ p := pos_iff_ne_zero.mpr hne
      exact (ENNReal.rpow_pos_of_nonneg hpos (by positivity)).ne' hN0
    have hae0 : g =ᵐ[volume] 0 := ENNReal.ae_eq_zero_of_lintegral_rpow_eq_zero hp_pos.le hg.aemeasurable hgp0
    have hlhs0 : ∫⁻ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t * g s = 0 := by
      have hinner0 : ∀ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t * g s = 0 := by
        intro s
        rw [← lintegral_zero_fun (α := ℝ) (μ := volume)]
        refine lintegral_congr_ae ?_
        filter_upwards [hae0] with t ht
        simp [ht]
      simp [hinner0]
    rw [hlhs0]
    exact zero_le
  by_cases hNt : N = ⊤
  · have htop : (∫⁻ t : ℝ, g t ^ p) ^ (2 / p) = ⊤ := by
      rw [← h2p, hNt, ENNReal.top_rpow_of_pos (by norm_num)]
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top
  let I : ℝ → ℝ≥0∞ := fun s => ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t
  have hI_meas : Measurable I := by
    have hprod : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (|z.1 - z.2| ^ (-α)) * g z.2) :=
      (ENNReal.measurable_ofReal.comp ((measurable_fst.sub measurable_snd).abs.pow_const _)).mul
        (hg.comp measurable_snd)
    exact hprod.lintegral_prod_right'
  have hlhs_eq : ∫⁻ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t * g s =
      ∫⁻ s : ℝ, I s * g s := by
    refine lintegral_congr fun s => ?_
    have hmeas_t : Measurable (fun t : ℝ => ENNReal.ofReal (|s - t| ^ (-α)) * g t) :=
      (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).abs.pow_const _)).mul hg
    exact lintegral_mul_const (g s) hmeas_t
  have hq_ge_p : p ≤ q := by
    dsimp [p, q]
    exact div_le_div_of_nonneg_left (by norm_num) hα0 (by linarith)
  have hI_q : ∫⁻ s : ℝ, I s ^ q ≤
      ENNReal.ofReal ((C₁ + C₂) ^ q * C_hl) * N ^ q := by
    have hpt : ∀ s : ℝ, I s ^ q ≤
        ENNReal.ofReal ((C₁ + C₂) ^ q) * N ^ (q - p) *
          (OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H1.hlMax g s) ^ p := by
      intro s
      have hhed := OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H1.hedberg_pointwise hpq hα0 hα1 hαq hrel hg hN0 hNt s
      calc I s ^ q
          ≤ (ENNReal.ofReal (C₁ + C₂) * N ^ (1 - p / q) *
              (OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H1.hlMax g s) ^ (p / q)) ^ q :=
            ENNReal.rpow_le_rpow hhed hq_pos.le
        _ = (ENNReal.ofReal (C₁ + C₂)) ^ q * (N ^ (1 - p / q)) ^ q *
              ((OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H1.hlMax g s) ^ (p / q)) ^ q := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
        _ = ENNReal.ofReal ((C₁ + C₂) ^ q) * N ^ (q - p) *
              (OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H1.hlMax g s) ^ p := by
            have h1 : (N ^ (1 - p / q)) ^ q = N ^ (q - p) := by
              rw [← ENNReal.rpow_mul, show (1 - p / q) * q = q - p by field_simp [hq_pos.ne']]
            have h2 : ((OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H1.hlMax g s) ^ (p / q)) ^ q =
                (OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H1.hlMax g s) ^ p := by
              rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hq_pos.ne']
            rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) hq_pos.le, h1, h2]
    have hNp : ∫⁻ t : ℝ, g t ^ p = N ^ p := by
      dsimp [N]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    have hNpow : N ^ (q - p) * N ^ p = N ^ q := by
      rw [← ENNReal.rpow_add_of_nonneg (q - p) p (by linarith) hp_pos.le, sub_add_cancel]
    calc ∫⁻ s : ℝ, I s ^ q
        ≤ ∫⁻ s : ℝ, ENNReal.ofReal ((C₁ + C₂) ^ q) * N ^ (q - p) *
            (OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H1.hlMax g s) ^ p := lintegral_mono hpt
      _ = ENNReal.ofReal ((C₁ + C₂) ^ q) * N ^ (q - p) *
            ∫⁻ s : ℝ, (OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H1.hlMax g s) ^ p := by
          have hne : ENNReal.ofReal ((C₁ + C₂) ^ q) * N ^ (q - p) ≠ ⊤ :=
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (ENNReal.rpow_ne_top_of_nonneg (by linarith) hNt)
          exact lintegral_const_mul' _ _ hne
      _ ≤ ENNReal.ofReal ((C₁ + C₂) ^ q) * N ^ (q - p) *
            (ENNReal.ofReal C_hl * ∫⁻ t : ℝ, g t ^ p) := by
          gcongr
          exact OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H1.hlMax_strong_type hp_gt1 hg
      _ = (ENNReal.ofReal ((C₁ + C₂) ^ q) * ENNReal.ofReal C_hl) * (N ^ (q - p) * N ^ p) := by
          rw [hNp]; ring
      _ = ENNReal.ofReal ((C₁ + C₂) ^ q * C_hl) * N ^ q := by
          rw [← ENNReal.ofReal_mul (by positivity), hNpow]
  have hI_Lq : (∫⁻ s : ℝ, I s ^ q) ^ (1 / q) ≤ ENNReal.ofReal C * N := by
    calc (∫⁻ s : ℝ, I s ^ q) ^ (1 / q)
        ≤ (ENNReal.ofReal ((C₁ + C₂) ^ q * C_hl) * N ^ q) ^ (1 / q) :=
          ENNReal.rpow_le_rpow hI_q (by positivity)
      _ = (ENNReal.ofReal ((C₁ + C₂) ^ q * C_hl)) ^ (1 / q) * (N ^ q) ^ (1 / q) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal C * N := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            Real.mul_rpow (by positivity) hChl_pos.le,
            ← Real.rpow_mul (by linarith), mul_one_div_cancel hq_pos.ne', Real.rpow_one,
            ← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
  calc ∫⁻ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t * g s
      = ∫⁻ s : ℝ, (I * g) s := hlhs_eq
    _ ≤ (∫⁻ s : ℝ, I s ^ q) ^ (1 / q) * (∫⁻ s : ℝ, g s ^ p) ^ (1 / p) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hI_meas.aemeasurable hg.aemeasurable
    _ ≤ (ENNReal.ofReal C * N) * N := by gcongr
    _ = ENNReal.ofReal C * N ^ (2 : ℝ) := by
        rw [mul_assoc, ENNReal.rpow_two, sq]
    _ = ENNReal.ofReal C * (∫⁻ t : ℝ, g t ^ p) ^ (2 / p) := by rw [h2p]

end Child0

namespace Child1

-- Credit: @bigdegenenergy

namespace OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H2

open OMA.S_mo_294500 MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Topology

private lemma fourier_toLp_ae_eq {d : ℕ} {f : Space d → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ((𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure (Space d))) : Space d → ℂ) =ᵐ[volume] 𝓕 f := by
  have hloc1 : LocallyIntegrable
      ((𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure (Space d))) : Space d → ℂ) volume :=
    (Lp.memLp (𝓕 (hf2.toLp f))).locallyIntegrable (by norm_num)
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) hf1
  have hloc2 : LocallyIntegrable (𝓕 f) volume := hcont.locallyIntegrable
  refine ae_eq_of_integral_contDiff_smul_eq hloc1 hloc2 fun g hg_diff hg_cpt => ?_
  have hg_cptC : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
  have hg_diffC : ContDiff ℝ (↑(⊤ : ℕ∞)) (Complex.ofRealCLM ∘ g) :=
    Complex.ofRealCLM.contDiff.comp hg_diff
  let gs : SchwartzMap (Space d) ℂ := hg_cptC.toSchwartzMap hg_diffC
  have hgs_apply : ∀ x : Space d, gs x = (g x : ℂ) := fun _ => rfl
  have h1 : ∫ x : Space d, g x • ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : Space d → ℂ) x =
      ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : TemperedDistribution (Space d) ℂ) gs := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hgs_apply, Complex.real_smul, smul_eq_mul]
  have h2 : ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : TemperedDistribution (Space d) ℂ) gs =
      ∫ t : Space d, (𝓕 gs) t • f t := by
    rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with t ht
    rw [ht]
  have h3 : ∫ t : Space d, (𝓕 gs) t • f t = ∫ ξ : Space d, gs ξ • (𝓕 f) ξ := by
    have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (e := Real.fourierChar) (μ := (volume : Measure (Space d)))
      (ν := (volume : Measure (Space d))) (L := innerₗ (Space d))
      Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hf1 gs.integrable
    have hflip : (innerₗ (Space d)).flip = innerₗ (Space d) := by
      ext u v; change ⟪v, u⟫ = ⟪u, v⟫; exact real_inner_comm u v
    rw [hflip] at hswap
    have hgs_eq : ∀ t : Space d, (𝓕 gs) t = 𝓕 (gs : Space d → ℂ) t := fun _ => rfl
    calc ∫ t : Space d, (𝓕 gs) t • f t
        = ∫ t : Space d, f t • (𝓕 (gs : Space d → ℂ)) t := by
            congr 1; ext t; rw [hgs_eq, smul_eq_mul, smul_eq_mul, mul_comm]
      _ = ∫ ξ : Space d, (𝓕 f) ξ • gs ξ := hswap.symm
      _ = ∫ ξ : Space d, gs ξ • (𝓕 f) ξ := by
            congr 1; ext ξ; rw [smul_eq_mul, smul_eq_mul, mul_comm]
  rw [h1, h2, h3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [hgs_apply, Complex.real_smul, smul_eq_mul]

private lemma plancherel_lintegral {d : ℕ} {f : Space d → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ∫⁻ x : Space d, ‖𝓕 f x‖ₑ ^ (2 : ℝ) = ∫⁻ y : Space d, ‖f y‖ₑ ^ (2 : ℝ) := by
  have heLp : eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
    have h1 : eLpNorm (𝓕 f) 2 volume =
        eLpNorm ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : Space d → ℂ) 2 volume :=
      eLpNorm_congr_ae (fourier_toLp_ae_eq hf1 hf2).symm
    have h2 : eLpNorm ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : Space d → ℂ) 2 volume =
        ENNReal.ofReal ‖𝓕 (hf2.toLp f)‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    have h3 : ‖𝓕 (hf2.toLp f)‖ = ‖hf2.toLp f‖ := MeasureTheory.Lp.norm_fourier_eq (hf2.toLp f)
    have h4 : ENNReal.ofReal ‖hf2.toLp f‖ = eLpNorm f 2 volume := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      exact eLpNorm_congr_ae hf2.coeFn_toLp
    rw [h1, h2, h3, h4]
  have hsq := congrArg (fun z : ℝ≥0∞ => z ^ (2 : ℝ)) heLp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hsq
  simp only [ENNReal.toReal_ofNat] at hsq
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one, ENNReal.rpow_one] at hsq
  exact hsq

private lemma lintegral_Ioo_rpow_of_pos {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) :
    ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (p - 1)) = ENNReal.ofReal (r ^ p / p) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Real.zero_rpow hp.ne']
  · have hIoc : Ioc (0 : ℝ) r = Ioo (0 : ℝ) r ∪ {r} := by
      ext t
      simp only [mem_Ioc, mem_union, mem_Ioo, mem_singleton_iff]
      constructor
      · rintro ⟨ht0, htr⟩
        rcases htr.eq_or_lt with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨ht0, hlt⟩
      · rintro (⟨ht0, hlt⟩ | rfl)
        · exact ⟨ht0, hlt.le⟩
        · exact ⟨hr_pos, le_rfl⟩
    have hdisj : Disjoint (Ioo (0 : ℝ) r) {r} := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      rw [mem_singleton_iff] at ht2
      linarith [ht1.2]
    have heq : ∫⁻ t in Ioc (0 : ℝ) r, ENNReal.ofReal (t ^ (p - 1)) =
        ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (p - 1)) := by
      rw [hIoc, lintegral_union (measurableSet_singleton r) hdisj,
        Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure, add_zero]
    rw [← heq]
    have h1 : -1 < p - 1 := by linarith
    have hint : IntervalIntegrable (fun t : ℝ => t ^ (p - 1)) volume 0 r :=
      intervalIntegral.intervalIntegrable_rpow' h1
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 r)] fun t : ℝ => t ^ (p - 1) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
      exact Real.rpow_nonneg ht.1.le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn, ← intervalIntegral.integral_of_le hr,
      integral_rpow (Or.inl h1)]
    simp [Real.zero_rpow hp.ne']

private lemma ennreal_rpow_eq_lintegral (a : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    a ^ p = ENNReal.ofReal p *
      ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | ENNReal.ofReal t < a}.indicator (fun t => ENNReal.ofReal (t ^ (p - 1))) t := by
  by_cases ha : a = ⊤
  · subst ha
    rw [ENNReal.top_rpow_of_pos hp]
    have hinf : ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | ENNReal.ofReal t < (⊤ : ℝ≥0∞)}.indicator
          (fun t => ENNReal.ofReal (t ^ (p - 1))) t = ⊤ := by
      have hind : ∀ t : ℝ, {t : ℝ | ENNReal.ofReal t < (⊤ : ℝ≥0∞)}.indicator
          (fun t => ENNReal.ofReal (t ^ (p - 1))) t = ENNReal.ofReal (t ^ (p - 1)) := by
        intro t; simp [ENNReal.ofReal_lt_top]
      simp_rw [hind]
      rw [eq_top_iff]
      refine le_of_forall_lt fun b hb => ?_
      have hb_ne_top : b ≠ ⊤ := ne_top_of_lt hb
      let R : ℝ := (max (b.toReal * p + 1) 1) ^ (1 / p)
      have hR_pos : 0 < R := by positivity
      have hle : ENNReal.ofReal (R ^ p / p) ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) := by
        rw [← lintegral_Ioo_rpow_of_pos hp hR_pos.le]
        exact lintegral_mono_set fun t ht => ht.1
      have hRp : R ^ p / p = max (b.toReal * p + 1) 1 / p := by
        dsimp [R]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
      have hblt : b < ENNReal.ofReal (R ^ p / p) := by
        have hb_eq : b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb_ne_top).symm
        rw [hRp]
        conv_lhs => rw [hb_eq]
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        have hmax : b.toReal * p + 1 ≤ max (b.toReal * p + 1) 1 := le_max_left _ _
        rw [lt_div_iff₀ hp]; linarith
      exact hblt.trans_le hle
    rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne']
  · let r : ℝ := a.toReal
    have hr : 0 ≤ r := ENNReal.toReal_nonneg
    have ha_eq : a = ENNReal.ofReal r := (ENNReal.ofReal_toReal ha).symm
    have hset : Ioi (0 : ℝ) ∩ {t : ℝ | ENNReal.ofReal t < a} = Ioo 0 r := by
      ext t
      simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, mem_Ioo, ha_eq]
      constructor
      · rintro ⟨ht0, htlt⟩; exact ⟨ht0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).mp htlt⟩
      · rintro ⟨ht0, htr⟩; exact ⟨ht0, (ENNReal.ofReal_lt_ofReal_iff (ht0.trans htr)).mpr htr⟩
    have hmeas_lt : MeasurableSet {t : ℝ | ENNReal.ofReal t < a} :=
      measurableSet_lt ENNReal.measurable_ofReal measurable_const
    rw [lintegral_indicator hmeas_lt, Measure.restrict_restrict hmeas_lt, Set.inter_comm, hset,
      lintegral_Ioo_rpow_of_pos hp hr, ← ENNReal.ofReal_mul hp.le,
      mul_div_cancel₀ _ hp.ne', ha_eq, ENNReal.ofReal_rpow_of_nonneg hr hp.le]

private lemma lintegral_rpow_eq_layercake {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {f : α → ℝ≥0∞} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x : α, f x ^ p ∂μ =
      ENNReal.ofReal p *
        ∫⁻ t in Ioi (0 : ℝ), μ {x : α | ENNReal.ofReal t < f x} * ENNReal.ofReal (t ^ (p - 1)) := by
  simp_rw [ennreal_rpow_eq_lintegral _ hp]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have hmeas_prod : Measurable (Function.uncurry fun (x : α) (t : ℝ) =>
      {t : ℝ | ENNReal.ofReal t < f x}.indicator (fun t => ENNReal.ofReal (t ^ (p - 1))) t) := by
    have hset : MeasurableSet {q : α × ℝ | ENNReal.ofReal q.2 < f q.1} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hf.comp measurable_fst)
    have hfun : Measurable (fun q : α × ℝ => ENNReal.ofReal (q.2 ^ (p - 1))) :=
      ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)
    convert hfun.indicator hset using 1
    ext ⟨x, t⟩
    by_cases h : ENNReal.ofReal t < f x <;> simp [Function.uncurry, h]
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hsetx : MeasurableSet {x : α | ENNReal.ofReal t < f x} :=
    measurableSet_lt measurable_const hf
  have hrew : (fun x : α =>
      {t' : ℝ | ENNReal.ofReal t' < f x}.indicator (fun u => ENNReal.ofReal (u ^ (p - 1))) t) =
      {x : α | ENNReal.ofReal t < f x}.indicator (fun _ => ENNReal.ofReal (t ^ (p - 1))) := by
    ext x
    by_cases h : ENNReal.ofReal t < f x <;> simp [h]
  rw [hrew, lintegral_indicator hsetx, setLIntegral_const, mul_comm]

end OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H2

theorem result : OMA.R_mo_294500_R1_H4_R1_H4_R1_H1_R1.H2 := by
  open OMA.S_mo_294500 OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H2 MeasureTheory Set Filter in
  open scoped ENNReal NNReal RealInnerProductSpace FourierTransform in
  intro r' hr'1 hr'2
  dsimp only
  let r : ℝ := r' / (r' - 1)
  have hr'_pos : 0 < r' := by linarith
  have hr'm1_pos : 0 < r' - 1 := by linarith
  have hr_gt2 : 2 < r := by dsimp [r]; rw [lt_div_iff₀ hr'm1_pos]; linarith
  have hr_pos : 0 < r := by linarith
  have hrm2_pos : 0 < r - 2 := by linarith
  have hrm1_pos : 0 < r - 1 := by linarith
  let C : ℝ := r * (2 : ℝ) ^ r / (r - 2)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun H hH_meas hH1 hH2 => ?_⟩
  let M : ℝ≥0∞ := ∫⁻ y : Space 2, ‖H y‖ₑ ^ r'
  change ∫⁻ x : Space 2, ‖𝓕 H x‖ₑ ^ r ≤ ENNReal.ofReal C * M ^ (r - 1)
  by_cases hM0 : M = 0
  · have hae0 : (fun y => ‖H y‖ₑ) =ᵐ[volume] 0 :=
      ENNReal.ae_eq_zero_of_lintegral_rpow_eq_zero hr'_pos.le
        (continuous_enorm.measurable.comp hH_meas).aemeasurable hM0
    have hH0 : H =ᵐ[volume] 0 := by
      filter_upwards [hae0] with y hy
      simpa using hy
    have hFH0 : ∀ x : Space 2, 𝓕 H x = 0 := by
      intro x
      rw [Real.fourier_congr_ae hH0 x]
      simp [Real.fourier_eq]
    simp [hFH0, ENNReal.zero_rpow_of_pos hr_pos]
  by_cases hMtop : M = ⊤
  · rw [hMtop, ENNReal.top_rpow_of_pos hrm1_pos, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top
  let m : ℝ := M.toReal
  have hm_pos : 0 < m := ENNReal.toReal_pos hM0 hMtop
  have hM_eq : M = ENNReal.ofReal m := (ENNReal.ofReal_toReal hMtop).symm
  have hFH_cont : Continuous (𝓕 H) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) hH1
  have hFH_meas : Measurable (fun x : Space 2 => ‖𝓕 H x‖ₑ) :=
    (continuous_enorm.comp hFH_cont).measurable
  -- For each t > 0, split H = H₁ + H₂ at threshold α(t) = (t / (2 m)) ^ (-(1 / (r' - 1)))
  let α : ℝ → ℝ := fun t => (t / (2 * m)) ^ (-(1 / (r' - 1)))
  have htail_bound : ∀ t : ℝ, 0 < t →
      volume {x : Space 2 | ENNReal.ofReal t < ‖𝓕 H x‖ₑ} ≤
        ENNReal.ofReal (4 / t ^ 2) *
          ∫⁻ y : Space 2, {y : Space 2 | ‖H y‖ ≤ α t}.indicator (fun y => ‖H y‖ₑ ^ (2 : ℝ)) y := by
    intro t ht
    have hα_pos : 0 < α t := Real.rpow_pos_of_pos (div_pos ht (by positivity)) _
    let S1 : Set (Space 2) := {y | ‖H y‖ ≤ α t}
    let S2 : Set (Space 2) := {y | α t < ‖H y‖}
    have hS1_meas : MeasurableSet S1 := measurableSet_le hH_meas.norm measurable_const
    have hS2_meas : MeasurableSet S2 := measurableSet_lt measurable_const hH_meas.norm
    let H₁ : Space 2 → ℂ := S1.indicator H
    let H₂ : Space 2 → ℂ := S2.indicator H
    have hH₁_meas : Measurable H₁ := hH_meas.indicator hS1_meas
    have hH₂_meas : Measurable H₂ := hH_meas.indicator hS2_meas
    have hH₁_int : Integrable H₁ := hH1.indicator hS1_meas
    have hH₂_int : Integrable H₂ := hH1.indicator hS2_meas
    have hH₁_L2 : MemLp H₁ 2 := hH2.indicator hS1_meas
    have hsplit : ∀ y : Space 2, H y = H₁ y + H₂ y := by
      intro y
      by_cases hy : ‖H y‖ ≤ α t
      · have hnot : ¬ (α t < ‖H y‖) := not_lt.mpr hy
        simp [H₁, H₂, S1, S2, hy, hnot]
      · have hgt : α t < ‖H y‖ := lt_of_not_ge hy
        simp [H₁, H₂, S1, S2, hy, hgt]
    have hFsplit : ∀ x : Space 2, 𝓕 H x = 𝓕 H₁ x + 𝓕 H₂ x := by
      intro x
      have hchar_cont : Continuous (fun y : Space 2 => (Real.fourierChar (-⟪y, x⟫) : ℂ)) :=
        continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_id.inner continuous_const).neg)
      have h1 : Integrable (fun y : Space 2 => Real.fourierChar (-⟪y, x⟫) • H₁ y) := by
        refine hH₁_int.norm.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
        · have hm : Measurable (fun y : Space 2 => (Real.fourierChar (-⟪y, x⟫) : ℂ) * H₁ y) :=
            hchar_cont.measurable.mul hH₁_meas
          refine hm.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          rw [Circle.smul_def, smul_eq_mul]
        · rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
      have h2 : Integrable (fun y : Space 2 => Real.fourierChar (-⟪y, x⟫) • H₂ y) := by
        refine hH₂_int.norm.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
        · have hm : Measurable (fun y : Space 2 => (Real.fourierChar (-⟪y, x⟫) : ℂ) * H₂ y) :=
            hchar_cont.measurable.mul hH₂_meas
          refine hm.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          rw [Circle.smul_def, smul_eq_mul]
        · rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
      rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_add h1 h2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [hsplit y, smul_add]
    have hFH₂_le : ∀ x : Space 2, ‖𝓕 H₂ x‖ ≤ t / 2 := by
      intro x
      have h1 : ‖𝓕 H₂ x‖ ≤ ∫ y : Space 2, ‖H₂ y‖ :=
        VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
          (innerₗ (Space 2)) H₂ x
      have hα_pow : (α t) ^ (1 - r') = t / (2 * m) := by
        dsimp [α]
        rw [← Real.rpow_mul (by positivity : 0 ≤ t / (2 * m))]
        have hexp : -(1 / (r' - 1)) * (1 - r') = 1 := by
          field_simp [hr'm1_pos.ne']; ring
        rw [hexp, Real.rpow_one]
      have hpt : ∀ y : Space 2, ‖H₂ y‖ₑ ≤ ENNReal.ofReal (t / (2 * m)) * ‖H y‖ₑ ^ r' := by
        intro y
        by_cases hy : α t < ‖H y‖
        · have hy2 : H₂ y = H y := Set.indicator_of_mem (show y ∈ S2 from hy) H
          rw [hy2]
          have hy_pos : 0 < ‖H y‖ := hα_pos.trans hy
          have hreal : ‖H y‖ ≤ (t / (2 * m)) * ‖H y‖ ^ r' := by
            have hpow : ‖H y‖ ^ (1 - r') ≤ (α t) ^ (1 - r') :=
              Real.rpow_le_rpow_of_nonpos hα_pos hy.le (by linarith)
            rw [hα_pow] at hpow
            calc ‖H y‖ = ‖H y‖ ^ (1 - r') * ‖H y‖ ^ r' := by
                  rw [← Real.rpow_add hy_pos, sub_add_cancel, Real.rpow_one]
              _ ≤ (t / (2 * m)) * ‖H y‖ ^ r' := mul_le_mul_of_nonneg_right hpow (by positivity)
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr'_pos.le,
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal hreal
        · simp [H₂, S2, hy]
      have hlint : ∫⁻ y : Space 2, ‖H₂ y‖ₑ ≤ ENNReal.ofReal (t / 2) := by
        calc ∫⁻ y : Space 2, ‖H₂ y‖ₑ
            ≤ ∫⁻ y : Space 2, ENNReal.ofReal (t / (2 * m)) * ‖H y‖ₑ ^ r' := lintegral_mono hpt
          _ = ENNReal.ofReal (t / (2 * m)) * M := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal (t / (2 * m)) * ENNReal.ofReal m := by rw [hM_eq]
          _ = ENNReal.ofReal (t / 2) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1; field_simp [hm_pos.ne']
      have hint_eq : ENNReal.ofReal (∫ y : Space 2, ‖H₂ y‖) = ∫⁻ y : Space 2, ‖H₂ y‖ₑ :=
        ofReal_integral_norm_eq_lintegral_enorm hH₂_int
      have hint_le : ∫ y : Space 2, ‖H₂ y‖ ≤ t / 2 := by
        rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ t / 2), hint_eq]
        exact hlint
      exact h1.trans hint_le
    have hsub : {x : Space 2 | ENNReal.ofReal t < ‖𝓕 H x‖ₑ} ⊆
        {x : Space 2 | ENNReal.ofReal (t / 2) ≤ ‖𝓕 H₁ x‖ₑ} := by
      intro x hx
      simp only [mem_ofPred_eq] at hx ⊢
      rw [← ofReal_norm] at hx ⊢
      have hgt : t < ‖𝓕 H x‖ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mp hx
      have htri : ‖𝓕 H x‖ ≤ ‖𝓕 H₁ x‖ + ‖𝓕 H₂ x‖ := by rw [hFsplit x]; exact norm_add_le _ _
      exact ENNReal.ofReal_le_ofReal (by linarith [hFH₂_le x])
    have hFH₁_meas : Measurable (fun x : Space 2 => ‖𝓕 H₁ x‖ₑ) :=
      (continuous_enorm.comp (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (continuous_inner (𝕜 := ℝ)) hH₁_int)).measurable
    have hmarkov :
        ENNReal.ofReal ((t / 2) ^ 2) * volume {x : Space 2 | ENNReal.ofReal (t / 2) ≤ ‖𝓕 H₁ x‖ₑ} ≤
        ∫⁻ x : Space 2, ‖𝓕 H₁ x‖ₑ ^ (2 : ℝ) := by
      have hset : {x : Space 2 | ENNReal.ofReal (t / 2) ≤ ‖𝓕 H₁ x‖ₑ} ⊆
          {x : Space 2 | ENNReal.ofReal ((t / 2) ^ 2) ≤ ‖𝓕 H₁ x‖ₑ ^ (2 : ℝ)} := by
        intro x hx
        simp only [mem_ofPred_eq] at hx ⊢
        have hsq := ENNReal.rpow_le_rpow hx (by norm_num : (0 : ℝ) ≤ 2)
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two] at hsq
        exact hsq
      calc ENNReal.ofReal ((t / 2) ^ 2) * volume {x : Space 2 | ENNReal.ofReal (t / 2) ≤ ‖𝓕 H₁ x‖ₑ}
          ≤ ENNReal.ofReal ((t / 2) ^ 2) *
              volume {x : Space 2 | ENNReal.ofReal ((t / 2) ^ 2) ≤ ‖𝓕 H₁ x‖ₑ ^ (2 : ℝ)} := by
              gcongr
        _ ≤ ∫⁻ x : Space 2, ‖𝓕 H₁ x‖ₑ ^ (2 : ℝ) :=
              mul_meas_ge_le_lintegral₀ (hFH₁_meas.pow_const _).aemeasurable _
    have hplanch : ∫⁻ x : Space 2, ‖𝓕 H₁ x‖ₑ ^ (2 : ℝ) =
        ∫⁻ y : Space 2, S1.indicator (fun y => ‖H y‖ₑ ^ (2 : ℝ)) y := by
      rw [plancherel_lintegral hH₁_int hH₁_L2]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ S1
      · simp [H₁, hy]
      · simp [H₁, hy, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcancel : ENNReal.ofReal (4 / t ^ 2) * ENNReal.ofReal ((t / 2) ^ 2) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      have h1 : (4 / t ^ 2) * (t / 2) ^ 2 = 1 := by field_simp [ht.ne']; ring
      rw [h1, ENNReal.ofReal_one]
    calc volume {x : Space 2 | ENNReal.ofReal t < ‖𝓕 H x‖ₑ}
        ≤ volume {x : Space 2 | ENNReal.ofReal (t / 2) ≤ ‖𝓕 H₁ x‖ₑ} := measure_mono hsub
      _ = ENNReal.ofReal (4 / t ^ 2) *
            (ENNReal.ofReal ((t / 2) ^ 2) * volume {x : Space 2 | ENNReal.ofReal (t / 2) ≤ ‖𝓕 H₁ x‖ₑ}) := by
            rw [← mul_assoc, hcancel, one_mul]
      _ ≤ ENNReal.ofReal (4 / t ^ 2) * ∫⁻ x : Space 2, ‖𝓕 H₁ x‖ₑ ^ (2 : ℝ) := by gcongr
      _ = ENNReal.ofReal (4 / t ^ 2) *
            ∫⁻ y : Space 2, S1.indicator (fun y => ‖H y‖ₑ ^ (2 : ℝ)) y := by rw [hplanch]
  -- Layer-cake + Tonelli
  have hlayer := lintegral_rpow_eq_layercake (μ := (volume : Measure (Space 2))) hFH_meas hr_pos
  have hstep1 :
      ∫⁻ t in Ioi (0 : ℝ),
        volume {x : Space 2 | ENNReal.ofReal t < ‖𝓕 H x‖ₑ} * ENNReal.ofReal (t ^ (r - 1)) ≤
      ∫⁻ t in Ioi (0 : ℝ),
        ∫⁻ y : Space 2,
          {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1}.indicator
            (fun q => ENNReal.ofReal (4 * q.1 ^ (r - 3)) * ‖H q.2‖ₑ ^ (2 : ℝ)) (t, y) := by
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have ht_pos : 0 < t := ht
    have hmul : ENNReal.ofReal (4 / t ^ 2) * ENNReal.ofReal (t ^ (r - 1)) =
        ENNReal.ofReal (4 * t ^ (r - 3)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h1 : t ^ (r - 1) / t ^ 2 = t ^ (r - 3) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht_pos]
        congr 1; push_cast; ring
      linarith [show (4 / t ^ 2) * t ^ (r - 1) = 4 * (t ^ (r - 1) / t ^ 2) by ring]
    calc volume {x : Space 2 | ENNReal.ofReal t < ‖𝓕 H x‖ₑ} * ENNReal.ofReal (t ^ (r - 1))
        ≤ (ENNReal.ofReal (4 / t ^ 2) *
            ∫⁻ y : Space 2, {y | ‖H y‖ ≤ α t}.indicator (fun y => ‖H y‖ₑ ^ (2 : ℝ)) y) *
            ENNReal.ofReal (t ^ (r - 1)) := by gcongr; exact htail_bound t ht_pos
      _ = ENNReal.ofReal (4 * t ^ (r - 3)) *
            ∫⁻ y : Space 2, {y | ‖H y‖ ≤ α t}.indicator (fun y => ‖H y‖ₑ ^ (2 : ℝ)) y := by
            rw [mul_right_comm, hmul]
      _ = ∫⁻ y : Space 2,
            ENNReal.ofReal (4 * t ^ (r - 3)) *
              {y | ‖H y‖ ≤ α t}.indicator (fun y => ‖H y‖ₑ ^ (2 : ℝ)) y :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ = ∫⁻ y : Space 2,
            {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1}.indicator
              (fun q => ENNReal.ofReal (4 * q.1 ^ (r - 3)) * ‖H q.2‖ₑ ^ (2 : ℝ)) (t, y) := by
            refine lintegral_congr fun y => ?_
            by_cases hy : ‖H y‖ ≤ α t <;> simp [hy]
  have hmeas_F : Measurable (fun q : ℝ × Space 2 =>
      {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1}.indicator
        (fun q => ENNReal.ofReal (4 * q.1 ^ (r - 3)) * ‖H q.2‖ₑ ^ (2 : ℝ)) q) := by
    have hα_meas : Measurable α := (measurable_id.div_const _).pow_const _
    have hset : MeasurableSet {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1} :=
      measurableSet_le (hH_meas.norm.comp measurable_snd) (hα_meas.comp measurable_fst)
    have hfun : Measurable (fun q : ℝ × Space 2 =>
        ENNReal.ofReal (4 * q.1 ^ (r - 3)) * ‖H q.2‖ₑ ^ (2 : ℝ)) :=
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_fst.pow_const _))).mul
        (((continuous_enorm.measurable.comp hH_meas).comp measurable_snd).pow_const _)
    exact hfun.indicator hset
  have htonelli :
      ∫⁻ t in Ioi (0 : ℝ),
        ∫⁻ y : Space 2,
          {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1}.indicator
            (fun q => ENNReal.ofReal (4 * q.1 ^ (r - 3)) * ‖H q.2‖ₑ ^ (2 : ℝ)) (t, y) =
      ∫⁻ y : Space 2,
        ∫⁻ t in Ioi (0 : ℝ),
          {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1}.indicator
            (fun q => ENNReal.ofReal (4 * q.1 ^ (r - 3)) * ‖H q.2‖ₑ ^ (2 : ℝ)) (t, y) :=
    lintegral_lintegral_swap hmeas_F.aemeasurable
  have hinner : ∀ y : Space 2,
      ∫⁻ t in Ioi (0 : ℝ),
        {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1}.indicator
          (fun q => ENNReal.ofReal (4 * q.1 ^ (r - 3)) * ‖H q.2‖ₑ ^ (2 : ℝ)) (t, y) ≤
      ENNReal.ofReal ((2 : ℝ) ^ r / (r - 2) * m ^ (r - 2)) * ‖H y‖ₑ ^ r' := by
    intro y
    by_cases hy0 : H y = 0
    · have hzero : ∀ t : ℝ,
          {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1}.indicator
            (fun q => ENNReal.ofReal (4 * q.1 ^ (r - 3)) * ‖H q.2‖ₑ ^ (2 : ℝ)) (t, y) = 0 := by
        intro t
        by_cases ht : ‖H y‖ ≤ α t
        · simp [Set.indicator_of_mem (show (t, y) ∈ {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1} from ht), hy0]
        · simp [Set.indicator_of_notMem (show (t, y) ∉ {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1} from ht)]
      simp_rw [hzero]
      simp
    · have hy_pos : 0 < ‖H y‖ := norm_pos_iff.mpr hy0
      let T : ℝ := 2 * m * ‖H y‖ ^ (-(r' - 1))
      have hT_pos : 0 < T := by dsimp [T]; positivity
      have hiff : ∀ t : ℝ, 0 < t → (‖H y‖ ≤ α t ↔ t ≤ T) := by
        intro t ht
        have ht2m : 0 < t / (2 * m) := div_pos ht (by positivity)
        constructor
        · intro hle
          have hpow := Real.rpow_le_rpow_of_nonpos hy_pos hle (show -(r' - 1) ≤ 0 by linarith)
          have hα_inv : (α t) ^ (-(r' - 1)) = t / (2 * m) := by
            dsimp [α]
            rw [← Real.rpow_mul ht2m.le,
              show -(1 / (r' - 1)) * -(r' - 1) = 1 by field_simp [hr'm1_pos.ne'], Real.rpow_one]
          rw [hα_inv] at hpow
          have hmul := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ 2 * m by positivity)
          rw [mul_div_cancel₀ _ (by positivity : (2 * m) ≠ 0)] at hmul
          exact hmul
        · intro hle
          have hdiv : t / (2 * m) ≤ ‖H y‖ ^ (-(r' - 1)) := by
            rw [div_le_iff₀ (by positivity)]; linarith
          have hpow := Real.rpow_le_rpow_of_nonpos ht2m hdiv
            (show -(1 / (r' - 1)) ≤ 0 by rw [neg_nonpos]; positivity)
          have hrhs : (‖H y‖ ^ (-(r' - 1))) ^ (-(1 / (r' - 1))) = ‖H y‖ := by
            rw [← Real.rpow_mul hy_pos.le,
              show -(r' - 1) * -(1 / (r' - 1)) = 1 by field_simp [hr'm1_pos.ne'], Real.rpow_one]
          rwa [hrhs] at hpow
      have hsubI : Ioi (0 : ℝ) ∩ {t : ℝ | ‖H y‖ ≤ α t} = Ioc (0 : ℝ) T := by
        ext t
        simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, mem_Ioc]
        exact ⟨fun ⟨ht, hle⟩ => ⟨ht, (hiff t ht).mp hle⟩, fun ⟨ht, hle⟩ => ⟨ht, (hiff t ht).mpr hle⟩⟩
      have hIoc_eq : ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (t ^ ((r - 2) - 1)) =
          ENNReal.ofReal (T ^ (r - 2) / (r - 2)) := by
        have hIoc : Ioc (0 : ℝ) T = Ioo (0 : ℝ) T ∪ {T} := by
          ext t; simp only [mem_Ioc, mem_union, mem_Ioo, mem_singleton_iff]
          constructor
          · rintro ⟨ht0, htT⟩; rcases htT.eq_or_lt with rfl | hlt
            · exact Or.inr rfl
            · exact Or.inl ⟨ht0, hlt⟩
          · rintro (⟨ht0, hlt⟩ | rfl)
            · exact ⟨ht0, hlt.le⟩
            · exact ⟨hT_pos, le_rfl⟩
        have hdisj : Disjoint (Ioo (0 : ℝ) T) {T} := by
          rw [Set.disjoint_left]; intro t ht1 ht2; rw [mem_singleton_iff] at ht2; linarith [ht1.2]
        rw [hIoc, lintegral_union (measurableSet_singleton T) hdisj,
          Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure, add_zero]
        exact lintegral_Ioo_rpow_of_pos hrm2_pos hT_pos.le
      have hmeas_set : MeasurableSet {t : ℝ | ‖H y‖ ≤ α t} :=
        measurableSet_le measurable_const ((measurable_id.div_const _).pow_const _)
      have hrewrite :
          ∫⁻ t in Ioi (0 : ℝ),
            {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1}.indicator
              (fun q => ENNReal.ofReal (4 * q.1 ^ (r - 3)) * ‖H q.2‖ₑ ^ (2 : ℝ)) (t, y) =
          ENNReal.ofReal 4 * ‖H y‖ₑ ^ (2 : ℝ) *
            ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (t ^ ((r - 2) - 1)) := by
        have hind : ∀ t : ℝ,
            {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1}.indicator
              (fun q => ENNReal.ofReal (4 * q.1 ^ (r - 3)) * ‖H q.2‖ₑ ^ (2 : ℝ)) (t, y) =
            {t : ℝ | ‖H y‖ ≤ α t}.indicator
              (fun t => ENNReal.ofReal 4 * ‖H y‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (t ^ ((r - 2) - 1))) t := by
          intro t
          by_cases ht : ‖H y‖ ≤ α t
          · rw [Set.indicator_of_mem (show (t, y) ∈ {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1} from ht),
              Set.indicator_of_mem (show t ∈ {t : ℝ | ‖H y‖ ≤ α t} from ht),
              show (r - 2) - 1 = r - 3 by ring, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
            ring
          · simp [ht]
        simp_rw [hind]
        rw [lintegral_indicator hmeas_set, Measure.restrict_restrict hmeas_set, Set.inter_comm, hsubI]
        have hne : ENNReal.ofReal 4 * ‖H y‖ₑ ^ (2 : ℝ) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) enorm_ne_top)
        exact lintegral_const_mul' _ _ hne
      rw [hrewrite, hIoc_eq]
      have halg : 4 * ‖H y‖ ^ 2 * (T ^ (r - 2) / (r - 2)) =
          ((2 : ℝ) ^ r / (r - 2) * m ^ (r - 2)) * ‖H y‖ ^ r' := by
        have hTpow : T ^ (r - 2) = (2 : ℝ) ^ (r - 2) * m ^ (r - 2) * ‖H y‖ ^ (-(r' - 1) * (r - 2)) := by
          dsimp [T]
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by norm_num) hm_pos.le, ← Real.rpow_mul hy_pos.le]
        have h2pow : (4 : ℝ) * (2 : ℝ) ^ (r - 2) = (2 : ℝ) ^ r := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        have hexp_y : (2 : ℝ) + -(r' - 1) * (r - 2) = r' := by
          dsimp [r]; field_simp [hr'm1_pos.ne']; ring
        have hypow : ‖H y‖ ^ 2 * ‖H y‖ ^ (-(r' - 1) * (r - 2)) = ‖H y‖ ^ r' := by
          rw [← Real.rpow_two ‖H y‖, ← Real.rpow_add hy_pos, hexp_y]
        rw [hTpow]
        calc 4 * ‖H y‖ ^ 2 * ((2 : ℝ) ^ (r - 2) * m ^ (r - 2) * ‖H y‖ ^ (-(r' - 1) * (r - 2)) / (r - 2))
            = (4 * (2 : ℝ) ^ (r - 2)) / (r - 2) * m ^ (r - 2) *
                (‖H y‖ ^ 2 * ‖H y‖ ^ (-(r' - 1) * (r - 2))) := by ring
          _ = ((2 : ℝ) ^ r / (r - 2) * m ^ (r - 2)) * ‖H y‖ ^ r' := by rw [h2pow, hypow]
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_two, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr'_pos.le,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), halg]
  calc ∫⁻ x : Space 2, ‖𝓕 H x‖ₑ ^ r
      = ENNReal.ofReal r *
          ∫⁻ t in Ioi (0 : ℝ),
            volume {x : Space 2 | ENNReal.ofReal t < ‖𝓕 H x‖ₑ} * ENNReal.ofReal (t ^ (r - 1)) :=
        hlayer
    _ ≤ ENNReal.ofReal r *
          ∫⁻ y : Space 2,
            ENNReal.ofReal ((2 : ℝ) ^ r / (r - 2) * m ^ (r - 2)) * ‖H y‖ₑ ^ r' := by
        gcongr
        exact hstep1.trans (htonelli ▸ lintegral_mono hinner)
    _ = ENNReal.ofReal r *
          (ENNReal.ofReal ((2 : ℝ) ^ r / (r - 2) * m ^ (r - 2)) * M) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal C * M ^ (r - 1) := by
        rw [hM_eq, ← mul_assoc, ← ENNReal.ofReal_mul hr_pos.le, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg hm_pos.le hrm1_pos.le,
          ← ENNReal.ofReal_mul hC_pos.le]
        congr 1
        dsimp [C]
        have hmpow : m ^ (r - 2) * m = m ^ (r - 1) := by
          conv_lhs => rhs; rw [← Real.rpow_one m]
          rw [← Real.rpow_add hm_pos]; congr 1; ring
        calc r * ((2 : ℝ) ^ r / (r - 2) * m ^ (r - 2)) * m
            = (r * (2 : ℝ) ^ r / (r - 2)) * (m ^ (r - 2) * m) := by ring
          _ = (r * (2 : ℝ) ^ r / (r - 2)) * m ^ (r - 1) := by rw [hmpow]

end Child1

namespace Child2

-- Credit: @bigdegenenergy

namespace OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H3

open OMA.S_mo_294500 MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform Topology

private noncomputable def e2 : Space 2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma e2_apply (w : Space 2) :
    e2 w = (WithLp.ofLp w 0, WithLp.ofLp w 1) := rfl

private lemma e2_symm_apply (p : ℝ × ℝ) :
    e2.symm p = WithLp.toLp 2 ![p.1, p.2] := by
  ext i
  fin_cases i <;> rfl

private lemma e2_measurePreserving : MeasurePreserving e2 volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2))

private lemma continuousOn_indicator_measurable {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [Zero E] {s : Set ℝ} (hs : IsOpen s)
    {f : ℝ → E} (hf : ContinuousOn f s) :
    Measurable (Set.indicator s f) := by
  refine measurable_of_isOpen fun W hW => ?_
  have hpre : Set.indicator s f ⁻¹' W = (s ∩ f ⁻¹' W) ∪ (sᶜ ∩ {t : ℝ | (0 : E) ∈ W}) := by
    ext t
    by_cases ht : t ∈ s <;> simp [ht]
  rw [hpre]
  have h1 : IsOpen (s ∩ f ⁻¹' W) := hf.isOpen_inter_preimage hs hW
  have h2 : MeasurableSet (sᶜ ∩ {t : ℝ | (0 : E) ∈ W}) := by
    by_cases h0 : (0 : E) ∈ W
    · simp [h0, hs.measurableSet.compl]
    · simp [h0]
  exact h1.measurableSet.union h2

private lemma contDiffAt_deriv_infty {g : ℝ → ℝ} {t : ℝ} (hg : ContDiffAt ℝ ∞ g t) :
    ContDiffAt ℝ ∞ (deriv g) t := by
  have heq : deriv g = (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ g := rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp t
    (hg.fderiv_right (m := ∞) (by simp))

private noncomputable def jacCLM (a b : ℝ) : Space 2 →L[ℝ] Space 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 =>
      match i with
      | ⟨0, _⟩ => EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2)
      | ⟨1, _⟩ => a • EuclideanSpace.proj (0 : Fin 2) + b • EuclideanSpace.proj (1 : Fin 2))

private lemma jacCLM_apply (a b : ℝ) (v : Space 2) :
    jacCLM a b v =
      WithLp.toLp 2 ![WithLp.ofLp v 0 + WithLp.ofLp v 1,
        a * WithLp.ofLp v 0 + b * WithLp.ofLp v 1] := by
  ext i
  fin_cases i
  · simp [jacCLM, EuclideanSpace.proj]
  · simp [jacCLM, EuclideanSpace.proj]

private lemma jacCLM_det (a b : ℝ) : (jacCLM a b).det = b - a := by
  let bas := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix bas, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix bas bas (jacCLM a b).toLinearMap 0 0 = 1 := by
    simp [LinearMap.toMatrix_apply, bas, jacCLM_apply]
  have h01 : LinearMap.toMatrix bas bas (jacCLM a b).toLinearMap 0 1 = 1 := by
    simp [LinearMap.toMatrix_apply, bas, jacCLM_apply]
  have h10 : LinearMap.toMatrix bas bas (jacCLM a b).toLinearMap 1 0 = a := by
    simp [LinearMap.toMatrix_apply, bas, jacCLM_apply]
  have h11 : LinearMap.toMatrix bas bas (jacCLM a b).toLinearMap 1 1 = b := by
    simp [LinearMap.toMatrix_apply, bas, jacCLM_apply]
  rw [h00, h01, h10, h11]
  ring

private lemma hasStrictFDerivAt_sumMap {ψ : ℝ → ℝ} {w : Space 2}
    (h0 : ContDiffAt ℝ ∞ ψ (WithLp.ofLp w 0))
    (h1 : ContDiffAt ℝ ∞ ψ (WithLp.ofLp w 1)) :
    HasStrictFDerivAt
      (fun u : Space 2 =>
        WithLp.toLp 2 ![WithLp.ofLp u 0 + WithLp.ofLp u 1,
          ψ (WithLp.ofLp u 0) + ψ (WithLp.ofLp u 1)])
      (jacCLM (deriv ψ (WithLp.ofLp w 0)) (deriv ψ (WithLp.ofLp w 1))) w := by
  have hd0 : HasStrictDerivAt ψ (deriv ψ (WithLp.ofLp w 0)) (WithLp.ofLp w 0) :=
    h0.hasStrictDerivAt (by simp)
  have hd1 : HasStrictDerivAt ψ (deriv ψ (WithLp.ofLp w 1)) (WithLp.ofLp w 1) :=
    h1.hasStrictDerivAt (by simp)
  let p0 : Space 2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : Space 2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hp0 : HasStrictFDerivAt (fun u : Space 2 => WithLp.ofLp u 0) p0 w :=
    p0.hasStrictFDerivAt
  have hp1 : HasStrictFDerivAt (fun u : Space 2 => WithLp.ofLp u 1) p1 w :=
    p1.hasStrictFDerivAt
  have hcomp0 : HasStrictFDerivAt (fun u : Space 2 => ψ (WithLp.ofLp u 0))
      (deriv ψ (WithLp.ofLp w 0) • p0) w :=
    hd0.comp_hasStrictFDerivAt w hp0
  have hcomp1 : HasStrictFDerivAt (fun u : Space 2 => ψ (WithLp.ofLp u 1))
      (deriv ψ (WithLp.ofLp w 1) • p1) w :=
    hd1.comp_hasStrictFDerivAt w hp1
  have hpi : HasStrictFDerivAt
      (fun u : Space 2 =>
        (![WithLp.ofLp u 0 + WithLp.ofLp u 1,
          ψ (WithLp.ofLp u 0) + ψ (WithLp.ofLp u 1)] : Fin 2 → ℝ))
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => p0 + p1
        | ⟨1, _⟩ => deriv ψ (WithLp.ofLp w 0) • p0 +
            deriv ψ (WithLp.ofLp w 1) • p1) w := by
    rw [hasStrictFDerivAt_pi]
    intro i
    fin_cases i
    · exact hp0.add hp1
    · exact hcomp0.add hcomp1
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasStrictFDerivAt.comp w hpi

private lemma injOn_sumMap {r c : ℝ} (hc : 0 < c)
    {ψ : ℝ → ℝ} (hψ_cd : ContDiffOn ℝ ∞ ψ (Ioo (-(2 * r)) (2 * r)))
    (hmono : ∀ t ∈ Ioo (-(2 * r)) (2 * r), ∀ s ∈ Ioo (-(2 * r)) (2 * r),
      c * |t - s| ≤ |deriv ψ t - deriv ψ s|) :
    InjOn
      (fun u : Space 2 =>
        WithLp.toLp 2 ![WithLp.ofLp u 0 + WithLp.ofLp u 1,
          ψ (WithLp.ofLp u 0) + ψ (WithLp.ofLp u 1)])
      {w : Space 2 | WithLp.ofLp w 0 ∈ Ioo (-(r / 2)) (r / 2) ∧
        WithLp.ofLp w 1 ∈ Ioo (-(r / 2)) (r / 2) ∧
        WithLp.ofLp w 0 < WithLp.ofLp w 1} := by
  intro w₁ hw₁ w₂ hw₂ hEq
  have h0 : WithLp.ofLp w₁ 0 + WithLp.ofLp w₁ 1 = WithLp.ofLp w₂ 0 + WithLp.ofLp w₂ 1 := by
    simpa using congrArg (fun z : Space 2 => WithLp.ofLp z 0) hEq
  have h1 : ψ (WithLp.ofLp w₁ 0) + ψ (WithLp.ofLp w₁ 1) =
      ψ (WithLp.ofLp w₂ 0) + ψ (WithLp.ofLp w₂ 1) := by
    simpa using congrArg (fun z : Space 2 => WithLp.ofLp z 1) hEq
  have haux : ∀ (t₁ s₁ t₂ s₂ : ℝ),
      t₁ ∈ Ioo (-(r / 2)) (r / 2) → s₁ ∈ Ioo (-(r / 2)) (r / 2) → t₁ < s₁ →
      t₂ ∈ Ioo (-(r / 2)) (r / 2) → s₂ ∈ Ioo (-(r / 2)) (r / 2) → t₂ < s₂ →
      t₁ + s₁ = t₂ + s₂ → ψ t₁ + ψ s₁ = ψ t₂ + ψ s₂ → t₁ < t₂ → False := by
    intro t₁ s₁ t₂ s₂ ht₁ hs₁ hts₁ ht₂ hs₂ hts₂ hsum hψsum hlt
    let u : ℝ := t₁ + s₁
    let h : ℝ → ℝ := fun t => ψ t + ψ (u - t)
    have hrpos : 0 < r := by linarith [ht₁.1, ht₁.2]
    have hmem2 : ∀ t ∈ Icc t₁ t₂, t ∈ Ioo (-(2 * r)) (2 * r) ∧ u - t ∈ Ioo (-(2 * r)) (2 * r) := by
      intro t ht
      refine ⟨⟨by linarith [ht₁.1, ht.1], by linarith [ht₂.2, ht.2]⟩,
        ⟨by linarith [hs₂.1, ht.2, hsum], by linarith [hs₁.2, ht.1]⟩⟩
    have hh_deriv : ∀ t ∈ Icc t₁ t₂, HasDerivAt h (deriv ψ t - deriv ψ (u - t)) t := by
      intro t ht
      obtain ⟨hm1, hm2⟩ := hmem2 t ht
      have hd1 : HasDerivAt ψ (deriv ψ t) t :=
        ((hψ_cd.contDiffAt (isOpen_Ioo.mem_nhds hm1)).differentiableAt (by simp)).hasDerivAt
      have hd2 : HasDerivAt ψ (deriv ψ (u - t)) (u - t) :=
        ((hψ_cd.contDiffAt (isOpen_Ioo.mem_nhds hm2)).differentiableAt (by simp)).hasDerivAt
      have hsub : HasDerivAt (fun x : ℝ => u - x) (-1) t := by
        have h1 := (hasDerivAt_const t u).sub (hasDerivAt_id t)
        rw [zero_sub] at h1
        exact h1
      have hcomp : HasDerivAt (fun x : ℝ => ψ (u - x)) (-deriv ψ (u - t)) t := by
        have h1 := hd2.comp t hsub
        rw [mul_neg_one] at h1
        exact h1
      have hadd := hd1.add hcomp
      rw [← sub_eq_add_neg] at hadd
      exact hadd
    obtain ⟨z, hz, hslope⟩ := exists_deriv_eq_slope h hlt
      (fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hh_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
    have hhz : h t₂ = h t₁ := by
      dsimp [h, u]
      have hu1 : t₁ + s₁ - t₁ = s₁ := by ring
      have hu2 : t₁ + s₁ - t₂ = s₂ := by linarith
      rw [hu1, hu2]
      exact hψsum.symm
    have hdz0 : deriv h z = 0 := by
      rw [hslope, hhz, sub_self, zero_div]
    have hdz : deriv h z = deriv ψ z - deriv ψ (u - z) :=
      (hh_deriv z ⟨hz.1.le, hz.2.le⟩).deriv
    rw [hdz] at hdz0
    obtain ⟨hzm1, hzm2⟩ := hmem2 z ⟨hz.1.le, hz.2.le⟩
    have hbound := hmono z hzm1 (u - z) hzm2
    rw [hdz0, abs_zero] at hbound
    have hgap : 0 < (u - z) - z := by linarith [hz.2, hts₂, hsum]
    have habs : |z - (u - z)| = (u - z) - z := by
      rw [abs_sub_comm, abs_of_pos hgap]
    rw [habs] at hbound
    nlinarith
  have hfirst : WithLp.ofLp w₁ 0 = WithLp.ofLp w₂ 0 := by
    rcases lt_trichotomy (WithLp.ofLp w₁ 0) (WithLp.ofLp w₂ 0) with hlt | heq | hgt
    · exact False.elim (haux _ _ _ _ hw₁.1 hw₁.2.1 hw₁.2.2 hw₂.1 hw₂.2.1 hw₂.2.2 h0 h1 hlt)
    · exact heq
    · exact False.elim (haux _ _ _ _ hw₂.1 hw₂.2.1 hw₂.2.2 hw₁.1 hw₁.2.1 hw₁.2.2 h0.symm h1.symm hgt)
  have hsecond : WithLp.ofLp w₁ 1 = WithLp.ofLp w₂ 1 := by linarith
  ext i
  fin_cases i
  · exact hfirst
  · exact hsecond

private lemma volume_diag_zero (I : Set ℝ) :
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 = p.2} = 0 := by
  have hsub : {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 = p.2} ⊆ {p : ℝ × ℝ | p.1 = p.2} :=
    fun _ hp => hp.2.2
  refine measure_mono_null hsub ?_
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    isClosed_eq continuous_fst continuous_snd |>.measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
    intro t
    have heq : Prod.mk t ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {t} := by
      ext s; simp [eq_comm]
    rw [heq, Real.volume_singleton]
  simp only [hslice, lintegral_zero]

end OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H3

open OMA.S_mo_294500 OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H3 MeasureTheory Metric Set Filter in
open scoped ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform Topology in
theorem result : OMA.R_mo_294500_R1_H4_R1_H4_R1_H1_R1.H3 := by
  classical
  intro p' r c hp4 hp6 hr hc ψ hψ_cd hmono hHLS hHY
  let α : ℝ := p' / (p' - 2) - 1
  let a : ℝ := 2 / (2 - α)
  let r' : ℝ := p' / (p' - 2)
  let r0 : ℝ := r' / (r' - 1)
  obtain ⟨Chls, hChls_pos, hChls⟩ := hHLS
  obtain ⟨Chy, hChy_pos, hChy⟩ := hHY
  have hp2_pos : 0 < p' - 2 := by linarith
  have hp3_pos : 0 < p' - 3 := by linarith
  have hp'_pos : 0 < p' := by linarith
  have hr'_gt1 : 1 < r' := by
    dsimp [r']; rw [one_lt_div hp2_pos]; linarith
  have hr'_lt2 : r' < 2 := by
    dsimp [r']; rw [div_lt_iff₀ hp2_pos]; linarith
  have hr'_pos : 0 < r' := by linarith
  have hα_eq : α = r' - 1 := rfl
  have hα_pos : 0 < α := by dsimp [α]; linarith [hr'_gt1]
  have hα_lt1 : α < 1 := by dsimp [α]; linarith [hr'_lt2]
  have hr0_eq : r0 = p' / 2 := by
    dsimp [r0, r']
    field_simp
    ring
  have hr0_pos : 0 < r0 := by rw [hr0_eq]; linarith
  have hr0_sub1 : r0 - 1 = (p' - 2) / 2 := by rw [hr0_eq]; ring
  have hr0_sub1_pos : 0 < r0 - 1 := by rw [hr0_sub1]; linarith
  have h2α : 2 - α = 2 * (p' - 3) / (p' - 2) := by
    dsimp [α]
    field_simp
    ring
  have ha_eq : a = (p' - 2) / (p' - 3) := by
    dsimp [a]
    rw [h2α]
    field_simp
  have ha_pos : 0 < a := by rw [ha_eq]; positivity
  have hra_eq : r' * a = p' / (p' - 3) := by
    rw [ha_eq]
    dsimp [r']
    field_simp
  have h2a_mul : (2 / a) * (r0 - 1) = p' - 3 := by
    rw [ha_eq, hr0_sub1]
    field_simp
  let I : Set ℝ := Ioo (-(r / 2)) (r / 2)
  let I2 : Set ℝ := Ioo (-(2 * r)) (2 * r)
  have hI_sub_I2 : I ⊆ I2 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIcc_sub_I2 : Icc (-(r / 2)) (r / 2) ⊆ I2 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hI_open : IsOpen I := isOpen_Ioo
  have hI_meas : MeasurableSet I := measurableSet_Ioo
  have hvol_I : volume I = ENNReal.ofReal r := by
    dsimp [I]; rw [Real.volume_Ioo]; congr 1; ring
  have hDψ_cont_I2 : ContinuousOn (deriv ψ) I2 := by
    intro t ht
    exact (contDiffAt_deriv_infty (hψ_cd.contDiffAt (isOpen_Ioo.mem_nhds ht))).continuousAt.continuousWithinAt
  have hDψ_cont_I : ContinuousOn (deriv ψ) I := hDψ_cont_I2.mono hI_sub_I2
  have hψ_cont_I : ContinuousOn ψ I := hψ_cd.continuousOn.mono hI_sub_I2
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hDψ_cont_I2.mono hIcc_sub_I2)
  let M : ℝ := max M0 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hDψ_bdd : ∀ t ∈ I, |deriv ψ t| ≤ M := fun t ht => by
    have h1 := hM0 t (Ioo_subset_Icc_self ht)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  let dψ : ℝ → ℝ := Set.indicator I (deriv ψ)
  have hdψ_meas : Measurable dψ := continuousOn_indicator_measurable hI_open hDψ_cont_I
  let Φ : Space 2 → Space 2 := fun w =>
    WithLp.toLp 2 ![WithLp.ofLp w 0 + WithLp.ofLp w 1, ψ (WithLp.ofLp w 0) + ψ (WithLp.ofLp w 1)]
  let Δ : Set (Space 2) :=
    {w : Space 2 | WithLp.ofLp w 0 ∈ I ∧ WithLp.ofLp w 1 ∈ I ∧ WithLp.ofLp w 0 < WithLp.ofLp w 1}
  let Δε : ℝ → Set (Space 2) := fun ε =>
    {w : Space 2 | WithLp.ofLp w 0 ∈ I ∧ WithLp.ofLp w 1 ∈ I ∧ ε < WithLp.ofLp w 1 - WithLp.ofLp w 0}
  have hproj0_cont : Continuous (fun w : Space 2 => WithLp.ofLp w 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : Space 2 →L[ℝ] ℝ).continuous
  have hproj1_cont : Continuous (fun w : Space 2 => WithLp.ofLp w 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : Space 2 →L[ℝ] ℝ).continuous
  have hΔ_open : IsOpen Δ :=
    (hI_open.preimage hproj0_cont).inter
      ((hI_open.preimage hproj1_cont).inter (isOpen_lt hproj0_cont hproj1_cont))
  have hΔ_meas : MeasurableSet Δ := hΔ_open.measurableSet
  have hΔε_open : ∀ ε : ℝ, IsOpen (Δε ε) := fun ε =>
    (hI_open.preimage hproj0_cont).inter
      ((hI_open.preimage hproj1_cont).inter (isOpen_lt continuous_const (hproj1_cont.sub hproj0_cont)))
  have hΔε_sub_Δ : ∀ {ε : ℝ}, 0 ≤ ε → Δε ε ⊆ Δ := fun hε w hw =>
    ⟨hw.1, hw.2.1, by linarith [hw.2.2]⟩
  have hΦ_inj : InjOn Φ Δ := injOn_sumMap hc hψ_cd hmono
  have hΦ_sderiv : ∀ w ∈ Δ,
      HasStrictFDerivAt Φ (jacCLM (deriv ψ (WithLp.ofLp w 0)) (deriv ψ (WithLp.ofLp w 1))) w := by
    intro w hw
    exact hasStrictFDerivAt_sumMap
      (hψ_cd.contDiffAt (isOpen_Ioo.mem_nhds (hI_sub_I2 hw.1)))
      (hψ_cd.contDiffAt (isOpen_Ioo.mem_nhds (hI_sub_I2 hw.2.1)))
  have hΦ_det_ne : ∀ w ∈ Δ,
      (jacCLM (deriv ψ (WithLp.ofLp w 0)) (deriv ψ (WithLp.ofLp w 1))).det ≠ 0 := by
    intro w hw
    rw [jacCLM_det]
    intro h0
    have hb := hmono (WithLp.ofLp w 1) (hI_sub_I2 hw.2.1) (WithLp.ofLp w 0) (hI_sub_I2 hw.1)
    rw [h0, abs_zero] at hb
    have hpos : 0 < |WithLp.ofLp w 1 - WithLp.ofLp w 0| := abs_pos.mpr (sub_ne_zero.mpr hw.2.2.ne')
    nlinarith
  have hΦ_open_image : ∀ U : Set (Space 2), IsOpen U → U ⊆ Δ → IsOpen (Φ '' U) := by
    intro U hU_open hU_sub
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨w, hwU, rfl⟩
    have hwΔ : w ∈ Δ := hU_sub hwU
    let L := (jacCLM (deriv ψ (WithLp.ofLp w 0)) (deriv ψ (WithLp.ofLp w 1))).toContinuousLinearEquivOfDetNeZero
      (hΦ_det_ne w hwΔ)
    have hsd : HasStrictFDerivAt Φ (L : Space 2 →L[ℝ] Space 2) w := by
      simpa [L, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using hΦ_sderiv w hwΔ
    have hmap : Filter.map Φ (𝓝 w) = 𝓝 (Φ w) := hsd.map_nhds_eq_of_equiv
    rw [← hmap]
    exact Filter.image_mem_map (hU_open.mem_nhds hwU)
  let Ω : Set (Space 2) := Φ '' Δ
  have hΩ_open : IsOpen Ω := hΦ_open_image Δ hΔ_open Subset.rfl
  let Φinv : Space 2 → Space 2 := fun y =>
    if hy : y ∈ Ω then Classical.choose hy else 0
  have hΦinv_mem : ∀ {y : Space 2} (hy : y ∈ Ω), Φinv y ∈ Δ := fun hy => by
    dsimp [Φinv]; rw [dif_pos hy]; exact (Classical.choose_spec hy).1
  have hΦinv_right : ∀ {y : Space 2} (hy : y ∈ Ω), Φ (Φinv y) = y := fun hy => by
    dsimp [Φinv]; rw [dif_pos hy]; exact (Classical.choose_spec hy).2
  have hΦinv_left : ∀ {w : Space 2}, w ∈ Δ → Φinv (Φ w) = w := fun {w} hw => by
    have hmem : Φ w ∈ Ω := ⟨w, hw, rfl⟩
    exact hΦ_inj (hΦinv_mem hmem) hw (hΦinv_right hmem)
  have hΦinv_meas : Measurable Φinv := by
    refine measurable_of_isOpen fun W hW => ?_
    have hpre : Φinv ⁻¹' W = (Φ '' (Δ ∩ W)) ∪ (Ωᶜ ∩ {y : Space 2 | (0 : Space 2) ∈ W}) := by
      ext y
      constructor
      · intro hy
        by_cases hΩy : y ∈ Ω
        · left
          refine ⟨Φinv y, ⟨hΦinv_mem hΩy, hy⟩, hΦinv_right hΩy⟩
        · right
          refine ⟨hΩy, ?_⟩
          simpa [Φinv, hΩy] using hy
      · rintro (⟨w, ⟨hwΔ, hwW⟩, rfl⟩ | ⟨hΩy, h0W⟩)
        · simpa [hΦinv_left hwΔ] using hwW
        · show Φinv y ∈ W
          dsimp [Φinv]
          rw [dif_neg hΩy]
          exact h0W
    rw [hpre]
    have h1 : IsOpen (Φ '' (Δ ∩ W)) := hΦ_open_image (Δ ∩ W) (hΔ_open.inter hW) inter_subset_left
    have h2 : MeasurableSet (Ωᶜ ∩ {y : Space 2 | (0 : Space 2) ∈ W}) := by
      by_cases h0 : (0 : Space 2) ∈ W
      · simp [h0, hΩ_open.measurableSet.compl]
      · simp [h0]
    exact h1.measurableSet.union h2
  -- Define final constant C
  let Cpow : ℝ := 2 ^ r0 * Chy * (c ^ (-α) * Chls) ^ (r0 - 1)
  have hCpow_pos : 0 < Cpow := by
    dsimp [Cpow]
    have h1 : 0 < (2 : ℝ) ^ r0 := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : 0 < c ^ (-α) := Real.rpow_pos_of_pos hc _
    have h3 : 0 < (c ^ (-α) * Chls) ^ (r0 - 1) := Real.rpow_pos_of_pos (mul_pos h2 hChls_pos) _
    exact mul_pos (mul_pos h1 hChy_pos) h3
  let C : ℝ := Cpow ^ (1 / p')
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hCpow_pos _
  refine ⟨C, hC_pos, fun g hg_meas hg_bdd => ?_⟩
  obtain ⟨B0, hB0⟩ := hg_bdd
  let B : ℝ := max B0 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hg_B : ∀ t : ℝ, ‖g t‖ ≤ B := fun t => (hB0 t).trans (le_max_left _ _)
  -- Helper: truncated pushforward H_ε
  let H : ℝ → Space 2 → ℂ := fun ε =>
    Set.indicator (Φ '' Δε ε) fun y =>
      ((|dψ (WithLp.ofLp (Φinv y) 1) - dψ (WithLp.ofLp (Φinv y) 0)|⁻¹ : ℝ) : ℂ) *
        (g (WithLp.ofLp (Φinv y) 0) * g (WithLp.ofLp (Φinv y) 1))
  -- Volume of e2 ⁻¹' (I ×ˢ I) is finite
  let Q : Set (Space 2) := e2 ⁻¹' (I ×ˢ I)
  have hQ_meas : MeasurableSet Q := e2.measurable (hI_meas.prod hI_meas)
  have hvol_Q : volume Q = ENNReal.ofReal r * ENNReal.ofReal r := by
    have h1 := e2_measurePreserving.measure_preimage (hI_meas.prod hI_meas).nullMeasurableSet
    rw [h1, Measure.volume_eq_prod, Measure.prod_prod, hvol_I]
  have hvol_Q_lt : volume Q < ⊤ := by
    rw [hvol_Q]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  -- For any ε > 0, check properties of H ε
  have hH_meas : ∀ ε : ℝ, 0 < ε → Measurable (H ε) := by
    intro ε hε
    have hΩε_open : IsOpen (Φ '' Δε ε) := hΦ_open_image (Δε ε) (hΔε_open ε) (hΔε_sub_Δ hε.le)
    refine Measurable.indicator ?_ hΩε_open.measurableSet
    have hcoord0 : Measurable (fun y : Space 2 => WithLp.ofLp (Φinv y) 0) :=
      hproj0_cont.measurable.comp hΦinv_meas
    have hcoord1 : Measurable (fun y : Space 2 => WithLp.ofLp (Φinv y) 1) :=
      hproj1_cont.measurable.comp hΦinv_meas
    have hjac_meas : Measurable (fun y : Space 2 =>
        ((|dψ (WithLp.ofLp (Φinv y) 1) - dψ (WithLp.ofLp (Φinv y) 0)|⁻¹ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (((hdψ_meas.comp hcoord1).sub (hdψ_meas.comp hcoord0)).abs.inv)
    exact hjac_meas.mul ((hg_meas.comp hcoord0).mul (hg_meas.comp hcoord1))
  have hΩε_vol_lt : ∀ ε : ℝ, 0 < ε → volume (Φ '' Δε ε) < ⊤ := by
    intro ε hε
    have hsubΔ : Δε ε ⊆ Δ := hΔε_sub_Δ hε.le
    have hsubQ : Δε ε ⊆ Q := fun w hw => ⟨hw.1, hw.2.1⟩
    have hvol := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image
      (μ := volume) (hΔε_open ε).measurableSet
      (fun w hw => (hΦ_sderiv w (hsubΔ hw)).hasFDerivAt.hasFDerivWithinAt)
      (hΦ_inj.mono hsubΔ)
    rw [← hvol]
    have hle : ∫⁻ w in Δε ε,
          ENNReal.ofReal |(jacCLM (deriv ψ (WithLp.ofLp w 0)) (deriv ψ (WithLp.ofLp w 1))).det| ≤
        ∫⁻ _w in Q, ENNReal.ofReal (2 * M) := by
      refine (setLIntegral_mono_ae' (hΔε_open ε).measurableSet (Filter.Eventually.of_forall fun w hw => ?_)).trans
        (lintegral_mono_set hsubQ)
      rw [jacCLM_det]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := hDψ_bdd (WithLp.ofLp w 1) hw.2.1
      have h0 := hDψ_bdd (WithLp.ofLp w 0) hw.1
      have htri := abs_sub (deriv ψ (WithLp.ofLp w 1)) (deriv ψ (WithLp.ofLp w 0))
      linarith
    calc ∫⁻ w in Δε ε,
            ENNReal.ofReal |(jacCLM (deriv ψ (WithLp.ofLp w 0)) (deriv ψ (WithLp.ofLp w 1))).det|
        ≤ ∫⁻ _w in Q, ENNReal.ofReal (2 * M) := hle
      _ = ENNReal.ofReal (2 * M) * volume Q := by simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_Q_lt
  have hH_norm_le : ∀ ε : ℝ, 0 < ε → ∀ y : Space 2,
      ‖H ε y‖ ≤ Set.indicator (Φ '' Δε ε) (fun _ => (c * ε)⁻¹ * B ^ 2) y := by
    intro ε hε y
    by_cases hy : y ∈ Φ '' Δε ε
    · simp only [H, Set.indicator_of_mem hy]
      obtain ⟨w, hw, rfl⟩ := hy
      have hwΔ : w ∈ Δ := hΔε_sub_Δ hε.le hw
      rw [hΦinv_left hwΔ]
      simp only [dψ, Set.indicator_of_mem hw.1, Set.indicator_of_mem hw.2.1]
      have hJ_ge : c * ε ≤ |deriv ψ (WithLp.ofLp w 1) - deriv ψ (WithLp.ofLp w 0)| := by
        have h1 := hmono (WithLp.ofLp w 1) (hI_sub_I2 hw.2.1) (WithLp.ofLp w 0) (hI_sub_I2 hw.1)
        have h2 : ε < |WithLp.ofLp w 1 - WithLp.ofLp w 0| := by
          rw [abs_of_pos (by linarith [hw.2.2])]; exact hw.2.2
        nlinarith
      have hinv_le : |deriv ψ (WithLp.ofLp w 1) - deriv ψ (WithLp.ofLp w 0)|⁻¹ ≤ (c * ε)⁻¹ :=
        inv_anti₀ (mul_pos hc hε) hJ_ge
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (abs_nonneg _))]
      have hgg : ‖g (WithLp.ofLp w 0)‖ * ‖g (WithLp.ofLp w 1)‖ ≤ B ^ 2 := by
        rw [sq]
        exact mul_le_mul (hg_B _) (hg_B _) (norm_nonneg _) hB_nn
      exact mul_le_mul hinv_le hgg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (inv_nonneg.mpr (mul_pos hc hε).le)
    · simp [H, hy]
  have hH_int : ∀ ε : ℝ, 0 < ε → Integrable (H ε) := by
    intro ε hε
    have hΩε_open : IsOpen (Φ '' Δε ε) := hΦ_open_image (Δε ε) (hΔε_open ε) (hΔε_sub_Δ hε.le)
    have hdom : Integrable (Set.indicator (Φ '' Δε ε) (fun _ : Space 2 => (c * ε)⁻¹ * B ^ 2)) :=
      (integrableOn_const (hΩε_vol_lt ε hε).ne).integrable_indicator hΩε_open.measurableSet
    exact hdom.mono' (hH_meas ε hε).aestronglyMeasurable (Filter.Eventually.of_forall (hH_norm_le ε hε))
  have hH_memLp2 : ∀ ε : ℝ, 0 < ε → MemLp (H ε) 2 := by
    intro ε hε
    have hΩε_open : IsOpen (Φ '' Δε ε) := hΦ_open_image (Δε ε) (hΔε_open ε) (hΔε_sub_Δ hε.le)
    have hdom : MemLp (Set.indicator (Φ '' Δε ε) (fun _ : Space 2 => (c * ε)⁻¹ * B ^ 2)) 2 :=
      memLp_indicator_const 2 hΩε_open.measurableSet _ (Or.inr (hΩε_vol_lt ε hε).ne)
    exact hdom.mono' (hH_meas ε hε).aestronglyMeasurable (Filter.Eventually.of_forall (hH_norm_le ε hε))
  -- Step A: Exact Fourier transform of H ε via change of variables
  have hFH_eq : ∀ ε : ℝ, 0 < ε → ∀ x : Space 2,
      𝓕 (H ε) x = ∫ w in Δε ε, Real.fourierChar (-⟪Φ w, x⟫) • (g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1)) := by
    intro ε hε x
    have hsubΔ : Δε ε ⊆ Δ := hΔε_sub_Δ hε.le
    have hΩε_open : IsOpen (Φ '' Δε ε) := hΦ_open_image (Δε ε) (hΔε_open ε) hsubΔ
    rw [Real.fourier_eq]
    have hsupp : ∫ y : Space 2, Real.fourierChar (-⟪y, x⟫) • H ε y =
        ∫ y in Φ '' Δε ε, Real.fourierChar (-⟪y, x⟫) • H ε y := by
      rw [← integral_indicator hΩε_open.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ Φ '' Δε ε
      · simp [hy]
      · simp [H, hy]
    rw [hsupp, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (μ := volume) (hΔε_open ε).measurableSet
      (fun w hw => (hΦ_sderiv w (hsubΔ hw)).hasFDerivAt.hasFDerivWithinAt)
      (hΦ_inj.mono hsubΔ)]
    refine setIntegral_congr_fun (hΔε_open ε).measurableSet fun w hw => ?_
    have hwΔ : w ∈ Δ := hsubΔ hw
    have hmem : Φ w ∈ Φ '' Δε ε := ⟨w, hw, rfl⟩
    rw [jacCLM_det]
    simp only [H, Set.indicator_of_mem hmem, hΦinv_left hwΔ,
      dψ, Set.indicator_of_mem hw.1, Set.indicator_of_mem hw.2.1]
    have hJ_pos : 0 < |deriv ψ (WithLp.ofLp w 1) - deriv ψ (WithLp.ofLp w 0)| := by
      have h1 := hmono (WithLp.ofLp w 1) (hI_sub_I2 hw.2.1) (WithLp.ofLp w 0) (hI_sub_I2 hw.1)
      have h2 : 0 < |WithLp.ofLp w 1 - WithLp.ofLp w 0| := abs_pos.mpr (sub_ne_zero.mpr hwΔ.2.2.ne')
      nlinarith
    rw [smul_comm, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hJ_pos.ne', Complex.ofReal_one, one_mul]
  -- Step B: Uniform L^{r'} bound on H ε via change of variables + HLS
  let gtilde : ℝ → ℝ≥0∞ := Set.indicator I (fun t => ‖g t‖ₑ ^ r')
  have hgtilde_meas : Measurable gtilde :=
    (hg_meas.enorm.pow_const r').indicator hI_meas
  have hH_Lr' : ∀ ε : ℝ, 0 < ε →
      ∫⁻ y : Space 2, ‖H ε y‖ₑ ^ r' ≤
        ENNReal.ofReal (c ^ (-α) * Chls) *
          (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ (2 / a) := by
    intro ε hε
    have hsubΔ : Δε ε ⊆ Δ := hΔε_sub_Δ hε.le
    have hΩε_open : IsOpen (Φ '' Δε ε) := hΦ_open_image (Δε ε) (hΔε_open ε) hsubΔ
    have hsupp : ∫⁻ y : Space 2, ‖H ε y‖ₑ ^ r' = ∫⁻ y in Φ '' Δε ε, ‖H ε y‖ₑ ^ r' := by
      rw [← lintegral_indicator hΩε_open.measurableSet]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ Φ '' Δε ε
      · simp [hy]
      · simp [H, hy, ENNReal.zero_rpow_of_pos hr'_pos]
    rw [hsupp, MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := volume) (hΔε_open ε).measurableSet
      (fun w hw => (hΦ_sderiv w (hsubΔ hw)).hasFDerivAt.hasFDerivWithinAt)
      (hΦ_inj.mono hsubΔ)]
    have hpt : ∀ w ∈ Δε ε,
        ENNReal.ofReal |(jacCLM (deriv ψ (WithLp.ofLp w 0)) (deriv ψ (WithLp.ofLp w 1))).det| *
          ‖H ε (Φ w)‖ₑ ^ r' ≤
        ENNReal.ofReal (c ^ (-α)) *
          (ENNReal.ofReal (|WithLp.ofLp w 1 - WithLp.ofLp w 0| ^ (-α)) *
            gtilde (WithLp.ofLp w 0) * gtilde (WithLp.ofLp w 1)) := by
      intro w hw
      have hwΔ : w ∈ Δ := hsubΔ hw
      have hmem : Φ w ∈ Φ '' Δε ε := ⟨w, hw, rfl⟩
      rw [jacCLM_det]
      simp only [H, Set.indicator_of_mem hmem, hΦinv_left hwΔ,
        dψ, Set.indicator_of_mem hw.1, Set.indicator_of_mem hw.2.1,
        gtilde]
      set J : ℝ := |deriv ψ (WithLp.ofLp w 1) - deriv ψ (WithLp.ofLp w 0)|
      have hdiff_pos : 0 < |WithLp.ofLp w 1 - WithLp.ofLp w 0| :=
        abs_pos.mpr (sub_ne_zero.mpr hwΔ.2.2.ne')
      have hJ_ge : c * |WithLp.ofLp w 1 - WithLp.ofLp w 0| ≤ J :=
        hmono (WithLp.ofLp w 1) (hI_sub_I2 hw.2.1) (WithLp.ofLp w 0) (hI_sub_I2 hw.1)
      have hJ_pos : 0 < J := lt_of_lt_of_le (mul_pos hc hdiff_pos) hJ_ge
      have hen : ‖((J⁻¹ : ℝ) : ℂ) * (g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1))‖ₑ =
          ENNReal.ofReal (J⁻¹) * (‖g (WithLp.ofLp w 0)‖ₑ * ‖g (WithLp.ofLp w 1)‖ₑ) := by
        rw [enorm_mul, enorm_mul, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hJ_pos.le)]
      rw [hen, ENNReal.mul_rpow_of_nonneg _ _ hr'_pos.le,
        ENNReal.mul_rpow_of_nonneg _ _ hr'_pos.le,
        ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hJ_pos), ← mul_assoc,
        ← ENNReal.ofReal_mul hJ_pos.le]
      have hJ_rpow : J * (J⁻¹) ^ r' = J ^ (-α) := by
        rw [Real.inv_rpow hJ_pos.le, ← Real.rpow_neg hJ_pos.le]
        conv_lhs => lhs; rw [← Real.rpow_one J]
        rw [← Real.rpow_add hJ_pos]
        congr 1; dsimp [α, r']; ring
      have hJ_le : J ^ (-α) ≤ c ^ (-α) * |WithLp.ofLp w 1 - WithLp.ofLp w 0| ^ (-α) := by
        rw [← Real.mul_rpow hc.le hdiff_pos.le]
        exact Real.rpow_le_rpow_of_nonpos (mul_pos hc hdiff_pos) hJ_ge (by linarith)
      rw [hJ_rpow, ← mul_assoc]
      calc ENNReal.ofReal (J ^ (-α)) * ‖g (WithLp.ofLp w 0)‖ₑ ^ r' * ‖g (WithLp.ofLp w 1)‖ₑ ^ r'
          ≤ ENNReal.ofReal (c ^ (-α) * |WithLp.ofLp w 1 - WithLp.ofLp w 0| ^ (-α)) *
              ‖g (WithLp.ofLp w 0)‖ₑ ^ r' * ‖g (WithLp.ofLp w 1)‖ₑ ^ r' := by gcongr
        _ = ENNReal.ofReal (c ^ (-α)) *
              (ENNReal.ofReal (|WithLp.ofLp w 1 - WithLp.ofLp w 0| ^ (-α)) *
                ‖g (WithLp.ofLp w 0)‖ₑ ^ r' * ‖g (WithLp.ofLp w 1)‖ₑ ^ r') := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
            ring
    have hstep1 :
        ∫⁻ w in Δε ε,
          ENNReal.ofReal |(jacCLM (deriv ψ (WithLp.ofLp w 0)) (deriv ψ (WithLp.ofLp w 1))).det| *
            ‖H ε (Φ w)‖ₑ ^ r' ≤
        ENNReal.ofReal (c ^ (-α)) *
          ∫⁻ w : Space 2,
            ENNReal.ofReal (|WithLp.ofLp w 1 - WithLp.ofLp w 0| ^ (-α)) *
              gtilde (WithLp.ofLp w 0) * gtilde (WithLp.ofLp w 1) := by
      calc ∫⁻ w in Δε ε,
              ENNReal.ofReal |(jacCLM (deriv ψ (WithLp.ofLp w 0)) (deriv ψ (WithLp.ofLp w 1))).det| *
                ‖H ε (Φ w)‖ₑ ^ r'
          ≤ ∫⁻ w in Δε ε,
              ENNReal.ofReal (c ^ (-α)) *
                (ENNReal.ofReal (|WithLp.ofLp w 1 - WithLp.ofLp w 0| ^ (-α)) *
                  gtilde (WithLp.ofLp w 0) * gtilde (WithLp.ofLp w 1)) :=
            setLIntegral_mono_ae' (hΔε_open ε).measurableSet (Filter.Eventually.of_forall hpt)
        _ ≤ ∫⁻ w : Space 2,
              ENNReal.ofReal (c ^ (-α)) *
                (ENNReal.ofReal (|WithLp.ofLp w 1 - WithLp.ofLp w 0| ^ (-α)) *
                  gtilde (WithLp.ofLp w 0) * gtilde (WithLp.ofLp w 1)) :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (c ^ (-α)) *
              ∫⁻ w : Space 2,
                ENNReal.ofReal (|WithLp.ofLp w 1 - WithLp.ofLp w 0| ^ (-α)) *
                  gtilde (WithLp.ofLp w 0) * gtilde (WithLp.ofLp w 1) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have htonelli :
        ∫⁻ w : Space 2,
          ENNReal.ofReal (|WithLp.ofLp w 1 - WithLp.ofLp w 0| ^ (-α)) *
            gtilde (WithLp.ofLp w 0) * gtilde (WithLp.ofLp w 1) =
        ∫⁻ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * gtilde t * gtilde s := by
      let K : ℝ × ℝ → ℝ≥0∞ := fun p =>
        ENNReal.ofReal (|p.2 - p.1| ^ (-α)) * gtilde p.1 * gtilde p.2
      have hK_meas : Measurable K :=
        ((ENNReal.continuous_ofReal.measurable.comp
            (((measurable_snd.sub measurable_fst).abs).pow_const (-α))).mul
          (hgtilde_meas.comp measurable_fst)).mul (hgtilde_meas.comp measurable_snd)
      have h1 : ∫⁻ w : Space 2, K (e2 w) = ∫⁻ p : ℝ × ℝ, K p :=
        e2_measurePreserving.lintegral_comp_emb e2.measurableEmbedding K
      have h2 : ∫⁻ p : ℝ × ℝ, K p = ∫⁻ s : ℝ, ∫⁻ t : ℝ, K (t, s) := by
        rw [Measure.volume_eq_prod]
        exact MeasureTheory.lintegral_prod_symm K hK_meas.aemeasurable
      exact h1.trans h2
    have hgtilde_pow : ∫⁻ t : ℝ, gtilde t ^ a = ∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3)) := by
      rw [← lintegral_indicator hI_meas]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ I
      · simp only [gtilde, Set.indicator_of_mem ht]
        rw [← ENNReal.rpow_mul, hra_eq]
      · simp [gtilde, ht, ENNReal.zero_rpow_of_pos ha_pos]
    calc ∫⁻ w in Δε ε,
            ENNReal.ofReal |(jacCLM (deriv ψ (WithLp.ofLp w 0)) (deriv ψ (WithLp.ofLp w 1))).det| *
              ‖H ε (Φ w)‖ₑ ^ r'
        ≤ ENNReal.ofReal (c ^ (-α)) *
            ∫⁻ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * gtilde t * gtilde s := by
          rw [← htonelli]; exact hstep1
      _ ≤ ENNReal.ofReal (c ^ (-α)) *
            (ENNReal.ofReal Chls * (∫⁻ t : ℝ, gtilde t ^ a) ^ (2 / a)) := by
          gcongr; exact hChls gtilde hgtilde_meas
      _ = ENNReal.ofReal (c ^ (-α) * Chls) *
            (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ (2 / a) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _), hgtilde_pow]
  -- Step C: Symmetry & squaring: 2 * ∫_Δ = (E_g x) ^ 2
  let Eg : Space 2 → ℂ := fun x =>
    ∫ t in I, Real.fourierChar (-(WithLp.ofLp x 0 * t + WithLp.ofLp x 1 * ψ t)) • g t
  have hsq : ∀ x : Space 2,
      (2 : ℂ) * ∫ w in Δ,
          Real.fourierChar (-⟪Φ w, x⟫) • (g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1)) =
        (Eg x) ^ 2 := by
    intro x
    let fx : ℝ → ℂ := fun t =>
      Real.fourierChar (-(WithLp.ofLp x 0 * t + WithLp.ofLp x 1 * ψ t)) • g t
    let K : ℝ × ℝ → ℂ := fun p => fx p.1 * fx p.2
    have hK_eq : ∀ p : ℝ × ℝ,
        K p = Real.fourierChar (-⟪Φ (e2.symm p), x⟫) • (g p.1 * g p.2) := by
      intro p
      have hinner : ⟪Φ (e2.symm p), x⟫ =
          (WithLp.ofLp x 0 * p.1 + WithLp.ofLp x 1 * ψ p.1) +
          (WithLp.ofLp x 0 * p.2 + WithLp.ofLp x 1 * ψ p.2) := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [Φ, e2_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          RCLike.inner_apply, conj_trivial]
        ring
      have hchar : Real.fourierChar (-⟪Φ (e2.symm p), x⟫) =
          Real.fourierChar (-(WithLp.ofLp x 0 * p.1 + WithLp.ofLp x 1 * ψ p.1)) *
          Real.fourierChar (-(WithLp.ofLp x 0 * p.2 + WithLp.ofLp x 1 * ψ p.2)) := by
        rw [hinner, neg_add, AddChar.map_add_eq_mul]
      dsimp [K, fx]
      rw [hchar, Circle.smul_def, Circle.smul_def, Circle.smul_def, Circle.coe_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    have hK_symm : ∀ p : ℝ × ℝ, K (Prod.swap p) = K p := fun p => by
      dsimp [K]; ring
    have hfx_meas : Measurable (Set.indicator I fx) := by
      have hphase : ContinuousOn (fun t : ℝ =>
          (Real.fourierChar (-(WithLp.ofLp x 0 * t + WithLp.ofLp x 1 * ψ t)) : ℂ)) I := by
        refine (continuous_subtype_val.comp Real.continuous_fourierChar).comp_continuousOn ?_
        exact ((continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul hψ_cont_I)).neg
      have hphase_m : Measurable (Set.indicator I fun t : ℝ =>
          (Real.fourierChar (-(WithLp.ofLp x 0 * t + WithLp.ofLp x 1 * ψ t)) : ℂ)) :=
        continuousOn_indicator_measurable hI_open hphase
      convert hphase_m.mul hg_meas using 1
      ext t
      by_cases ht : t ∈ I
      · simp [fx, ht, Circle.smul_def, smul_eq_mul]
      · simp [ht]
    have hK_int : IntegrableOn K (I ×ˢ I) volume := by
      have hmeas_ind : Measurable (Set.indicator (I ×ˢ I) K) := by
        convert (hfx_meas.comp measurable_fst).mul (hfx_meas.comp measurable_snd) using 1
        ext p
        by_cases hp : p ∈ I ×ˢ I
        · simp [K, hp, hp.1, hp.2]
        · simp only [Set.indicator_of_notMem hp]
          by_cases h1 : p.1 ∈ I
          · have h2 : p.2 ∉ I := fun h2 => hp ⟨h1, h2⟩
            simp [h1, h2]
          · simp [h1]
      have hvol_II : (volume : Measure (ℝ × ℝ)) (I ×ˢ I) < ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, hvol_I]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      have hdom : IntegrableOn (fun _ : ℝ × ℝ => B ^ 2) (I ×ˢ I) volume :=
        integrableOn_const hvol_II.ne
      refine hdom.mono' (hmeas_ind.aestronglyMeasurable.restrict.congr
          (ae_restrict_of_forall_mem (hI_meas.prod hI_meas) fun p hp => Set.indicator_of_mem hp K))
        (ae_restrict_of_forall_mem (hI_meas.prod hI_meas) fun p _ => ?_)
      dsimp [K, fx]
      rw [norm_mul, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
        norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul, sq]
      exact mul_le_mul (hg_B _) (hg_B _) (norm_nonneg _) hB_nn
    let T1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 < p.2}
    let T2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 ∈ I ∧ p.2 < p.1}
    let D0 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 = p.2}
    have hT1_meas : MeasurableSet T1 :=
      (hI_meas.preimage measurable_fst).inter
        ((hI_meas.preimage measurable_snd).inter
          (isOpen_lt continuous_fst continuous_snd).measurableSet)
    have hT2_meas : MeasurableSet T2 :=
      (hI_meas.preimage measurable_fst).inter
        ((hI_meas.preimage measurable_snd).inter
          (isOpen_lt continuous_snd continuous_fst).measurableSet)
    have hD0_null : volume D0 = 0 := volume_diag_zero I
    have hunion : I ×ˢ I = (T1 ∪ T2) ∪ D0 := by
      ext p
      simp only [Set.mem_prod, Set.mem_union, Set.mem_ofPred, T1, T2, D0]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · exact Or.inl (Or.inl ⟨h1, h2, h⟩)
        · exact Or.inr ⟨h1, h2, h⟩
        · exact Or.inl (Or.inr ⟨h1, h2, h⟩)
      · rintro ((⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
    have hdisj : Disjoint T1 T2 := Set.disjoint_left.mpr fun p h1 h2 => lt_asymm h1.2.2 h2.2.2
    have hT1_sub : T1 ⊆ I ×ˢ I := fun _ hp => ⟨hp.1, hp.2.1⟩
    have hT2_sub : T2 ⊆ I ×ˢ I := fun _ hp => ⟨hp.1, hp.2.1⟩
    have hswap : ∫ p in T2, K p = ∫ p in T1, K p := by
      have hpre : Prod.swap ⁻¹' T1 = T2 := by
        ext p; simp [T1, T2]; tauto
      have hmp : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume := by
        rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
      have h1 := hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding K T1
      rw [hpre] at h1
      rw [← h1]
      exact setIntegral_congr_fun hT2_meas fun p _ => (hK_symm p).symm
    have hΔ_eq_T1 : ∫ w in Δ,
          Real.fourierChar (-⟪Φ w, x⟫) • (g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1)) =
        ∫ p in T1, K p := by
      have hpre : e2 ⁻¹' T1 = Δ := by
        ext w; simp [T1, Δ, e2_apply]
      have h1 := e2_measurePreserving.setIntegral_preimage_emb e2.measurableEmbedding K T1
      rw [hpre] at h1
      rw [← h1]
      refine setIntegral_congr_fun hΔ_meas fun w _ => ?_
      rw [hK_eq (e2 w), e2.symm_apply_apply]
      rfl
    have hae_union : (I ×ˢ I : Set (ℝ × ℝ)) =ᵐ[volume] (T1 ∪ T2 : Set (ℝ × ℝ)) := by
      rw [hunion]
      refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
      · exact measure_mono_null (fun p hp => hp.1.resolve_left hp.2) hD0_null
      · rw [Set.diff_eq_empty.mpr Set.subset_union_left, measure_empty]
    have hsplit : ∫ p in I ×ˢ I, K p = (∫ p in T1, K p) + ∫ p in T2, K p := by
      rw [setIntegral_congr_set hae_union,
        setIntegral_union hdisj hT2_meas (hK_int.mono_set hT1_sub) (hK_int.mono_set hT2_sub)]
    have hprod : ∫ p in I ×ˢ I, K p = (Eg x) ^ 2 := by
      rw [sq, Measure.volume_eq_prod]
      exact MeasureTheory.setIntegral_prod_mul fx fx I I
    rw [hΔ_eq_T1, ← hprod, hsplit, hswap, two_mul]
  -- Step D: Pointwise limit as ε_n = 1 / (n + 1) → 0 via Dominated Convergence
  have htendsto : ∀ x : Space 2,
      Tendsto (fun n : ℕ => ‖𝓕 (H (1 / ((n : ℝ) + 1))) x‖ₑ ^ r0) atTop
        (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (-r0)) * ‖Eg x‖ₑ ^ p')) := by
    intro x
    let Fseq : ℕ → Space 2 → ℂ := fun n =>
      Set.indicator (Δε (1 / ((n : ℝ) + 1))) fun w =>
        Real.fourierChar (-⟪Φ w, x⟫) • (g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1))
    let Flim : Space 2 → ℂ :=
      Set.indicator Δ fun w =>
        Real.fourierChar (-⟪Φ w, x⟫) • (g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1))
    have hbase_meas : Measurable (Set.indicator Δ fun w : Space 2 =>
        Real.fourierChar (-⟪Φ w, x⟫) • (g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1))) := by
      have hΦ_cont : ContinuousOn Φ Δ := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn ?_
        rw [continuousOn_pi]
        intro i
        fin_cases i
        · exact (hproj0_cont.add hproj1_cont).continuousOn
        · exact (hψ_cont_I.comp hproj0_cont.continuousOn (fun _ hw => hw.1)).add
            (hψ_cont_I.comp hproj1_cont.continuousOn (fun _ hw => hw.2.1))
      have hphase_cont : ContinuousOn (fun w : Space 2 =>
          (Real.fourierChar (-⟪Φ w, x⟫) : ℂ)) Δ :=
        (continuous_subtype_val.comp Real.continuous_fourierChar).comp_continuousOn
          ((hΦ_cont.inner continuousOn_const).neg)
      have hphase_m : Measurable (Set.indicator Δ fun w : Space 2 =>
          (Real.fourierChar (-⟪Φ w, x⟫) : ℂ)) := by
        refine measurable_of_isOpen fun W hW => ?_
        have hpre : (Set.indicator Δ fun w : Space 2 => (Real.fourierChar (-⟪Φ w, x⟫) : ℂ)) ⁻¹' W =
            (Δ ∩ (fun w => (Real.fourierChar (-⟪Φ w, x⟫) : ℂ)) ⁻¹' W) ∪
              (Δᶜ ∩ {w : Space 2 | (0 : ℂ) ∈ W}) := by
          ext w; by_cases hw : w ∈ Δ <;> simp [hw]
        rw [hpre]
        have h1 : IsOpen (Δ ∩ (fun w => (Real.fourierChar (-⟪Φ w, x⟫) : ℂ)) ⁻¹' W) :=
          hphase_cont.isOpen_inter_preimage hΔ_open hW
        have h2 : MeasurableSet (Δᶜ ∩ {w : Space 2 | (0 : ℂ) ∈ W}) := by
          by_cases h0 : (0 : ℂ) ∈ W
          · simp [h0, hΔ_meas.compl]
          · simp [h0]
        exact h1.measurableSet.union h2
      have hgg_m : Measurable (fun w : Space 2 => g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1)) :=
        (hg_meas.comp hproj0_cont.measurable).mul (hg_meas.comp hproj1_cont.measurable)
      convert hphase_m.mul hgg_m using 1
      ext w
      by_cases hw : w ∈ Δ
      · simp [hw, Circle.smul_def, smul_eq_mul]
      · simp [hw]
    have hFseq_meas : ∀ n : ℕ, AEStronglyMeasurable (Fseq n) volume := by
      intro n
      have hε : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      have hEq : Fseq n = Set.indicator (Δε (1 / ((n : ℝ) + 1))) Flim := by
        ext w
        by_cases hw : w ∈ Δε (1 / ((n : ℝ) + 1))
        · simp only [Fseq, Flim, Set.indicator_of_mem hw,
            Set.indicator_of_mem (hΔε_sub_Δ hε.le hw)]
        · simp only [Fseq, Set.indicator_of_notMem hw]
      rw [hEq]
      exact (hbase_meas.indicator (hΔε_open _).measurableSet).aestronglyMeasurable
    have hdom_int : Integrable (Set.indicator Q (fun _ : Space 2 => B ^ 2)) volume :=
      (integrableOn_const hvol_Q_lt.ne).integrable_indicator hQ_meas
    have hFseq_bdd : ∀ n : ℕ, ∀ᵐ w ∂volume,
        ‖Fseq n w‖ ≤ Set.indicator Q (fun _ : Space 2 => B ^ 2) w := by
      intro n
      refine Filter.Eventually.of_forall fun w => ?_
      by_cases hw : w ∈ Δε (1 / ((n : ℝ) + 1))
      · have hwQ : w ∈ Q := ⟨hw.1, hw.2.1⟩
        dsimp only [Fseq]
        rw [Set.indicator_of_mem hw, Set.indicator_of_mem hwQ,
          Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, norm_mul, sq]
        exact mul_le_mul (hg_B _) (hg_B _) (norm_nonneg _) hB_nn
      · simp only [Fseq, Set.indicator_of_notMem hw, norm_zero]
        by_cases hwQ : w ∈ Q
        · simp [hwQ, sq_nonneg]
        · simp [hwQ]
    have hFseq_lim : ∀ᵐ w ∂volume, Tendsto (fun n : ℕ => Fseq n w) atTop (𝓝 (Flim w)) := by
      refine Filter.Eventually.of_forall fun w => ?_
      by_cases hw : w ∈ Δ
      · have hpos : 0 < WithLp.ofLp w 1 - WithLp.ofLp w 0 := sub_pos.mpr hw.2.2
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
        have hlt : 1 / ((n : ℝ) + 1) < WithLp.ofLp w 1 - WithLp.ofLp w 0 := by
          refine lt_of_le_of_lt ?_ hN
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        have hwn : w ∈ Δε (1 / ((n : ℝ) + 1)) := ⟨hw.1, hw.2.1, hlt⟩
        simp only [Fseq, Flim, Set.indicator_of_mem hw, Set.indicator_of_mem hwn]
      · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
        have hε : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        have hwn : w ∉ Δε (1 / ((n : ℝ) + 1)) := fun h => hw (hΔε_sub_Δ hε.le h)
        simp only [Fseq, Flim, Set.indicator_of_notMem hw, Set.indicator_of_notMem hwn]
    have hlim_int : Tendsto (fun n : ℕ => 𝓕 (H (1 / ((n : ℝ) + 1))) x) atTop
        (𝓝 (∫ w in Δ, Real.fourierChar (-⟪Φ w, x⟫) • (g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1)))) := by
      have h1 := MeasureTheory.tendsto_integral_of_dominated_convergence
        (Set.indicator Q (fun _ : Space 2 => B ^ 2)) hFseq_meas hdom_int hFseq_bdd hFseq_lim
      have heq_n : ∀ n : ℕ, ∫ w : Space 2, Fseq n w = 𝓕 (H (1 / ((n : ℝ) + 1))) x := fun n => by
        rw [hFH_eq _ (by positivity) x, ← integral_indicator (hΔε_open _).measurableSet]
      have heq_lim : ∫ w : Space 2, Flim w =
          ∫ w in Δ, Real.fourierChar (-⟪Φ w, x⟫) • (g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1)) :=
        integral_indicator hΔ_meas
      simpa only [heq_n, heq_lim] using h1
    have hcont_pow : Continuous (fun z : ℂ => ‖z‖ₑ ^ r0) :=
      (ENNReal.continuous_rpow_const (y := r0)).comp continuous_enorm
    have hlim_pow := (hcont_pow.tendsto _).comp hlim_int
    have hval_eq :
        ‖∫ w in Δ, Real.fourierChar (-⟪Φ w, x⟫) • (g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1))‖ₑ ^ r0 =
        ENNReal.ofReal ((2 : ℝ) ^ (-r0)) * ‖Eg x‖ₑ ^ p' := by
      have hhalf :
          ∫ w in Δ, Real.fourierChar (-⟪Φ w, x⟫) • (g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1)) =
            (((2 : ℝ)⁻¹ : ℝ) : ℂ) * (Eg x) ^ 2 := by
        have h := congrArg (fun z : ℂ => (((2 : ℝ)⁻¹ : ℝ) : ℂ) * z) (hsq x)
        have h2 : (((2 : ℝ)⁻¹ : ℝ) : ℂ) * (2 : ℂ) = 1 := by norm_num
        rw [← mul_assoc, h2, one_mul] at h
        exact h
      rw [hhalf, enorm_mul, enorm_pow, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
        ENNReal.mul_rpow_of_nonneg _ _ hr0_pos.le,
        ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹),
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      congr 2
      rw [hr0_eq]
      push_cast
      ring
    simpa only [Function.comp_def, hval_eq] using hlim_pow
  -- Step E: Fatou + Hausdorff-Young
  have hmeas_FH : ∀ n : ℕ, Measurable (fun x : Space 2 => ‖𝓕 (H (1 / ((n : ℝ) + 1))) x‖ₑ ^ r0) := by
    intro n
    have hcont : Continuous (𝓕 (H (1 / ((n : ℝ) + 1)))) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (continuous_inner (𝕜 := ℝ)) (hH_int _ (by positivity))
    exact (continuous_enorm.comp hcont).measurable.pow_const r0
  have hfatou :
      ENNReal.ofReal ((2 : ℝ) ^ (-r0)) * ∫⁻ x : Space 2, ‖Eg x‖ₑ ^ p' ≤
        liminf (fun n : ℕ => ∫⁻ x : Space 2, ‖𝓕 (H (1 / ((n : ℝ) + 1))) x‖ₑ ^ r0) atTop := by
    have hliminf_pt : ∀ x : Space 2,
        liminf (fun n : ℕ => ‖𝓕 (H (1 / ((n : ℝ) + 1))) x‖ₑ ^ r0) atTop =
          ENNReal.ofReal ((2 : ℝ) ^ (-r0)) * ‖Eg x‖ₑ ^ p' := fun x =>
      (htendsto x).liminf_eq
    calc ENNReal.ofReal ((2 : ℝ) ^ (-r0)) * ∫⁻ x : Space 2, ‖Eg x‖ₑ ^ p'
        = ∫⁻ x : Space 2, ENNReal.ofReal ((2 : ℝ) ^ (-r0)) * ‖Eg x‖ₑ ^ p' :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ = ∫⁻ x : Space 2, liminf (fun n : ℕ => ‖𝓕 (H (1 / ((n : ℝ) + 1))) x‖ₑ ^ r0) atTop := by
          refine lintegral_congr fun x => (hliminf_pt x).symm
      _ ≤ liminf (fun n : ℕ => ∫⁻ x : Space 2, ‖𝓕 (H (1 / ((n : ℝ) + 1))) x‖ₑ ^ r0) atTop :=
          MeasureTheory.lintegral_liminf_le hmeas_FH
  have hHY_unif : ∀ n : ℕ,
      ∫⁻ x : Space 2, ‖𝓕 (H (1 / ((n : ℝ) + 1))) x‖ₑ ^ r0 ≤
        ENNReal.ofReal (Chy * (c ^ (-α) * Chls) ^ (r0 - 1)) *
          (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ (p' - 3) := by
    intro n
    have hε : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    calc ∫⁻ x : Space 2, ‖𝓕 (H (1 / ((n : ℝ) + 1))) x‖ₑ ^ r0
        ≤ ENNReal.ofReal Chy * (∫⁻ y : Space 2, ‖H (1 / ((n : ℝ) + 1)) y‖ₑ ^ r') ^ (r0 - 1) :=
          hChy _ (hH_meas _ hε) (hH_int _ hε) (hH_memLp2 _ hε)
      _ ≤ ENNReal.ofReal Chy *
            (ENNReal.ofReal (c ^ (-α) * Chls) *
              (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ (2 / a)) ^ (r0 - 1) := by
          gcongr
          exact hH_Lr' _ hε
      _ = ENNReal.ofReal Chy *
            (ENNReal.ofReal (c ^ (-α) * Chls) ^ (r0 - 1) *
              ((∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ (2 / a)) ^ (r0 - 1)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr0_sub1_pos.le]
      _ = ENNReal.ofReal (Chy * (c ^ (-α) * Chls) ^ (r0 - 1)) *
            (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ (p' - 3) := by
          rw [← mul_assoc, ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hc _) hChls_pos),
            ← ENNReal.ofReal_mul hChy_pos.le, ← ENNReal.rpow_mul, h2a_mul]
  have hmain_pow :
      ∫⁻ x : Space 2, ‖Eg x‖ₑ ^ p' ≤
        ENNReal.ofReal Cpow * (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ (p' - 3) := by
    have hlim_le :
        ENNReal.ofReal ((2 : ℝ) ^ (-r0)) * ∫⁻ x : Space 2, ‖Eg x‖ₑ ^ p' ≤
          ENNReal.ofReal (Chy * (c ^ (-α) * Chls) ^ (r0 - 1)) *
            (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ (p' - 3) :=
      hfatou.trans (Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall hHY_unif))
    have hmul :
        ENNReal.ofReal ((2 : ℝ) ^ r0) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-r0)) * ∫⁻ x : Space 2, ‖Eg x‖ₑ ^ p') ≤
        ENNReal.ofReal ((2 : ℝ) ^ r0) *
          (ENNReal.ofReal (Chy * (c ^ (-α) * Chls) ^ (r0 - 1)) *
            (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ (p' - 3)) := by
      gcongr
    have hcancel : ENNReal.ofReal ((2 : ℝ) ^ r0) * ENNReal.ofReal ((2 : ℝ) ^ (-r0)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    rw [← mul_assoc, hcancel, one_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)] at hmul
    simpa only [Cpow, mul_assoc] using hmul
  calc (∫⁻ x : Space 2, ‖Eg x‖ₑ ^ p') ^ (1 / p')
      ≤ (ENNReal.ofReal Cpow *
          (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ (p' - 3)) ^ (1 / p') :=
        ENNReal.rpow_le_rpow hmain_pow (by positivity)
    _ = ENNReal.ofReal Cpow ^ (1 / p') *
          ((∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ (p' - 3)) ^ (1 / p') :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal C *
          (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ ((p' - 3) / p') := by
        rw [ENNReal.ofReal_rpow_of_pos hCpow_pos, ← ENNReal.rpow_mul]
        congr 2
        ring

end Child2

theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1_H4_R1.H1 :=
  OMA.R_mo_294500_R1_H4_R1_H4_R1_H1_R1.main Child0.result Child1.result Child2.result
