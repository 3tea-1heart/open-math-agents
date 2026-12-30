import OMAStatements.S_mueller_functional_negative_ions

/-
本证明使用所导入的 energy 的实际定义。其两处积分的作用域互相嵌套，
详见 energy.shifted_zero 和 energyEq。化简之后，对任意正整数 n，
电荷为正的单中心势都有迹为 2n 的极小态。最后取 n = Z。
-/
noncomputable section
open OMA.S_mueller_functional_negative_ions MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace MI
abbrev H := Lp ℂ 2 (volume : Measure E3)
abbrev D := Fin 3 → H
def W (f : H) (g : D) : Prop :=
  ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ a : Fin 3,
    (∫ x, f x * (fderiv ℝ φ x (EuclideanSpace.single a 1) : ℂ)) =
    -(∫ x, g a x * (φ x : ℂ))
def T (g : D) : ℝ := ∑ a, ‖g a‖ ^ 2
def V (b : E3) (f : H) : ℝ := ∫ x, ‖f x‖ ^ 2 / dist x b
def Q (z : ℝ) (f : H) (g : D) : ℝ := (1/2 : ℝ) * T g - z * V 0 f
def WC (u : ℕ → H) (f : H) : Prop := ∀ v : H, Tendsto (fun n => ⟪v, u n⟫_ℂ) atTop (𝓝 ⟪v, f⟫_ℂ)
def WF (K : Kernel) (G : Fin 2 → Fin 2 → Fin 3 → E3 → E3 → ℂ) : Prop :=
  (∀ σ τ a, MemLp (fun p : E3 × E3 => G σ τ a p.1 p.2) 2) ∧ IsWeakGradX K G
def GT (G : Fin 2 → Fin 2 → Fin 3 → E3 → E3 → ℂ) : ℝ :=
  ∑ σ, ∑ τ, ∑ a, ∫ p : E3 × E3, ‖G σ τ a p.1 p.2‖ ^ 2
def ker {n : ℕ} (u : Fin n → H) : Kernel :=
  fun σ τ x y => if σ = τ then ∑ i, u i x * conj (u i y) else 0
def gradKer {n : ℕ} (u : Fin n → H) (d : Fin n → D) :=
  fun (σ τ : Fin 2) (a : Fin 3) (x y : E3) =>
    if σ = τ then ∑ i, d i a x * conj (u i y) else 0
def CoulBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (f : H) (g : D), W f g → ∀ b : E3,
  Integrable (fun x => ‖f x‖ ^ 2 / dist x b) ∧ V b f ≤ C * (‖f‖ ^ 2 + T g)
def CoulCompact : Prop := ∀ (u : ℕ → H) (d : ℕ → D) (f : H) (g : D), W f g →
  (∀ n, W (u n) (d n)) → (∃ C : ℝ, ∀ n, ‖u n‖^2 + T (d n) ≤ C) →
  WC u f → Tendsto (fun n => V 0 (u n)) atTop (𝓝 (V 0 f))
def Lower (z l : ℝ) {n : ℕ} (u : Fin n → H) (r : Fin n → ℝ) : Prop :=
  ∀ (f : H) (g : D), W f g → (∑ i, r i * ‖⟪u i, f⟫_ℂ‖ ^ 2) +
    l * ‖f‖ ^ 2 ≤ Q z f g
def Trial : Prop := ∀ z : ℝ, 0 < z → ∀ n : ℕ, ∀ u : Fin n → H,
  ∃ (f : H) (g : D), W f g ∧ ‖f‖ = 1 ∧ (∀ i, ⟪u i, f⟫_ℂ = 0) ∧ Q z f g < 0
def Slices : Prop := ∀ (K : Kernel) (N : ℝ), IsState K N → ∀ G, WF K G → ∀ σ τ,
  ∀ᵐ y : E3, ∃ (f : H) (g : D), W f g ∧
    (∀ᵐ x : E3, f x = K σ τ x y) ∧ ∀ a, ∀ᵐ x : E3, g a x = G σ τ a x y

def Minim : Prop := ∀ (z : ℝ), 0 < z → ∀ n : ℕ, ∀ u : Fin n → H,
  ∃ (f : H) (g : D), W f g ∧ ‖f‖ = 1 ∧ (∀ i, ⟪u i, f⟫_ℂ = 0) ∧ Q z f g < 0 ∧
    ∀ (a : H) (b : D), W a b → (∀ i, ⟪u i, a⟫_ℂ = 0) → Q z f g * ‖a‖ ^ 2 ≤ Q z a b

/- 平移估计。先对光滑紧支撑测试函数用弱导数，再由稠密性得到 L² 范数估计。 -/

namespace trans

variable {φ : E3 → ℂ} {f : H} {g : D}

lemma prod_int (u : H) (hc : Continuous φ) (hk : HasCompactSupport φ) :
    Integrable (fun x => u x * φ x) := by
  have hp : MemLp φ 2 volume := hc.memLp_of_hasCompactSupport hk
  exact (Lp.memLp u).integrable_mul hp

set_option maxHeartbeats 1200000 in
lemma split_pair (u : H) (hc : Continuous φ) (hk : HasCompactSupport φ) :
    (∫ x, u x * φ x) = (∫ x, u x * ((φ x).re : ℂ)) +
      (∫ x, u x * ((φ x).im : ℂ)) * Complex.I := by
  have hi (L : ℂ →L[ℝ] ℝ) : Integrable (fun x => u x * (L (φ x) : ℂ)) :=
    prod_int u (Complex.continuous_ofReal.comp (L.continuous.comp hc))
      (hk.comp_left (g := fun z => (L z : ℂ)) (by simp))
  have hr := hi Complex.reCLM
  have hj := hi Complex.imCLM
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hr hj
  rw [← integral_mul_const, ← integral_add hr (hj.mul_const Complex.I)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [mul_assoc, ← mul_add, Complex.re_add_im]

set_option maxHeartbeats 1200000 in
lemma weak_coord (hw : W f g) (hc : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ)
    (a : Fin 3) :
    (∫ x, f x * fderiv ℝ φ x (EuclideanSpace.single a 1)) = -(∫ x, g a x * φ x) := by
  have hp (L : ℂ →L[ℝ] ℝ) :
      (∫ x, f x * (L (fderiv ℝ φ x (EuclideanSpace.single a 1)) : ℂ)) =
      -(∫ x, g a x * (L (φ x) : ℂ)) := by
    have hd (x : E3) : fderiv ℝ (L ∘ φ) x = L.comp (fderiv ℝ φ x) :=
      (L.hasFDerivAt.comp x ((hc.differentiable one_ne_zero x).hasFDerivAt)).fderiv
    have he := hw (L ∘ φ) (L.contDiff.comp hc) (hk.comp_left (map_zero L)) a
    simp only [hd, ContinuousLinearMap.comp_apply, Function.comp_apply] at he
    exact he
  rw [split_pair f ((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (hk.fderiv_apply ℝ (EuclideanSpace.single a 1)), split_pair (g a) hc.continuous hk]
  have hr := hp Complex.reCLM
  have hi := hp Complex.imCLM
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hr hi
  rw [hr, hi, neg_mul, neg_add]

def shift (u : H) (v : E3) : H :=
  Lp.compMeasurePreserving (· + v) (measurePreserving_add_right volume v) u

lemma shift_ae (u : H) (v : E3) : shift u v =ᵐ[volume] fun x => u (x + v) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume v)

lemma shift_pair (u w : H) (v : E3) (he : ∀ᵐ x, conj (w x) = φ x) :
    ⟪w, shift u (-v)⟫_ℂ = ∫ x, u x * φ (x + v) := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, u (x + -v) * φ x := by
      apply integral_congr_ae
      filter_upwards [shift_ae u (-v), he] with x hx hy
      rw [RCLike.inner_apply, hx, hy]
    _ = _ := by
      rw [← integral_add_right_eq_self (fun x => u (x + -v) * φ x) v]
      simp

set_option maxHeartbeats 1200000 in
lemma direction_bound (hw : W f g) (hc : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ)
    (v : E3) (B : ℝ) (hb : 0 ≤ B)
    (hpair : ∀ a, ‖∫ x, g a x * φ x‖ ≤ ‖g a‖ * B) :
    ‖∫ x, f x * fderiv ℝ φ x v‖ ≤ 3 * ‖v‖ * Real.sqrt (T g) * B := by
  let e := fun a : Fin 3 => EuclideanSpace.single a (1 : ℝ)
  have hv : ∑ a, v a • e a = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, e] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  have hex (x : E3) : f x * fderiv ℝ φ x v =
      ∑ a, (v a : ℂ) * (f x * fderiv ℝ φ x (e a)) := by
    conv_lhs => rw [← hv, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, Complex.real_smul, mul_left_comm]
  have hi (a : Fin 3) : Integrable (fun x => f x * fderiv ℝ φ x (e a)) :=
    prod_int f ((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hk.fderiv_apply ℝ (e a))
  simp_rw [hex]
  rw [integral_finsetSum _ (fun a _ => (hi a).const_mul (v a : ℂ))]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin 3, ‖v‖ * (Real.sqrt (T g) * B) := by
      apply Finset.sum_le_sum
      intro a _
      dsimp only [e]
      rw [integral_const_mul, weak_coord hw hc hk, norm_mul, norm_neg, Complex.norm_real]
      have ha : ‖g a‖ ≤ Real.sqrt (T g) :=
        Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖g i‖ ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ a))
      exact mul_le_mul (PiLp.norm_apply_le v a)
        ((hpair a).trans (mul_le_mul_of_nonneg_right ha hb)) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

set_option maxHeartbeats 1200000 in
lemma pair_deriv (u : H) (hc : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ)
    (v : E3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, u x * φ (x + s • v))
      (∫ x, u x * fderiv ℝ φ (x + t • v) v) t := by
  let d := fun x => fderiv ℝ φ x v
  have hd : Continuous d := (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hkd : HasCompactSupport d := hk.fderiv_apply ℝ v
  obtain ⟨C, hC⟩ := hkd.exists_bound_of_continuous hd
  let J := Set.Icc (t - 1) (t + 1)
  let K := (fun p : E3 × ℝ => p.1 - p.2 • v) '' (tsupport d ×ˢ J)
  have hK : IsCompact K :=
    (hkd.isCompact.prod isCompact_Icc).image (by fun_prop)
  let b := K.indicator (fun _ => C)
  have hb : MemLp b 2 volume :=
    memLp_indicator_const 2 hK.measurableSet C (.inr hK.measure_lt_top.ne)
  have hi (s : ℝ) : Integrable (fun x => u x * φ (x + s • v)) :=
    prod_int u (hc.continuous.comp (continuous_id.add continuous_const))
      (hk.comp_homeomorph (Homeomorph.addRight (s • v)))
  have hJ : J ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s : ℝ => fun x => u x * φ (x + s • v))
    (F' := fun s : ℝ => fun x => u x * d (x + s • v))
    (bound := fun x => ‖u x‖ * b x) hJ
    (Eventually.of_forall fun s => (hi s).aestronglyMeasurable) (hi t)
    ?_ ?_ ((Lp.memLp u).norm.integrable_mul hb) ?_).2
  · exact (Lp.memLp u).aestronglyMeasurable.mul
      (hd.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  · filter_upwards with x
    intro s hs
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    by_cases hx : x ∈ K
    · simpa only [b, Set.indicator_of_mem hx] using hC (x + s • v)
    · have hz : x + s • v ∉ tsupport d := fun hm =>
        hx ⟨(x + s • v, s), ⟨hm, hs⟩, add_sub_cancel_right _ _⟩
      simp only [image_eq_zero_of_notMem_tsupport hz, norm_zero, b,
        Set.indicator_of_notMem hx, le_refl]
  · filter_upwards with x
    intro s _
    have hp : HasDerivAt (fun r : ℝ => x + r • v) v s := by
      simpa using ((hasDerivAt_id' s).smul_const v).const_add x
    exact (((hc.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s hp).const_mul (u x)

set_option maxHeartbeats 1200000 in
lemma smooth_bound (hw : W f g) (w : H) (hc : ContDiff ℝ 1 φ)
    (hk : HasCompactSupport φ) (he : ∀ᵐ x, conj (w x) = φ x) (h : E3) :
    ‖⟪w, shift f h - f⟫_ℂ‖ ≤ 3 * ‖h‖ * Real.sqrt (T g) * ‖w‖ := by
  let F := fun s : ℝ => ∫ x, f x * φ (x + s • (-h))
  let F' := fun s : ℝ => ∫ x, f x * fderiv ℝ φ (x + s • (-h)) (-h)
  have h1 : ⟪w, shift f h⟫_ℂ = F 1 := by
    simpa only [F, one_smul, neg_neg] using shift_pair f w (-h) he
  have h0 : ⟪w, f⟫_ℂ = F 0 := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp only [RCLike.inner_apply, hx, zero_smul, add_zero]
  rw [inner_sub_right, h1, h0]
  refine norm_image_sub_le_of_norm_deriv_le_segment_01' (f := F) (f' := F')
    (fun s _ => (pair_deriv f hc hk (-h) s).hasDerivWithinAt) ?_
  intro s _
  have hp (a : Fin 3) : ‖∫ x, g a x * φ (x + s • (-h))‖ ≤ ‖g a‖ * ‖w‖ := by
    rw [← shift_pair (g a) w (s • (-h)) he, mul_comm]
    refine (norm_inner_le_norm _ _).trans_eq ?_
    rw [shift, Lp.norm_compMeasurePreserving]
  have hD := direction_bound (φ := fun x => φ (x + s • (-h))) hw
    (hc.comp (contDiff_id.add contDiff_const))
    (hk.comp_homeomorph (Homeomorph.addRight (s • (-h)))) (-h) ‖w‖ (norm_nonneg _) hp
  simpa only [fderiv_comp_add_right, norm_neg, F'] using hD

end trans

set_option maxHeartbeats 1200000 in
theorem transBound (f : H) (g : D) (hw : W f g) (h : E3) :
    (∫ x : E3, ‖f (x + h) - f x‖^2) ≤ 9 * ‖h‖^2 * T g := by
  let u := trans.shift f h - f
  let C := 3 * ‖h‖ * Real.sqrt (T g)
  have hclosed : IsClosed {w : H | ‖⟪w, u⟫_ℂ‖ ≤ C * ‖w‖} :=
    isClosed_le (continuous_id.inner continuous_const).norm
      (continuous_const.mul continuous_norm)
  have hbound : ‖⟪u, u⟫_ℂ‖ ≤ C * ‖u‖ := by
    refine closure_minimal ?_ hclosed
      (Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure E3)) (F := ℂ)
        (p := 2) (by norm_num) u)
    rintro w ⟨φ, he, hk, hc⟩
    refine trans.smooth_bound (φ := fun x => conj (φ x)) hw w
      (Complex.conjCLE.contDiff.comp (hc.of_le (by simp)))
      (hk.comp_left (g := conj) (map_zero _)) ?_ h
    filter_upwards [he] with x hx using congrArg conj hx
  have hT : 0 ≤ T g := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC : 0 ≤ C := by unfold C; positivity
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg
    (norm_nonneg _)] at hbound
  have hu : ‖u‖ ≤ C := by nlinarith [sq_nonneg (‖u‖ - C)]
  have hsq : (∫ x : E3, ‖u x‖ ^ 2) = ‖u‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, ← integral_complex_ofReal]
    refine Eq.trans ?_ (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u)
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards with x
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u x)).symm
  calc
    _ = ∫ x, ‖u x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (trans.shift f h) f, trans.shift_ae f h] with x hx hy
      simp only [u, hx, Pi.sub_apply, hy]
    _ = ‖u‖ ^ 2 := hsq
    _ ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    _ = _ := by unfold C; rw [mul_pow, Real.sq_sqrt hT]; ring

/- 对小球内的平移取平均，控制局部质量，并把弱收敛提升为球内的强收敛。 -/

namespace localmass

open Metric

def ν (t : ℝ) : Measure E3 :=
  (volume (ball (0 : E3) t))⁻¹ • volume.restrict (ball (0 : E3) t)

lemma prob {t : ℝ} (hp : 0 < t) : IsProbabilityMeasure (ν t) := by
  constructor
  rw [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (measure_ball_pos _ _ hp).ne' measure_ball_ne_top

def avg (t : ℝ) (f : H) (x : E3) := ∫ h, f (h + x) ∂ν t

lemma shiftMeas (f : H) (μ : Measure E3) [SFinite μ] :
    AEStronglyMeasurable (fun p : E3 × E3 => f (p.1 + p.2)) (μ.prod volume) :=
  (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (quasiMeasurePreserving_add μ volume)

lemma avgMeas (f : H) {t : ℝ} (hp : 0 < t) :
    AEStronglyMeasurable (fun x => ‖avg t f x‖ ^ 2) volume := by
  have := prob hp
  exact (shiftMeas f (ν t)).prod_swap.integral_prod_right'.norm.pow 2

lemma shiftLp (f : H) (x : E3) {t : ℝ} (hp : 0 < t) :
    MemLp (fun h => f (h + x)) 2 (ν t) :=
  (((Lp.memLp f).comp_measurePreserving (measurePreserving_add_right volume x)).restrict
    (ball 0 t)).smul_measure (ENNReal.inv_ne_top.mpr (measure_ball_pos _ _ hp).ne')

lemma jensen {μ : Measure E3} [IsProbabilityMeasure μ] {F : E3 → ℂ} (hf : MemLp F 2 μ) :
    ‖∫ h, F h ∂μ‖ ^ 2 ≤ ∫ h, ‖F h‖ ^ 2 ∂μ := by
  have hv : ConvexOn ℝ Set.univ (fun z : ℂ => ‖z‖ ^ 2) :=
    (convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2
  exact hv.map_integral_le (by fun_prop) isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
    (hf.integrable (by norm_num)) hf.norm.integrable_sq

set_option maxHeartbeats 1200000 in
lemma avgBound (f : H) (x : E3) {t : ℝ} (hp : 0 < t) :
    ‖avg t f x‖ ^ 2 ≤ (volume.real (ball (0 : E3) t))⁻¹ * ‖f‖ ^ 2 := by
  have := prob hp
  refine (jensen (shiftLp f x hp)).trans ?_
  rw [ν, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, measureReal_def]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi := (Lp.memLp f).comp_measurePreserving (measurePreserving_add_right volume x)
  refine (setIntegral_le_integral hi.norm.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)).trans ?_
  change (∫ h, ‖f (h + x)‖ ^ 2) ≤ ‖f‖ ^ 2
  rw [integral_add_right_eq_self (fun y => ‖f y‖ ^ 2) x,
    norm_sq_eq_re_inner (𝕜 := ℂ) f, L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  simp only [← norm_sq_eq_re_inner (𝕜 := ℂ), le_refl]

lemma avgInt (f : H) (b : E3) (r : ℝ) {t : ℝ} (hp : 0 < t) :
    IntegrableOn (fun x => ‖avg t f x‖ ^ 2) (ball b r) := by
  refine Integrable.mono' (integrableOn_const (C :=
    (volume.real (ball (0 : E3) t))⁻¹ * ‖f‖ ^ 2) measure_ball_ne_top) (avgMeas f hp).restrict ?_
  exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact avgBound f x hp

set_option maxHeartbeats 1200000 in
lemma avgLimit (u : ℕ → H) (hc : WC u 0) (x : E3) (t : ℝ) :
    Tendsto (fun n => avg t (u n) x) atTop (𝓝 0) := by
  have h := hc (indicatorConstLp 2 (measurableSet_ball (x := x) (ε := t))
    measure_ball_ne_top (1 : ℂ))
  simp only [L2.inner_indicatorConstLp_one, inner_zero_right] at h
  have he : (fun y => y + x) ⁻¹' ball x t = ball 0 t := by
    ext y
    simp [Metric.mem_ball, dist_eq_norm]
  have hi (f : H) : avg t f x = ((volume (ball (0 : E3) t))⁻¹).toReal • ∫ y in ball x t, f y := by
    rw [avg, ν, integral_smul_measure,
      ← (measurePreserving_add_right volume x).setIntegral_preimage_emb
        (Homeomorph.addRight x).isClosedEmbedding.measurableEmbedding f (ball x t), he]
  simp_rw [hi]
  simpa using h.const_smul ((volume (ball (0 : E3) t))⁻¹).toReal

lemma Tnonneg (g : D) : 0 ≤ T g := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

set_option maxHeartbeats 1200000 in
lemma error (f : H) (g : D)
    (htrans : ∀ h : E3, (∫ x : E3, ‖f (x + h) - f x‖ ^ 2) ≤ 9 * ‖h‖ ^ 2 * T g)
    {t : ℝ} (hp : 0 < t) :
    Integrable (fun x => ∫ h, ‖f (h + x) - f x‖ ^ 2 ∂ν t) ∧
    (∫ x, ∫ h, ‖f (h + x) - f x‖ ^ 2 ∂ν t) ≤ 9 * t ^ 2 * T g := by
  have := prob hp
  let F (h x : E3) := ‖f (h + x) - f x‖ ^ 2
  have hm : AEStronglyMeasurable (Function.uncurry F) ((ν t).prod volume) :=
    ((shiftMeas f (ν t)).sub (Lp.aestronglyMeasurable f).comp_snd).norm.pow 2
  have hb : ∀ᵐ h ∂ν t, (∫ x, F h x) ≤ 9 * t ^ 2 * T g := by
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem measurableSet_ball] with h hh
    have hn : ‖h‖ ≤ t := (mem_ball_zero_iff.mp hh).le
    simp only [F, add_comm h]
    exact (htrans h).trans (mul_le_mul_of_nonneg_right (by gcongr) (Tnonneg g))
  have hi : Integrable (Function.uncurry F) ((ν t).prod volume) := by
    refine (integrable_prod_iff hm).2 ⟨ae_of_all _ fun h => ?_, ?_⟩
    · exact (((Lp.memLp f).comp_measurePreserving (measurePreserving_add_left volume h)).sub
        (Lp.memLp f)).norm.integrable_sq
    · simp only [Function.uncurry_apply_pair, F, Real.norm_of_nonneg (sq_nonneg _)]
      refine (integrable_const (9 * t ^ 2 * T g)).mono' hm.integral_prod_right' ?_
      filter_upwards [hb] with h hh
      rw [Real.norm_of_nonneg (integral_nonneg (fun x => sq_nonneg _))]
      exact hh
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hi]
  have h := integral_mono_ae hi.integral_prod_left (integrable_const _) hb
  rw [integral_const, probReal_univ, one_smul] at h
  exact h

set_option maxHeartbeats 1200000 in
lemma estimate (f : H) (g : D)
    (htrans : ∀ h : E3, (∫ x : E3, ‖f (x + h) - f x‖ ^ 2) ≤ 9 * ‖h‖ ^ 2 * T g)
    (b : E3) (r : ℝ) {t : ℝ} (hp : 0 < t) :
    (∫ x in ball b r, ‖f x‖ ^ 2) ≤
      18 * t ^ 2 * T g + 2 * (∫ x in ball b r, ‖avg t f x‖ ^ 2) := by
  have := prob hp
  obtain ⟨hi, hb⟩ := error f g htrans hp
  let A (x : E3) := ∫ h, ‖f (h + x) - f x‖ ^ 2 ∂ν t
  have hpoint (x : E3) : ‖f x‖ ^ 2 ≤ 2 * A x + 2 * ‖avg t f x‖ ^ 2 := by
    have hs := shiftLp f x hp
    have hj := jensen (hs.sub (memLp_const (f x)))
    simp only [Pi.sub_apply, integral_sub (hs.integrable (by norm_num)) (integrable_const _),
      integral_const, probReal_univ, one_smul] at hj
    change ‖avg t f x - f x‖ ^ 2 ≤ A x at hj
    rw [norm_sub_rev] at hj
    have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add (f x) (avg t f x)) 2
    nlinarith [sq_nonneg (‖f x - avg t f x‖ - ‖avg t f x‖)]
  have ha : Integrable A (volume.restrict (ball b r)) := hi.integrableOn
  have hm := avgInt f b r hp
  unfold IntegrableOn at hm
  refine (integral_mono ((Lp.memLp f).norm.integrable_sq.integrableOn)
    ((ha.const_mul 2).add (hm.const_mul 2)) hpoint).trans ?_
  simp only [Pi.add_apply, integral_add (ha.const_mul 2) (hm.const_mul 2), integral_const_mul]
  have hj : (∫ x in ball b r, A x) ≤ 9 * t ^ 2 * T g :=
    (setIntegral_le_integral hi (ae_of_all _ fun x => integral_nonneg fun _ => sq_nonneg _)).trans hb
  linarith

end localmass

open localmass in
set_option maxHeartbeats 1200000 in
theorem massBound
    (ht : ∀ (f : H) (g : D), W f g → ∀ h : E3,
      (∫ x : E3, ‖f (x + h) - f x‖^2) ≤ 9 * ‖h‖^2 * T g)
    (f : H) (g : D) (hw : W f g) (b : E3) (r t : ℝ) (hr : 0 < r) (hp : 0 < t) :
    (∫ x in Metric.ball b r, ‖f x‖ ^ 2) ≤ 18 * t^2 * T g + 2 * (r / t)^3 * ‖f‖^2 := by
  have hv : volume.real (Metric.ball b r) =
      (r / t)^3 * volume.real (Metric.ball (0 : E3) t) := by
    have h := Measure.addHaar_ball_mul_of_pos volume b (div_pos hr hp) t
    rw [div_mul_cancel₀ r hp.ne'] at h
    rw [measureReal_def, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp [E3, measureReal_def]
  have hpos : 0 < volume.real (Metric.ball (0 : E3) t) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ hp).ne' measure_ball_ne_top
  refine (estimate f g (ht f g hw) b r hp).trans (add_le_add_right ?_ _)
  have hi : (∫ x in Metric.ball b r, ‖avg t f x‖ ^ 2) ≤
      ∫ _ in Metric.ball b r, (volume.real (Metric.ball (0 : E3) t))⁻¹ * ‖f‖ ^ 2 :=
    integral_mono (avgInt f b r hp) (integrableOn_const measure_ball_ne_top)
      (fun x => avgBound f x hp)
  rw [setIntegral_const, smul_eq_mul, hv] at hi
  refine (mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  field_simp

open localmass in
set_option maxHeartbeats 1200000 in
theorem massLimit
    (ht : ∀ (f : H) (g : D), W f g → ∀ h : E3,
      (∫ x : E3, ‖f (x + h) - f x‖^2) ≤ 9 * ‖h‖^2 * T g)
    (u : ℕ → H) (d : ℕ → D) (hw : ∀ n, W (u n) (d n))
    (hb : ∃ C : ℝ, ∀ n, ‖u n‖^2 + T (d n) ≤ C) (hc : WC u 0) (R : ℝ) :
    Tendsto (fun n => ∫ x in Metric.ball (0:E3) R, ‖u n x‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hb
  have hlim (t : ℝ) (hp : 0 < t) :
      Tendsto (fun n => ∫ x in Metric.ball (0 : E3) R, ‖avg t (u n) x‖ ^ 2)
        atTop (𝓝 0) := by
    let B := (volume.real (Metric.ball (0 : E3) t))⁻¹ * C
    have h := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Metric.ball (0 : E3) R)) (f := fun _ => (0 : ℝ))
      (F := fun n x => ‖avg t (u n) x‖ ^ 2) (fun _ => B)
      (fun n => (avgMeas (u n) hp).restrict) (integrableOn_const measure_ball_ne_top)
    simp only [integral_zero] at h
    refine h (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (avgBound _ _ hp).trans (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right (Tnonneg (d n))).trans (hC n)) (by positivity))
    · simpa using (avgLimit u hc x t).norm.pow 2
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hs : Tendsto (fun t : ℝ => 18 * t ^ 2 * C) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => 18 * t ^ 2 * C) 0 := by fun_prop
    exact (show Tendsto (fun t : ℝ => 18 * t ^ 2 * C) (𝓝 0) (𝓝 0) by
      simpa using h.tendsto).mono_left nhdsWithin_le_nhds
  obtain ⟨t, hp, hsmall⟩ := (eventually_mem_nhdsWithin.and
    (hs.eventually (gt_mem_nhds (half_pos hε)))).exists
  filter_upwards [(hlim t hp).eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))] with n hn
  have hT : T (d n) ≤ C := (le_add_of_nonneg_left (sq_nonneg _)).trans (hC n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  refine (estimate (u n) (d n) (ht _ _ (hw n)) 0 R hp).trans_lt ?_
  have hle := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 18 * t ^ 2)
  linarith

/- 用 max(s⁵, dist x b) 截断分母。将 s 减半时，半径 s⁵ 的球内取平均尺度 s³，
两项误差在除以 s⁵ 后都至多为常数乘以 s。 -/

namespace Sing
open Metric
def Mass : Prop := ∀ (f : H) (g : D), W f g → ∀ (b : E3) (r t : ℝ), 0 < r → 0 < t →
    (∫ x in ball b r, ‖f x‖ ^ 2) ≤ 18 * t^2 * T g + 2 * (r / t)^3 * ‖f‖^2
def Local : Prop := ∀ (u : ℕ → H) (d : ℕ → D), (∀ n, W (u n) (d n)) →
    (∃ C : ℝ, ∀ n, ‖u n‖^2 + T (d n) ≤ C) → WC u 0 → ∀ R : ℝ,
    Tendsto (fun n => ∫ x in ball (0:E3) R, ‖u n x‖ ^ 2) atTop (𝓝 0)

set_option maxHeartbeats 1200000 in
lemma tpos (g : D) : 0 ≤ T g := Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma sqInt (f : H) : Integrable (fun x => ‖f x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).mp (Lp.memLp f)
lemma sqEq (f : H) : (∫ x, ‖f x‖ ^ 2) = ‖f‖ ^ 2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f
  rw [MeasureTheory.L2.inner_def] at h
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa only [Complex.ofReal_pow, Complex.coe_algebraMap, RCLike.ofReal_eq_complex_ofReal] using h

set_option maxHeartbeats 1200000 in
lemma fatou {F : E3 → ℝ} {v : ℕ → E3 → ℝ} {L : ℝ}
    (hm : AEStronglyMeasurable F) (hp : ∀ x, 0 ≤ F x)
    (hv : ∀ n, Integrable (v n)) (hn : ∀ n x, 0 ≤ v n x)
    (hb : ∀ n, (∫ x, v n x) ≤ L)
    (hc : ∀ᵐ x, Tendsto (fun n => v n x) atTop (𝓝 (F x))) :
    Integrable F ∧ (∫ x, F x) ≤ L := by
  have h : (∫⁻ x, ENNReal.ofReal (F x)) ≤ ENNReal.ofReal L := by
    calc
      _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (v n x)) atTop := by
        apply lintegral_congr_ae
        filter_upwards [hc] with x hx
        exact (ENNReal.tendsto_ofReal hx).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (v n x)) atTop :=
        lintegral_liminf_le' fun n => (hv n).aemeasurable.ennreal_ofReal
      _ ≤ _ := by
        apply liminf_le_of_frequently_le'
        apply Frequently.of_forall
        intro n
        rw [← ofReal_integral_eq_lintegral_ofReal (hv n) (Eventually.of_forall (hn n))]
        exact ENNReal.ofReal_le_ofReal (hb n)
  have hF : Integrable F :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp)).mpr
      (h.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hF (Eventually.of_forall hp)] at h
  exact ⟨hF, (ENNReal.ofReal_le_ofReal_iff ((integral_nonneg (hn 0)).trans (hb 0))).mp h⟩

def cut (f : H) (b : E3) (s : ℝ) (x : E3) : ℝ := ‖f x‖ ^ 2 / max (s ^ 5) (dist x b)

lemma cp (f : H) (b : E3) (s : ℝ) (x : E3) : 0 ≤ cut f b s x :=
  div_nonneg (sq_nonneg _) (le_max_of_le_right dist_nonneg)

lemma cle (f : H) (b : E3) (s : ℝ) (hs : 0 < s) (x : E3) :
    cut f b s x ≤ ‖f x‖ ^ 2 / s ^ 5 :=
  div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (le_max_left _ _)

lemma ci (f : H) (b : E3) (s : ℝ) (hs : 0 < s) : Integrable (cut f b s) := by
  apply ((sqInt f).div_const (s^5)).mono' _ (Eventually.of_forall fun x => ?_)
  · unfold cut
    exact ((sqInt f).aemeasurable.div (by fun_prop)).aestronglyMeasurable
  rw [Real.norm_of_nonneg (cp f b s x)]
  exact cle f b s hs x

set_option maxHeartbeats 1200000 in
lemma step (hm : Mass) (f : H) (g : D) (hw : W f g) (b : E3) (s : ℝ) (hs : 0 < s) :
    (∫ x, cut f b (s/2) x) + 1280 * (s/2) * (‖f‖^2 + T g) ≤
    (∫ x, cut f b s x) + 1280 * s * (‖f‖^2 + T g) := by
  let a := ball b (s^5)
  have ma : MeasurableSet a := measurableSet_ball
  have hp : 0 < s/2 := by positivity
  have h := integral_mono (ci f b _ hp)
    ((ci f b _ hs).add (((sqInt f).div_const ((s/2)^5)).indicator ma))
    (show cut f b (s/2) ≤ (cut f b s) + a.indicator (fun x => ‖f x‖ ^ 2 / (s/2)^5) from by
      intro x
      rw [Pi.add_apply]
      by_cases hx : x ∈ a
      · rw [Set.indicator_of_mem hx]
        exact (cle f b _ hp x).trans (le_add_of_nonneg_left (cp f b s x))
      · have hx' : s^5 ≤ dist x b := le_of_not_gt hx
        rw [Set.indicator_of_notMem hx, add_zero]
        unfold cut
        rw [max_eq_right hx', max_eq_right (le_trans
          (pow_le_pow_left₀ hp.le (half_le_self hs.le) 5) hx')])
  rw [integral_add' (ci f b _ hs) (((sqInt f).div_const _).indicator ma),
    integral_indicator ma, integral_div] at h
  have hmass := hm f g hw b (s^5) (s^3) (by positivity) (by positivity)
  have hball : (∫ x in a, ‖f x‖ ^ 2) / (s / 2) ^ 5 ≤
      640 * s * (‖f‖ ^ 2 + T g) := by
    apply (div_le_iff₀ (by positivity : 0 < (s / 2) ^ 5)).mpr
    apply hmass.trans
    rw [show s^5 / s^3 = s^2 by field_simp]
    have h₁ := mul_nonneg (pow_nonneg hs.le 6) (tpos g)
    have h₂ := mul_nonneg (pow_nonneg hs.le 6) (sq_nonneg ‖f‖)
    linarith only [h₁, h₂]
  linarith only [h,hball]

set_option maxHeartbeats 1200000 in
lemma trunc (hm : Mass) (f : H) (g : D) (hw : W f g) (b : E3) (s : ℝ) (hs : 0 < s) :
    Integrable (fun x => ‖f x‖^2 / dist x b) ∧
    V b f ≤ (∫ x, cut f b s x) + 1280 * s * (‖f‖^2 + T g) := by
  let a := fun n : ℕ => s * (1/2 : ℝ)^n
  have ap (n : ℕ) : 0 < a n := by unfold a; positivity
  let L := fun t => (∫ x, cut f b t x) + 1280 * t * (‖f‖^2 + T g)
  have le (n : ℕ) : L (a n) ≤ L s := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      rw [show a (n+1) = a n / 2 by simp only [a,pow_succ]; ring]
      exact (step hm f g hw b _ (ap n)).trans ih
  apply fatou (v := fun n => cut f b (a n)) (by exact ((sqInt f).aemeasurable.div (by fun_prop)).aestronglyMeasurable) (by intro x; positivity)
    (fun n => ci f b _ (ap n)) (fun n => cp f b (a n))
  · intro n
    apply le_trans _ (le n)
    have := ap n
    have := tpos g
    exact le_add_of_nonneg_right (by positivity)
  · have hlim : Tendsto (fun n => (a n)^5) atTop (𝓝 0) := by
      simpa [a] using ((tendsto_const_nhds (x := s)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
          (by norm_num : (1:ℝ)/2 < 1))).pow 5
    filter_upwards [Measure.ae_ne (volume : Measure E3) b] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hlim.eventually (gt_mem_nhds (dist_pos.mpr hx))] with n hn
    show ‖f x‖ ^ 2 / dist x b = cut f b (a n) x
    rw [cut, max_eq_right hn.le]

theorem bound (hm : Mass) : CoulBound := by
  refine ⟨1281, by norm_num, fun f g hw b => ?_⟩
  obtain ⟨hi, hle⟩ := trunc hm f g hw b 1 one_pos
  refine ⟨hi, hle.trans ?_⟩
  have h := integral_mono (ci f b _ one_pos) (sqInt f)
    (fun x => by simpa using cle f b _ one_pos x)
  rw [sqEq] at h
  linarith only [h,tpos g]

/- 截断误差与远处的尾项一致趋零，因而库仑势的二次型在梯度有界时弱连续。 -/

set_option maxHeartbeats 1200000 in
lemma keyEst (hm : Mass) (f : H) (g : D) (hw : W f g) (C : ℝ)
    (hb : ‖f‖^2 + T g ≤ C) (s : ℝ) (hs : 0 < s) :
    V 0 f ≤ (∫ x in ball (0:E3) (1/s), ‖f x‖^2) / s^5 + 1281 * s * C := by
  let a := ball (0:E3) (1/s)
  have ma : MeasurableSet a := measurableSet_ball
  have h := integral_mono (ci f 0 _ hs)
    ((((sqInt f).div_const (s^5)).indicator ma).add ((sqInt f).mul_const s))
    (show cut f 0 s ≤ a.indicator (fun x => ‖f x‖^2 / s^5) + (fun x => ‖f x‖^2 * s) from by
      intro x
      rw [Pi.add_apply]
      by_cases hx : x ∈ a
      · rw [Set.indicator_of_mem hx]
        exact (cle f 0 _ hs x).trans (le_add_of_nonneg_right (by positivity))
      · have hx' : 1 / s ≤ dist x 0 := le_of_not_gt hx
        rw [Set.indicator_of_notMem hx, zero_add]
        calc
          _ ≤ ‖f x‖ ^ 2 / (1 / s) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (hx'.trans (le_max_right _ _))
          _ = _ := by rw [one_div, div_inv_eq_mul])
  rw [integral_add' (((sqInt f).div_const _).indicator ma) ((sqInt f).mul_const s),
    integral_indicator ma, integral_div, integral_mul_const, sqEq] at h
  apply (trunc hm f g hw 0 s hs).2.trans
  change _ ≤ (∫ x in a, ‖f x‖^2) / s^5 + _
  linarith only [h, mul_le_mul_of_nonneg_left hb hs.le, mul_nonneg hs.le (tpos g)]

set_option maxHeartbeats 1200000 in
lemma vanish (hm : Mass) (hl : Local) (u : ℕ → H) (d : ℕ → D) (hw : ∀ n, W (u n) (d n))
    (hb : ∃ C : ℝ, ∀ n, ‖u n‖^2 + T (d n) ≤ C) (hc : WC u 0) :
    Tendsto (fun n => V 0 (u n)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (integral_nonneg fun x => by positivity), ?_⟩
  intro ε hε
  obtain ⟨C, hC⟩ := hb
  have hn : 0 ≤ C := le_trans (add_nonneg (sq_nonneg _) (tpos _)) (hC 0)
  let s := ε / (1281 * C + 1)
  have hs : 0 < s := by unfold s; positivity
  have he : 0 / s^5 + 1281 * s * C < ε := by
    have : s * (1281*C+1) = ε := div_mul_cancel₀ _ (by positivity)
    rw [zero_div]
    linarith only [this,hs]
  have hlim := ((hl u d hw ⟨C,hC⟩ hc (1/s)).div_const (s^5)).add_const (1281*s*C)
  filter_upwards [hlim.eventually (gt_mem_nhds he)] with n hn'
  exact (keyEst hm _ _ (hw n) C (hC n) s hs).trans_lt hn'

def weight (f : H) (x : E3) : ℂ := f x / (Real.sqrt (dist x 0) : ℂ)

lemma weighted (f : H) (x : E3) : ‖weight f x‖^2 = ‖f x‖^2 / dist x 0 := by
  rw [weight, norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt dist_nonneg]

lemma liftH (hb : CoulBound) (f : H) {g : D} (hw : W f g) :
    ∃ a : H, ∀ᵐ x, a x = weight f x := by
  obtain ⟨C, hp, hC⟩ := hb
  have hi : MemLp (weight f) 2 := by
    apply (memLp_two_iff_integrable_sq_norm (by unfold weight; exact ((Lp.memLp f).aemeasurable.div (by fun_prop)).aestronglyMeasurable)).mpr
    simp_rw [weighted]
    exact (hC f g hw 0).1
  exact ⟨hi.toLp _, hi.coeFn_toLp⟩

lemma normLift {a f : H} (ha : ∀ᵐ x, a x = weight f x) : ‖a‖^2 = V 0 f := by
  rw [← sqEq, V]
  apply integral_congr_ae
  filter_upwards [ha] with x hx
  rw [hx, weighted]

lemma tsub (b g : D) : T (b - g) ≤ 2 * (T b + T g) := by
  suffices T (b + g) + T (b - g) = 2 * (T b + T g) by linarith only [this,tpos (b+g)]
  unfold T
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => parallelogram_law_with_norm ℂ (b i) (g i)

set_option maxHeartbeats 1200000 in
theorem compact (hm : Mass) (hl : Local)
    (subW : ∀ {a f : H} {b g : D}, W a b → W f g → W (a - f) (b - g)) : CoulCompact := by
  intro u d f g hw hu hb hc
  obtain ⟨a,ha⟩ := liftH (bound hm) f hw
  choose v hv using fun n => liftH (bound hm) _ (hu n)
  have he (n) : ‖v n - a‖ ^ 2 = V 0 (u n - f) := by
    apply normLift
    filter_upwards [Lp.coeFn_sub (v n) a, hv n, ha, Lp.coeFn_sub (u n) f] with x hx h₁ h₂ h₃
    simp only [hx, Pi.sub_apply, h₁, h₂, weight, h₃, sub_div]
  have hc' : WC (fun n => u n - f) 0 := by
    intro b
    simpa only [inner_sub_right, inner_zero_right, sub_self] using
      (hc b).sub (tendsto_const_nhds (x := ⟪b, f⟫_ℂ))
  have hb' : ∃ C : ℝ, ∀ n, ‖u n - f‖^2 + T (d n - g) ≤ C := by
    obtain ⟨C,hC⟩ := hb
    refine ⟨2 * (C + ‖f‖^2 + T g), fun n => ?_⟩
    linarith only [hC n, tsub (d n) g, parallelogram_law_with_norm ℂ (u n) f,
      sq_nonneg ‖u n + f‖]
  have hvv := vanish hm hl (fun n => u n - f) (fun n => d n - g)
    (fun n => subW (hu n) hw) hb' hc'
  have hlim : Tendsto v atTop (𝓝 a) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp_rw [← he] at hvv
    simpa [Real.sqrt_sq (norm_nonneg _)] using hvv.sqrt
  simpa only [normLift ha, fun n => normLift (hv n)] using hlim.norm.pow 2
end Sing

/- 远离原点的试探函数。在任意有限个正交约束下，仍能使单轨道能量严格为负。 -/

namespace trial

structure Test where
  fn : E3 → ℂ
  smooth : ContDiff ℝ 1 fn
  compact : HasCompactSupport fn
  away : (0 : E3) ∉ tsupport fn

namespace Test
variable (f g : Test)

def dx (a : Fin 3) (x : E3) := fderiv ℝ f.fn x (EuclideanSpace.single a 1)
def weight (x : E3) := ‖f.fn x‖ ^ 2 / ‖x‖
def kin := ∑ a, ∫ x, ‖f.dx a x‖ ^ 2
def pot := ∫ x, f.weight x
def form (z : ℝ) := (1/2 : ℝ) * f.kin - z * f.pot

lemma dx_cont (a : Fin 3) : Continuous (f.dx a) :=
  (f.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma dx_mem (a : Fin 3) : MemLp (f.dx a) 2 :=
  (f.dx_cont a).memLp_of_hasCompactSupport (f.compact.fderiv_apply ℝ _)

lemma weight_cont : Continuous f.weight := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x = 0
  · subst x
    apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp f.away] with y hy
    simp [weight, hy]
  · exact (f.smooth.continuous.norm.pow 2).continuousAt.div
      continuous_norm.continuousAt (norm_ne_zero_iff.mpr hx)

lemma weight_int : Integrable f.weight := by
  apply f.weight_cont.integrable_of_hasCompactSupport
  apply f.compact.mono
  intro x hx
  exact fun h => hx (by simp [weight, h])

def vec : H := (f.smooth.continuous.memLp_of_hasCompactSupport f.compact).toLp f.fn
def grad : D := fun a => (f.dx_mem a).toLp (f.dx a)

lemma vec_ae : ⇑f.vec =ᵐ[volume] f.fn := MemLp.coeFn_toLp _
lemma grad_ae (a : Fin 3) : ⇑(f.grad a) =ᵐ[volume] f.dx a := MemLp.coeFn_toLp _

set_option maxHeartbeats 1200000 in
lemma weak : W f.vec f.grad := by
  intro φ hφ hc a
  let v : E3 := EuclideanSpace.single a 1
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := volume) (f := φ) (g := f.fn) (v := v)
    (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).smul f.smooth.continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.smul_left f.compact))
    ((hφ.continuous.smul (f.dx_cont a)).integrable_of_hasCompactSupport
      (HasCompactSupport.smul_right hc))
    ((hφ.continuous.smul f.smooth.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.smul_right hc))
    (fun x _ => hφ.differentiable one_ne_zero x) (fun x _ => f.smooth.differentiable one_ne_zero x)
  have h' := congrArg Neg.neg h
  rw [neg_neg] at h'
  refine Eq.trans ?_ (h'.symm.trans (congrArg Neg.neg ?_))
  · apply integral_congr_ae
    filter_upwards [f.vec_ae] with x hx
    rw [hx, Complex.real_smul, mul_comm]
  · apply integral_congr_ae
    filter_upwards [f.grad_ae a] with x hx
    rw [hx, Complex.real_smul, mul_comm]
    rfl

lemma q_eq (z : ℝ) : Q z f.vec f.grad = f.form z := by
  have ht : T f.grad = f.kin := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
    apply integral_congr_ae
    filter_upwards [f.grad_ae a] with x hx
    rw [inner_self_eq_norm_sq, hx]
  have hv : V 0 f.vec = f.pot := by
    apply integral_congr_ae
    filter_upwards [f.vec_ae] with x hx
    simp [weight, hx]
  rw [Q, ht, hv, form]

def scale (c : ℂ) : Test where
  fn := c • f.fn
  smooth := f.smooth.const_smul c
  compact := f.compact.comp_left (g := fun v => c • v) (smul_zero c)
  away := fun h => f.away (tsupport_smul_subset_right (fun _ => c) f.fn h)

def plus : Test where
  fn := f.fn + g.fn
  smooth := f.smooth.add g.smooth
  compact := f.compact.add g.compact
  away := fun h => (tsupport_add f.fn g.fn h).elim f.away g.away

lemma vec_scale (c : ℂ) : (f.scale c).vec = c • f.vec := rfl
lemma vec_plus : (f.plus g).vec = f.vec + g.vec := rfl

set_option maxHeartbeats 1200000 in
lemma form_scale (z : ℝ) (c : ℂ) : (f.scale c).form z = ‖c‖^2 * f.form z := by
  have ht : (f.scale c).kin = ‖c‖^2 * f.kin := by
    unfold kin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [dx, scale, fderiv_const_smul_field, Pi.smul_apply,
        smul_apply, norm_smul, mul_pow]
  have hv : (f.scale c).pot = ‖c‖^2 * f.pot := by
    unfold pot
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [weight, scale, Pi.smul_apply, norm_smul, mul_pow, mul_div_assoc]
  rw [form, ht, hv, form]
  ring

set_option maxHeartbeats 1200000 in
lemma form_plus (z : ℝ) (h : Disjoint (tsupport f.fn) (tsupport g.fn)) :
    (f.plus g).form z = f.form z + g.form z := by
  have hd (x : E3) : x ∉ tsupport f.fn ∨ x ∉ tsupport g.fn :=
    or_iff_not_imp_left.mpr fun hx => Set.disjoint_left.mp h (not_not.mp hx)
  have ht : (f.plus g).kin = f.kin + g.kin := by
    unfold kin
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_add (f.dx_mem a).norm.integrable_sq (g.dx_mem a).norm.integrable_sq]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [dx, plus, fderiv_add (f.smooth.differentiable one_ne_zero x)
      (g.smooth.differentiable one_ne_zero x), add_apply]
    rcases hd x with hx | hx <;> simp [fderiv_of_notMem_tsupport ℝ hx]
  have hv : (f.plus g).pot = f.pot + g.pot := by
    unfold pot
    rw [← integral_add f.weight_int g.weight_int]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    rcases hd x with hx | hx <;> simp [weight, plus, image_eq_zero_of_notMem_tsupport hx]
  rw [form, ht, hv, form, form]
  ring

def dilate {R : ℝ} (hR : 0 < R) : Test where
  fn x := f.fn (R⁻¹ • x)
  smooth := f.smooth.comp (contDiff_const_smul _)
  compact := f.compact.comp_smul (inv_ne_zero hR.ne')
  away := by
    intro h
    have hx : R⁻¹ • (0 : E3) ∈ tsupport f.fn :=
      tsupport_comp_subset_preimage (f := fun x => R⁻¹ • x) f.fn
        (by fun_prop) h
    exact f.away (by simpa using hx)

set_option maxHeartbeats 1200000 in
lemma form_dilate {R : ℝ} (hR : 0 < R) (z : ℝ) :
    (f.dilate hR).form z = (R⁻¹ ^ 2 * R ^ Module.finrank ℝ E3) *
      ((1/2 : ℝ) * f.kin - R * (z * f.pot)) := by
  have ht : (f.dilate hR).kin = R⁻¹ ^ 2 * (R ^ Module.finrank ℝ E3 * f.kin) := by
    unfold kin
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have he := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E3)
      (fun x => ‖f.dx a x‖ ^ 2) hR.le
    rw [smul_eq_mul] at he
    rw [← he, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [dx, dilate, fderiv_comp_smul, smul_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hR), mul_pow]
  have hv : (f.dilate hR).pot = R⁻¹ * (R ^ Module.finrank ℝ E3 * f.pot) := by
    have he := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E3) f.weight hR.le
    rw [smul_eq_mul] at he
    unfold pot
    rw [← he, ← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [weight, dilate, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    rw [div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ (inv_ne_zero hR.ne')]
  rw [form, ht, hv]
  field_simp

set_option maxHeartbeats 1200000 in
lemma bump : ∃ f : Test, 0 < f.pot ∧ ∀ x ∈ tsupport f.fn, 1 ≤ ‖x‖ := by
  let c : E3 := EuclideanSpace.single 0 3
  have hc : ‖c‖ = 3 := by norm_num [c]
  let b : ContDiffBump c := ⟨1, 2, by norm_num, by norm_num⟩
  let w : E3 → ℂ := Complex.ofReal ∘ b
  have hw : ∀ x ∈ tsupport w, 1 ≤ ‖x‖ := by
    intro x hx
    have hm := tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero b hx
    rw [b.tsupport_eq, Metric.mem_closedBall] at hm
    have h : ‖c‖ ≤ ‖x‖ + 2 :=
      norm_le_norm_add_const_of_dist_le (by rw [dist_comm]; exact hm)
    linarith
  let f : Test := ⟨w, Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left Complex.ofReal_zero,
    fun h => by have h0 := hw 0 h; norm_num at h0⟩
  refine ⟨f, ?_, hw⟩
  apply integral_pos_of_integrable_nonneg_nonzero (x := c) f.weight_cont f.weight_int
  · exact fun x => div_nonneg (sq_nonneg _) (norm_nonneg _)
  · have hb : b c = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    norm_num [weight, f, w, hb, hc]

set_option maxHeartbeats 1200000 in
lemma outside {z : ℝ} (hz : 0 < z) (B : ℝ) :
    ∃ f : Test, f.form z < 0 ∧ ∀ x ∈ tsupport f.fn, B < ‖x‖ := by
  obtain ⟨f, hp, hf⟩ := bump
  obtain ⟨R, hr⟩ := exists_gt (max (max B 0) ((1/2 * f.kin) / (z * f.pot)))
  obtain ⟨h, hq⟩ := max_lt_iff.mp hr
  obtain ⟨hB, hR⟩ := max_lt_iff.mp h
  refine ⟨f.dilate hR, ?_, ?_⟩
  · rw [form_dilate]
    exact mul_neg_of_pos_of_neg (by positivity)
      (sub_neg.mpr ((div_lt_iff₀ (mul_pos hz hp)).mp hq))
  · intro x hx
    have he := hf (R⁻¹ • x) (tsupport_comp_subset_preimage
      (f := fun y => R⁻¹ • y) f.fn (by fun_prop) hx)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
      ← div_eq_inv_mul, le_div_iff₀ hR, one_mul] at he
    exact hB.trans_le he

-- 每一步用支撑分离的两个试探函数消去一个正交条件。
set_option maxHeartbeats 1200000 in
lemma orth {z : ℝ} (hz : 0 < z) (n : ℕ) (u : Fin n → H) (B : ℝ) :
    ∃ f : Test, f.form z < 0 ∧ (∀ x ∈ tsupport f.fn, B < ‖x‖) ∧
      ∀ i, ⟪u i, f.vec⟫_ℂ = 0 := by
  induction n generalizing B with
  | zero =>
    obtain ⟨f, hf, hs⟩ := outside hz B
    exact ⟨f, hf, hs, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨f, hf, hs, hu⟩ := ih (fun i => u i.succ) B
    obtain ⟨C, hC, hc⟩ := f.compact.isBounded.subset_ball_lt B 0
    obtain ⟨g, hg, ht, hv⟩ := ih (fun i => u i.succ) C
    by_cases h : ⟪u 0, g.vec⟫_ℂ = 0
    · refine ⟨g, hg, fun x hx => hC.trans (ht x hx), ?_⟩
      exact Fin.cases h hv
    let c := -⟪u 0, f.vec⟫_ℂ / ⟪u 0, g.vec⟫_ℂ
    have hsub : tsupport (g.scale c).fn ⊆ tsupport g.fn :=
      tsupport_smul_subset_right (fun _ => c) g.fn
    have hd : Disjoint (tsupport f.fn) (tsupport (g.scale c).fn) := by
      refine Set.disjoint_left.mpr fun x hx hy => ?_
      have hx' : ‖x‖ < C := by simpa [Metric.mem_ball] using hc hx
      exact (ht x (hsub hy)).asymm hx'
    refine ⟨f.plus (g.scale c), ?_, ?_, ?_⟩
    · rw [form_plus _ _ _ hd, form_scale]
      exact add_neg_of_neg_of_nonpos hf (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hg.le)
    · intro x hx
      rcases tsupport_add f.fn (g.scale c).fn hx with h₁ | h₂
      · exact hs x h₁
      · exact hC.trans (ht x (hsub h₂))
    · intro i
      rw [vec_plus, vec_scale, inner_add_right, inner_smul_right]
      cases i using Fin.cases with
      | zero => simp [c, h]
      | succ i => simp [hu i, hv i]

lemma vec_ne {z : ℝ} (hf : f.form z < 0) : f.vec ≠ 0 := by
  intro h
  rw [← f.q_eq, h, Q] at hf
  have hv : V 0 0 = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (integral_zero E3 ℝ)
    filter_upwards [Lp.coeFn_zero (μ := (volume : Measure E3)) (p := 2) (E := ℂ)] with x hx
    rw [hx]
    simp
  rw [hv, mul_zero, sub_zero] at hf
  exact hf.not_ge (by unfold T; positivity)

end Test
end trial

theorem trial : Trial := by
  intro z hz n u
  obtain ⟨f, hf, _, hu⟩ := trial.Test.orth hz n u 0
  have hn := norm_pos_iff.mpr (f.vec_ne hf)
  let c : ℂ := ↑‖f.vec‖⁻¹
  have hc : ‖c‖ = ‖f.vec‖⁻¹ := by simp [c]
  refine ⟨(f.scale c).vec, (f.scale c).grad, (f.scale c).weak, ?_, ?_, ?_⟩
  · rw [f.vec_scale, norm_smul, hc, inv_mul_cancel₀ hn.ne']
  · intro i
    rw [f.vec_scale, inner_smul_right, hu, mul_zero]
  · rw [trial.Test.q_eq, trial.Test.form_scale, hc]
    exact mul_neg_of_pos_of_neg (by positivity) hf

/- 在正交补上用直接法求单轨道极小值。负能量排除弱极限为零的情形。 -/

namespace mini

set_option maxHeartbeats 1200000 in
lemma extract (x : ℕ → H) (R : ℝ) (hx : ∀ k, ‖x k‖ ≤ R) :
    ∃ f : H, ‖f‖ ≤ R ∧ ∃ p : ℕ → ℕ, StrictMono p ∧ WC (x ∘ p) f := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let e := InnerProductSpace.toDual ℂ H
  let y : ℕ → WeakDual ℂ H := fun k => (e (x k)).toWeakDual
  have hy : ∀ k, (y k).toStrongDual ∈ Metric.closedBall 0 R := by
    intro k
    change e (x k) ∈ Metric.closedBall 0 R
    simpa only [Metric.mem_closedBall, dist_zero_right, e.norm_map] using hx k
  obtain ⟨b, hb, p, hp, h⟩ :=
    WeakDual.isSeqCompact_closedBall ℂ H 0 R (x := y) hy
  refine ⟨e.symm b.toStrongDual, ?_, p, hp, ?_⟩
  · change b.toStrongDual ∈ Metric.closedBall 0 R at hb
    simpa only [e.symm.norm_map, Metric.mem_closedBall, dist_zero_right] using hb
  intro v
  have hv : Tendsto (fun k => ⟪x (p k), v⟫_ℂ) atTop (𝓝 (b.toStrongDual v)) :=
    ((WeakDual.eval_continuous v).tendsto b).comp h
  rw [← InnerProductSpace.toDual_symm_apply] at hv
  simpa only [Function.comp_def, inner_conj_symm] using
    (Complex.continuous_conj.tendsto _).comp hv

set_option maxHeartbeats 1200000 in
lemma extractD (d : ℕ → D) (R : ℝ) (hd : ∀ k, T (d k) ≤ R) (s : Finset (Fin 3)) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ g : D, ∀ i ∈ s, WC (fun k => d (p k) i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, 0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨p, hp, g, hg⟩ := ih
    have h : ∀ k, ‖d (p k) i‖ ≤ √R := by
      intro k
      apply Real.le_sqrt_of_sq_le
      exact (Finset.single_le_sum (f := fun j => ‖d (p k) j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (hd (p k))
    obtain ⟨a, _, q, hq, ha⟩ := extract _ _ h
    refine ⟨p ∘ q, hp.comp hq, Function.update g i a, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [Function.update_self]
      exact ha
    · rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      exact fun v => (hg j hj v).comp hq.tendsto_atTop

set_option maxHeartbeats 1200000 in
lemma test_limit {x : ℕ → H} {f : H} (hx : WC x f)
    {φ : E3 → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Tendsto (fun k => ∫ t, x k t * (φ t : ℂ)) atTop (𝓝 (∫ t, f t * (φ t : ℂ))) := by
  have hm : MemLp (fun t => (φ t : ℂ)) 2 volume :=
    (Complex.continuous_ofReal.comp hφ).memLp_of_hasCompactSupport
      (hs.comp_left Complex.ofReal_zero)
  have he (a : H) : ⟪hm.toLp _, a⟫_ℂ = ∫ t, a t * (φ t : ℂ) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with t ht
    simp only [ht, RCLike.inner_apply, Complex.conj_ofReal]
  simpa only [he] using hx (hm.toLp _)

lemma closed {x : ℕ → H} {d : ℕ → D} {f : H} {g : D}
    (hw : ∀ k, W (x k) (d k)) (hx : WC x f) (hd : ∀ i, WC (fun k => d k i) (g i)) :
    W f g := by
  intro φ hφ hs i
  let v := EuclideanSpace.single i (1 : ℝ)
  have h₁ := test_limit hx ((hφ.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := v))) (hs.fderiv_apply ℝ v)
  have h₂ := (test_limit (hd i) hφ.continuous hs).neg
  exact tendsto_nhds_unique h₁ (h₂.congr (fun k => (hw k φ hφ hs i).symm))

lemma W_scale {f : H} {g : D} (h : W f g) (c : ℂ) : W (c • f) (c • g) := by
  have he (a : H) (b : E3 → ℂ) :
      (∫ t, (c • a : H) t * b t) = c * ∫ t, a t * b t := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c a] with t ht
    simp only [ht, Pi.smul_apply, smul_eq_mul, mul_assoc]
  intro φ hφ hs i
  rw [Pi.smul_apply, he, he, h φ hφ hs i, mul_neg]

lemma T_scale (g : D) (c : ℂ) : T (c • g) = ‖c‖ ^ 2 * T g := by
  simp only [T, Pi.smul_apply, norm_smul, mul_pow, Finset.mul_sum]

lemma Q_scale (z : ℝ) (f : H) (g : D) (c : ℂ) :
    Q z (c • f) (c • g) = ‖c‖ ^ 2 * Q z f g := by
  have he : V 0 (c • f) = ‖c‖ ^ 2 * V 0 f := by
    unfold V
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with t ht
    simp only [ht, Pi.smul_apply, norm_smul, mul_pow, mul_div_assoc]
  rw [Q, Q, he, T_scale]
  ring

lemma V_zero : V 0 (0 : H) = 0 := by
  unfold V
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure E3))] with t ht
  rw [ht]
  simp

set_option maxHeartbeats 1200000 in
lemma kinetic_bound (hc : CoulCompact) (z : ℝ) :
    ∃ R : ℝ, ∀ (f : H) (g : D), W f g → ‖f‖ = 1 → Q z f g ≤ 0 → T g ≤ R := by
  by_contra! h
  choose x d hw hx hq hd using fun k : ℕ => h (k + 1)
  let c (k : ℕ) : ℂ := ((√(T (d k)) : ℝ) : ℂ)⁻¹
  have ht (k : ℕ) : 1 ≤ T (d k) := by linarith [hd k, Nat.cast_nonneg (α := ℝ) k]
  have hn (k : ℕ) : ‖c k‖ = (√(T (d k)))⁻¹ := by
    rw [show c k = (↑(√(T (d k))) : ℂ)⁻¹ from rfl, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  let y (k : ℕ) := c k • x k
  let e (k : ℕ) := c k • d k
  have hy (k : ℕ) : ‖y k‖ = (√(T (d k)))⁻¹ := by
    unfold y
    rw [norm_smul, hx, hn, mul_one]
  have he (k : ℕ) : T (e k) = 1 := by
    have hpos : 0 < T (d k) := zero_lt_one.trans_le (ht k)
    unfold e
    rw [T_scale, hn, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hy0 : Tendsto y atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [hy]
    have htd : Tendsto (fun k => T (d k)) atTop atTop :=
      tendsto_atTop_mono (fun k => by linarith [hd k]) tendsto_natCast_atTop_atTop
    exact (Real.tendsto_sqrt_atTop.comp htd).inv_tendsto_atTop
  have hw0 : W 0 0 := by simpa using W_scale (hw 0) 0
  have hb : ∀ k, ‖y k‖ ^ 2 + T (e k) ≤ 2 := by
    intro k
    have hk : 1 ≤ √(T (d k)) := Real.one_le_sqrt.mpr (ht k)
    have hk' : ‖y k‖ ≤ 1 := by rw [hy]; exact inv_le_one_of_one_le₀ hk
    rw [he]
    nlinarith [norm_nonneg (y k)]
  have hv := hc y e 0 0 hw0 (fun k => W_scale (hw k) _) ⟨2, hb⟩
    (fun v => tendsto_const_nhds.inner hy0)
  rw [V_zero] at hv
  have hl : (1/2 : ℝ) ≤ z * 0 := by
    apply ge_of_tendsto' (hv.const_mul z)
    intro k
    have hle : Q z (y k) (e k) ≤ 0 := by
      unfold y e
      rw [Q_scale]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hq k)
    rw [Q, he, mul_one] at hle
    exact sub_nonpos.mp hle
  linarith

lemma T_nonneg (g : D) : 0 ≤ T g := Finset.sum_nonneg fun _ _ => sq_nonneg _

set_option maxHeartbeats 1200000 in
lemma lower_limit {d : ℕ → D} {g : D} {r : ℝ} (hd : ∀ i, WC (fun k => d k i) (g i))
    (ht : Tendsto (fun k => T (d k)) atTop (𝓝 r)) : T g ≤ r := by
  let L (i : Fin 3) (k : ℕ) := 2 * (⟪g i, d k i⟫_ℂ).re - ‖g i‖ ^ 2
  have hL (i : Fin 3) : Tendsto (L i) atTop (𝓝 (‖g i‖ ^ 2)) := by
    have hh : Tendsto (fun k => (⟪g i, d k i⟫_ℂ).re) atTop (𝓝 (‖g i‖ ^ 2)) := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      exact (Complex.continuous_re.tendsto _).comp (hd i (g i))
    convert (hh.const_mul 2).sub_const (‖g i‖ ^ 2) using 2
    ring
  apply le_of_tendsto_of_tendsto' (tendsto_finsetSum Finset.univ (fun i _ => hL i)) ht
  intro k
  apply Finset.sum_le_sum
  intro i _
  have h := sq_nonneg ‖g i - d k i‖
  rw [norm_sub_sq (𝕜 := ℂ)] at h
  change 0 ≤ ‖g i‖ ^ 2 - 2 * (⟪g i, d k i⟫_ℂ).re + ‖d k i‖ ^ 2 at h
  unfold L
  linarith

def levels (z : ℝ) {n : ℕ} (u : Fin n → H) : Set ℝ :=
  {r | ∃ (a : H) (b : D), W a b ∧ ‖a‖ = 1 ∧ (∀ i, ⟪u i, a⟫_ℂ = 0) ∧
    Q z a b ≤ 0 ∧ Q z a b = r}

variable {z : ℝ} {n : ℕ} {u : Fin n → H}

set_option maxHeartbeats 1200000 in
lemma rayleigh (hb : BddBelow (levels z u)) (hneg : sInf (levels z u) < 0)
    (a : H) (b : D) (hw : W a b) (ho : ∀ i, ⟪u i, a⟫_ℂ = 0) :
    sInf (levels z u) * ‖a‖ ^ 2 ≤ Q z a b := by
  by_cases hq : 0 ≤ Q z a b
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg _)).trans hq
  have ha : a ≠ 0 := by
    rintro rfl
    rw [Q, V_zero, mul_zero, sub_zero] at hq
    exact hq (mul_nonneg (by norm_num) (T_nonneg b))
  let c : ℂ := (‖a‖ : ℂ)⁻¹
  have hc : ‖c‖ = ‖a‖⁻¹ := by
    unfold c
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hm : Q z (c • a) (c • b) ∈ levels z u := by
    refine ⟨_, _, W_scale hw c, ?_, ?_, ?_, rfl⟩
    · rw [norm_smul, hc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
    · intro i
      rw [inner_smul_right, ho, mul_zero]
    · rw [Q_scale]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_ge hq)
  have h := csInf_le hb hm
  rw [Q_scale, hc, inv_pow, ← div_eq_inv_mul] at h
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr ha) _)).mp h

set_option maxHeartbeats 1200000 in
lemma limit_exists (hc : CoulCompact) (hs : (levels z u).Nonempty)
    (hb : BddBelow (levels z u)) {R : ℝ}
    (hR : ∀ (f : H) (g : D), W f g → ‖f‖ = 1 → Q z f g ≤ 0 → T g ≤ R) :
    ∃ (f : H) (g : D), W f g ∧ ‖f‖ ≤ 1 ∧ (∀ i, ⟪u i, f⟫_ℂ = 0) ∧
      Q z f g ≤ sInf (levels z u) := by
  obtain ⟨r, _, hr, hm⟩ := exists_seq_tendsto_sInf hs hb
  unfold levels at hm
  simp only [Set.mem_ofPred_eq] at hm
  choose x d hw hx ho hq he using hm
  have hd (k : ℕ) := hR _ _ (hw k) (hx k) (hq k)
  obtain ⟨f, hf, p, hp, hp'⟩ := extract x 1 (fun k => (hx k).le)
  obtain ⟨q, hq', g, hg⟩ := extractD (d ∘ p) R (fun k => hd (p k)) Finset.univ
  let m := p ∘ q
  have hxf : WC (x ∘ m) f := fun v => (hp' v).comp hq'.tendsto_atTop
  have hdg : ∀ i, WC (fun k => (d ∘ m) k i) (g i) := fun i => hg i (Finset.mem_univ i)
  have hfg : W f g := closed (fun k => hw (m k)) hxf hdg
  refine ⟨f, g, hfg, hf, ?_, ?_⟩
  · intro i
    exact tendsto_nhds_unique (hxf (u i))
      (tendsto_const_nhds.congr fun k => (ho (m k) i).symm)
  have hv := hc (x ∘ m) (d ∘ m) f g hfg (fun k => hw (m k)) ⟨1 + R, by
    intro k
    simp only [Function.comp_apply, hx, one_pow]
    exact add_le_add le_rfl (hd _)⟩ hxf
  have ht : Tendsto (fun k => T ((d ∘ m) k)) atTop
      (𝓝 (2 * (sInf (levels z u) + z * V 0 f))) := by
    apply (((hr.comp (hp.comp hq').tendsto_atTop).add (hv.const_mul z)).const_mul 2).congr
    intro k
    change 2 * (r (m k) + z * V 0 (x (m k))) = T (d (m k))
    rw [← he, Q]
    ring
  rw [Q]
  linarith [lower_limit hdg ht]

end mini

set_option maxHeartbeats 1200000 in
theorem minim (hb : CoulBound) (hc : CoulCompact) (ht : Trial) : Minim := by
  intro z hz n u
  obtain ⟨x, d, hw, hx, ho, hq⟩ := ht z hz n u
  have hm : Q z x d ∈ mini.levels z u := ⟨x, d, hw, hx, ho, hq.le, rfl⟩
  obtain ⟨R, hR⟩ := mini.kinetic_bound hc z
  obtain ⟨C, hC, hV⟩ := hb
  have hbd : BddBelow (mini.levels z u) := by
    refine ⟨-(z * (C * (1 + R))), ?_⟩
    rintro _ ⟨a, b, hab, ha, _, hle, rfl⟩
    have hv := (hV a b hab 0).2
    rw [ha, one_pow] at hv
    have hv' := hv.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hR a b hab ha hle)) hC.le)
    rw [Q]
    linarith [mul_le_mul_of_nonneg_left hv' hz.le, mini.T_nonneg b]
  have hn := (csInf_le hbd hm).trans_lt hq
  obtain ⟨f, g, hfg, hf, hu, hle⟩ := mini.limit_exists hc ⟨_, hm⟩ hbd hR
  have hmin := mini.rayleigh hbd hn
  have hsq : 1 ≤ ‖f‖ ^ 2 := by
    by_contra! h
    have hlt := mul_lt_mul_of_neg_left h hn
    rw [mul_one] at hlt
    exact hlt.not_ge ((hmin f g hfg hu).trans hle)
  have hnorm : ‖f‖ = 1 := le_antisymm hf (le_of_sq_le_sq (by simpa only [one_pow] using hsq) (norm_nonneg _))
  refine ⟨f, g, hfg, hnorm, hu, hle.trans_lt hn, ?_⟩
  intro a b hab hao
  exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans (hmin a b hab hao)

/- 逐次取正交极小元，分离二次型中的投影分量，保留余空间的能量下界。 -/

namespace eigen

variable {a f : H} {b g : D}

set_option maxHeartbeats 1200000 in
lemma test_add (a f : H) {ψ : E3 → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ) :
    (∫ x, (a + f : H) x * (ψ x : ℂ)) =
      (∫ x, a x * (ψ x : ℂ)) + ∫ x, f x * (ψ x : ℂ) := by
  have hm : MemLp (Complex.ofReal ∘ ψ) 2 (volume : Measure E3) :=
    (Complex.continuous_ofReal.comp hψ).memLp_of_hasCompactSupport (hs.comp_left rfl)
  have hi (u : H) : Integrable (fun x => u x * (ψ x : ℂ)) := (Lp.memLp u).integrable_mul hm
  rw [← integral_add (hi a) (hi f)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add a f] with x hx
  simp only [hx, Pi.add_apply, add_mul]

lemma w_add (ha : W a b) (hf : W f g) : W (a + f) (b + g) := by
  intro φ hφ hs i
  let v : E3 := EuclideanSpace.single i 1
  have hc : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [test_add a f hc (hs.fderiv_apply ℝ v), Pi.add_apply,
    test_add (b i) (g i) hφ.continuous hs, ha φ hφ hs i, hf φ hφ hs i, neg_add]

lemma test_smul (c : ℂ) (f : H) (ψ : E3 → ℝ) :
    (∫ x, (c • f : H) x * (ψ x : ℂ)) = c * ∫ x, f x * (ψ x : ℂ) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c f] with x hx
  simp only [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]

lemma w_smul (hf : W f g) (c : ℂ) : W (c • f) (c • g) := by
  intro φ hφ hs i
  rw [test_smul c f (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)),
    Pi.smul_apply, test_smul c (g i) φ, hf φ hφ hs i, mul_neg]

lemma q_smul (z : ℝ) (c : ℂ) (f : H) (g : D) :
    Q z (c • f) (c • g) = ‖c‖ ^ 2 * Q z f g := by
  have hv : V 0 (c • f) = ‖c‖ ^ 2 * V 0 f := by
    unfold V
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with x hx
    simp only [hx, Pi.smul_apply, norm_smul, mul_pow, mul_div_assoc]
  unfold Q T
  simp only [hv, Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum]
  ring

set_option maxHeartbeats 1200000 in
lemma q_par (hb : CoulBound) (z : ℝ) (ha : W a b) (hf : W f g) :
    Q z (a + f) (b + g) + Q z (a - f) (b - g) = 2 * (Q z a b + Q z f g) := by
  have ht : T (b + g) + T (b - g) = 2 * (T b + T g) := by
    unfold T
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => parallelogram_law_with_norm ℂ (b i) (g i)
  have hv : V 0 (a + f) + V 0 (a - f) = 2 * (V 0 a + V 0 f) := by
    obtain ⟨_, _, h⟩ := hb
    have hm : W (a - f) (b - g) := by
      simpa only [neg_one_smul, sub_eq_add_neg] using w_add ha (w_smul hf (-1))
    unfold V
    rw [← integral_add (h _ _ (w_add ha hf) 0).1 (h _ _ hm 0).1,
      ← integral_add (h _ _ ha 0).1 (h _ _ hf 0).1, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add a f, Lp.coeFn_sub a f] with x hx hy
    simp only [hx, hy, Pi.add_apply, Pi.sub_apply, ← add_div,
      parallelogram_law_with_norm ℂ (a x) (f x), mul_div_assoc]
  unfold Q
  linarith only [ht, congrArg (z * ·) hv]

-- 非负性与中点等式迫使函数取常值。
set_option maxHeartbeats 1200000 in
lemma affine_le (P : ℂ → ℝ) (hp : ∀ c, 0 ≤ P c)
    (h : ∀ c d, P (c + d) + P (c - d) = 2 * P c) (c : ℂ) : P c ≤ P 0 := by
  by_contra! hlt
  have hstep (n : ℕ) : ∃ d, P d + n * (P c - P 0) ≤ P 0 := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨d, hd⟩ := ih
      have he := h d (c - d)
      rw [add_sub_cancel] at he
      refine ⟨d - (c - d), ?_⟩
      rw [Nat.cast_succ]
      linarith only [he, hd, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hlt.le)]
  obtain ⟨n, hn⟩ := exists_nat_gt (P 0 / (P c - P 0))
  obtain ⟨d, hd⟩ := hstep n
  linarith only [hd, hp d, (div_lt_iff₀ (sub_pos.mpr hlt)).mp hn]

variable {m : ℕ} {v : Fin m → H} {z : ℝ}

set_option maxHeartbeats 1200000 in
lemma project (hb : CoulBound) (hf : W f g) (hn : ‖f‖ = 1)
    (ho : ∀ i, ⟪v i, f⟫_ℂ = 0)
    (hmin : ∀ (x : H) (y : D), W x y → (∀ i, ⟪v i, x⟫_ℂ = 0) →
      Q z f g * ‖x‖ ^ 2 ≤ Q z x y)
    (ha : W a b) (hao : ∀ i, ⟪v i, a⟫_ℂ = 0) (c : ℂ) :
    Q z (a - c • f) (b - c • g) - Q z f g * ‖a - c • f‖ ^ 2 ≤
      Q z a b - Q z f g * ‖a‖ ^ 2 := by
  let P (t : ℂ) := Q z (a + t • f) (b + t • g) - Q z f g * ‖a + t • f‖ ^ 2
  have hp (t : ℂ) : 0 ≤ P t := by
    apply sub_nonneg.mpr
    apply hmin _ _ (w_add ha (w_smul hf t))
    intro i
    rw [inner_add_right, inner_smul_right, hao, ho, mul_zero, add_zero]
  have h (t s : ℂ) : P (t + s) + P (t - s) = 2 * P t := by
    have he : Q z (s • f) (s • g) = Q z f g * ‖s • f‖ ^ 2 := by
      rw [q_smul, norm_smul, hn, mul_one, mul_comm]
    unfold P
    rw [add_smul, add_smul, sub_smul, sub_smul, ← add_assoc a, ← add_assoc b,
      ← add_sub_assoc a, ← add_sub_assoc b]
    linarith only [he, q_par hb z (w_add ha (w_smul hf t)) (w_smul hf s),
      congrArg (Q z f g * ·) (parallelogram_law_with_norm ℂ (a + t • f) (s • f))]
  simpa only [P, neg_smul, zero_smul, add_zero, sub_eq_add_neg] using affine_le P hp h (-c)

-- 在已有约束 v 的正交补内递归，并保留实现余项下界 l 的单位向量。
set_option maxHeartbeats 1200000 in
lemma build (hb : CoulBound) (hm : Minim) (hz : 0 < z) (n : ℕ) (v : Fin m → H) :
    ∃ (u : Fin n → H) (d : Fin n → D) (r : Fin n → ℝ) (l : ℝ),
      Orthonormal ℂ u ∧ (∀ i, W (u i) (d i)) ∧ (∀ i, r i ≤ 0) ∧
      (∀ i, Q z (u i) (d i) = r i + l) ∧ (∀ i j, ⟪v j, u i⟫_ℂ = 0) ∧
      (∃ (x : H) (y : D), W x y ∧ ‖x‖ = 1 ∧ (∀ i, ⟪v i, x⟫_ℂ = 0) ∧ Q z x y = l) ∧
      ∀ (a : H) (b : D), W a b → (∀ i, ⟪v i, a⟫_ℂ = 0) →
        (∑ i, r i * ‖⟪u i, a⟫_ℂ‖ ^ 2) + l * ‖a‖ ^ 2 ≤ Q z a b := by
  induction n generalizing m with
  | zero =>
    obtain ⟨x, y, hx, hn, ho, _, hmin⟩ := hm z hz m v
    refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, Q z x y, Orthonormal.of_isEmpty _,
      (fun i => i.elim0), (fun i => i.elim0), (fun i => i.elim0), (fun i => i.elim0),
      ⟨x, y, hx, hn, ho, rfl⟩, ?_⟩
    intro a b ha hao
    simpa using hmin a b ha hao
  | succ n ih =>
    obtain ⟨f, g, hf, hn, ho, _, hmin⟩ := hm z hz m v
    let w : Fin (m+1) → H := Fin.cons f v
    obtain ⟨u, d, r, l, hu, hd, hr, he, huo, ⟨x, y, hx, hxn, hxo, hq⟩, hl⟩ := ih w
    have hfu (i) : ⟪f, u i⟫_ℂ = 0 := by simpa [w] using huo i 0
    have hxv (i) : ⟪v i, x⟫_ℂ = 0 := by simpa [w] using hxo i.succ
    refine ⟨Fin.cons f u, Fin.cons g d, Fin.cons (Q z f g - l) r, l,
      (orthonormal_vecCons_iff (v := f) (vs := u) (𝕜 := ℂ)).mpr ⟨hn, hfu, hu⟩,
      ?_, ?_, ?_, ?_, ⟨x, y, hx, hxn, hxv, hq⟩, ?_⟩
    · intro i
      cases i using Fin.cases
      · exact hf
      · exact hd _
    · intro i
      cases i using Fin.cases
      · have hle := hmin x y hx hxv
        rw [hxn, one_pow, mul_one, hq] at hle
        exact sub_nonpos.mpr hle
      · exact hr _
    · intro i
      cases i using Fin.cases
      · exact (sub_add_cancel _ _).symm
      · exact he _
    · intro i j
      cases i using Fin.cases with
      | zero => exact ho j
      | succ i => simpa [w] using huo i j.succ
    intro a b ha hao
    let c := ⟪f, a⟫_ℂ
    have hw : W (a - c • f) (b - c • g) := by
      simpa only [neg_smul, sub_eq_add_neg] using w_add ha (w_smul hf (-c))
    have horth : ⟪f, a - c • f⟫_ℂ = 0 := by
      simp [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn, c]
    have hrem (i) : ⟪w i, a - c • f⟫_ℂ = 0 := by
      cases i using Fin.cases
      · exact horth
      · simp [w, inner_sub_right, inner_smul_right, hao, ho]
    have hnorm : ‖a‖ ^ 2 = ‖c‖ ^ 2 + ‖a - c • f‖ ^ 2 := by
      have hperp : ⟪c • f, a - c • f⟫_ℂ = 0 := by rw [inner_smul_left, horth, mul_zero]
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp
      simpa only [add_sub_cancel, norm_smul, hn, mul_one, sq] using h
    have hcoeff (i) : ⟪u i, a - c • f⟫_ℂ = ⟪u i, a⟫_ℂ := by
      rw [inner_sub_right, inner_smul_right, inner_eq_zero_symm.mp (hfu i), mul_zero, sub_zero]
    have hlow := hl _ _ hw hrem
    simp only [hcoeff] at hlow
    have hproj := project hb hf hn ho hmin ha hao c
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hnorm] at hproj ⊢
    linarith only [hlow, hproj]

end eigen

theorem eigen (hb : CoulBound) (hm : Minim) (z : ℝ) (hz : 0 < z) (n : ℕ) :
    ∃ (u : Fin n → H) (d : Fin n → D) (r : Fin n → ℝ) (l : ℝ),
      Orthonormal ℂ u ∧ (∀ i, W (u i) (d i)) ∧ (∀ i, r i ≤ 0) ∧
      (∀ i, Q z (u i) (d i) = r i + l) ∧ Lower z l u r := by
  obtain ⟨u, d, r, l, hu, hd, hr, he, _, _, hl⟩ :=
    eigen.build hb hm hz n (Fin.elim0 : Fin 0 → H)
  exact ⟨u, d, r, l, hu, hd, hr, he, fun a b ha => hl a b ha (fun i => i.elim0)⟩

/- 对核的第二个空间变量切片。用可数稠密测试集使例外零测集与测试函数无关。 -/

namespace slice

structure Cc where
  val : E3 → ℝ
  cont : Continuous val
  supp : HasCompactSupport val

structure Test extends Cc where
  diff : ContDiff ℝ 1 val

def Test.der (φ : Test) (a : Fin 3) : Cc where
  val x := fderiv ℝ φ.val x (EuclideanSpace.single a 1)
  cont := (φ.diff.continuous_fderiv one_ne_zero).clm_apply continuous_const
  supp := φ.supp.fderiv_apply ℝ _

lemma Cc.mem (φ : Cc) : MemLp (fun x => (φ.val x : ℂ)) 2 :=
  (φ.cont.memLp_of_hasCompactSupport φ.supp).ofReal

def Cc.vec (φ : Cc) : H := φ.mem.toLp _

lemma Cc.inner_eq (φ : Cc) {f : H} {u : E3 → ℂ} (hf : ∀ᵐ x, f x = u x) :
    ⟪φ.vec, f⟫_ℂ = ∫ x, u x * (φ.val x : ℂ) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [φ.mem.coeFn_toLp, hf] with x hx hfx
  change φ.vec x = (φ.val x : ℂ) at hx
  rw [RCLike.inner_apply, hx, hfx, Complex.conj_ofReal]

def rect (φ ψ : Cc) (p : E3 × E3) : ℝ := φ.val p.1 * ψ.val p.2

lemma rect_supp (φ ψ : Cc) : HasCompactSupport (rect φ ψ) := by
  apply HasCompactSupport.intro (φ.supp.prod ψ.supp)
  intro p hp
  by_cases hx : p.1 ∈ tsupport φ.val
  · have hy : p.2 ∉ tsupport ψ.val := fun hy => hp ⟨hx, hy⟩
    simp [rect, image_eq_zero_of_notMem_tsupport hy]
  · simp [rect, image_eq_zero_of_notMem_tsupport hx]

lemma rect_der (φ ψ : Test) (a : Fin 3) (p : E3 × E3) :
    fderiv ℝ (rect φ.toCc ψ.toCc) p (dirX a) = rect (φ.der a) ψ.toCc p := by
  have hx := (φ.diff.differentiable one_ne_zero p.1).hasFDerivAt.comp p hasFDerivAt_fst
  have hy := (ψ.diff.differentiable one_ne_zero p.2).hasFDerivAt.comp p hasFDerivAt_snd
  rw [show fderiv ℝ (rect φ.toCc ψ.toCc) p = _ from (hx.mul hy).fderiv]
  simp [dirX, rect, Test.der, mul_comm]

variable {u : E3 → E3 → ℂ}

lemma local_pair (hu : MemLp (fun p : E3 × E3 => u p.1 p.2) 2) (φ : Cc) :
    LocallyIntegrable (fun y => ∫ x, u x y * (φ.val x : ℂ)) volume := by
  rw [locallyIntegrable_iff]
  intro s hs
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hs.measure_lt_top.ne
  rw [Measure.volume_eq_prod] at hu
  have h := hu.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := s)))
  exact (h.integrable_mul (φ.mem.comp_fst (volume.restrict s))).integral_prod_right

set_option maxHeartbeats 1200000 in
lemma rect_integral (hu : MemLp (fun p : E3 × E3 => u p.1 p.2) 2) (φ ψ : Cc) :
    (∫ p : E3 × E3, u p.1 p.2 * (rect φ ψ p : ℂ)) =
      ∫ y, ψ.val y • ∫ x, u x y * (φ.val x : ℂ) := by
  have hc : Continuous (rect φ ψ) :=
    (φ.cont.comp continuous_fst).mul (ψ.cont.comp continuous_snd)
  have hm : MemLp (fun p => (rect φ ψ p : ℂ)) 2 :=
    (hc.memLp_of_hasCompactSupport (rect_supp φ ψ)).ofReal
  have hi : Integrable (fun p : E3 × E3 => u p.1 p.2 * (rect φ ψ p : ℂ)) :=
    hu.integrable_mul hm
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [rect, Complex.ofReal_mul, Complex.real_smul]
  ac_rfl

variable {K : Kernel} {G : Fin 2 → Fin 2 → Fin 3 → E3 → E3 → ℂ}
  {N : ℝ} (hK : IsState K N) (hG : WF K G) (σ τ : Fin 2) (a : Fin 3)

include hK hG in
set_option maxHeartbeats 1200000 in
lemma fixed_test (φ : Test) :
    ∀ᵐ y : E3, (∫ x, K σ τ x y * ((φ.der a).val x : ℂ)) =
      -(∫ x, G σ τ a x y * (φ.val x : ℂ)) := by
  apply ae_eq_of_integral_contDiff_smul_eq (local_pair (hK.1 σ τ) (φ.der a))
    (local_pair (hG.1 σ τ a) φ.toCc).neg
  intro ψ hψ hs
  let t : Test := ⟨⟨ψ, hψ.continuous, hs⟩, hψ.of_le (by simp)⟩
  have hc : ContDiff ℝ 1 (rect φ.toCc t.toCc) :=
    (φ.diff.comp contDiff_fst).mul (t.diff.comp contDiff_snd)
  have hw := hG.2 _ hc (rect_supp _ _) σ τ a
  simp_rw [rect_der φ t a] at hw
  rw [rect_integral (hK.1 σ τ), rect_integral (hG.1 σ τ a)] at hw
  simp only [Pi.neg_apply, smul_neg, integral_neg]
  exact hw

def graph (a : Fin 3) (φ : Test) : H × H := ((φ.der a).vec, φ.toCc.vec)

include hK hG in
set_option maxHeartbeats 1200000 in
lemma all_tests :
    ∀ᵐ y : E3, ∀ (f g : H), (∀ᵐ x, f x = K σ τ x y) →
      (∀ᵐ x, g x = G σ τ a x y) → ∀ φ : Test,
      ⟪(graph a φ).1, f⟫_ℂ = -⟪(graph a φ).2, g⟫_ℂ := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have : SecondCountableTopology H :=
    Lp.SecondCountableTopology (E := ℂ) (p := 2) (μ := (volume : Measure E3))
  obtain ⟨s, hs, hcount, hdense⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (Set.range (graph a))).exists_countable_dense_subset
  have he : ∀ᵐ y : E3, ∀ p ∈ s, ∀ (f g : H), (∀ᵐ x, f x = K σ τ x y) →
      (∀ᵐ x, g x = G σ τ a x y) → ⟪p.1, f⟫_ℂ = -⟪p.2, g⟫_ℂ := by
    apply (ae_ball_iff hcount).mpr
    intro p hp
    obtain ⟨φ, rfl⟩ := hs hp
    filter_upwards [fixed_test hK hG σ τ a φ] with y hy
    intro f g hf hg
    rw [graph, Cc.inner_eq _ hf, Cc.inner_eq _ hg]
    exact hy
  filter_upwards [he] with y hy
  intro f g hf hg φ
  have h : Set.EqOn (fun p : H × H => ⟪p.1, f⟫_ℂ) (fun p => -⟪p.2, g⟫_ℂ) s :=
    fun p hp => hy p hp f g hf hg
  exact h.closure (continuous_fst.inner continuous_const)
    (continuous_snd.inner continuous_const).neg (hdense (Set.mem_range_self φ))

lemma sections (hu : MemLp (fun p : E3 × E3 => u p.1 p.2) 2) :
    ∀ᵐ y : E3, MemLp (fun x => u x y) 2 := by
  rw [Measure.volume_eq_prod] at hu
  filter_upwards [hu.1.prodMk_right, hu.norm.integrable_sq.prod_left_ae] with y hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

end slice

set_option maxHeartbeats 1200000 in
theorem slices : Slices := by
  intro K N hK G hG σ τ
  filter_upwards [slice.sections (hK.1 σ τ),
    ae_all_iff.mpr (fun a => slice.sections (hG.1 σ τ a)),
    ae_all_iff.mpr (slice.all_tests hK hG σ τ)] with y hf hg hw
  refine ⟨hf.toLp _, fun a => (hg a).toLp _, ?_, hf.coeFn_toLp, fun a => (hg a).coeFn_toLp⟩
  intro φ hc hs a
  let t : slice.Test := ⟨⟨φ, hc.continuous, hs⟩, hc⟩
  have h := hw a _ _ hf.coeFn_toLp (hg a).coeFn_toLp t
  rw [slice.graph, slice.Cc.inner_eq _ (ae_eq_refl _), slice.Cc.inner_eq _ (ae_eq_refl _)] at h
  exact h

/- 上游 energy 的积分作用域使交换项成为内层被积函数中的常数。
迹为正时该常数非零，内层被积函数不可积，所以其 Bochner 积分为零。 -/

namespace energy

lemma sq_int {u : E3 × E3 → ℂ} (hu : MemLp u 2) :
    Integrable (fun p => ‖u p‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm hu.1).mp hu

lemma slice_norm (f : H) {u : E3 → ℂ} (hu : ∀ᵐ x, f x = u x) :
    ‖f‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  refine integral_congr_ae (hu.mono fun x hx => ?_)
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (f x)).trans (congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)

set_option maxHeartbeats 1200000 in
lemma weighted (hs : Slices) (hb : CoulBound) {K : Kernel} {N : ℝ}
    (hK : IsState K N) (σ τ : Fin 2) (b : E3 → E3) (h : Measurable b) :
    Integrable (fun p : E3 × E3 => ‖K σ τ p.1 p.2‖ ^ 2 / dist p.1 (b p.2)) := by
  obtain ⟨G, hG⟩ := hK.2.2.2.2
  obtain ⟨C, _, hC⟩ := hb
  have hk := sq_int (hK.1 σ τ)
  have hm : AEStronglyMeasurable
      (fun p : E3 × E3 => ‖K σ τ p.1 p.2‖ ^ 2 / dist p.1 (b p.2)) (volume.prod volume) :=
    (hk.aemeasurable.div (measurable_fst.dist (h.comp measurable_snd)).aemeasurable).aestronglyMeasurable
  have hy : ∀ᵐ y : E3,
      Integrable (fun x => ‖K σ τ x y‖ ^ 2 / dist x (b y)) ∧
      (∫ x, ‖K σ τ x y‖ ^ 2 / dist x (b y)) ≤ C *
        ((∫ x, ‖K σ τ x y‖ ^ 2) + ∑ a, ∫ x, ‖G σ τ a x y‖ ^ 2) := by
    filter_upwards [hs K N hK G hG σ τ] with y hy
    obtain ⟨f, g, hw, hf, hg⟩ := hy
    have he : (fun x => ‖f x‖ ^ 2 / dist x (b y)) =ᵐ[volume]
        (fun x => ‖K σ τ x y‖ ^ 2 / dist x (b y)) :=
      hf.mono fun x hx => by simp only [hx]
    obtain ⟨hi, hl⟩ := hC f g hw (b y)
    refine ⟨hi.congr he, ?_⟩
    unfold V T at hl
    simp only [integral_congr_ae he, slice_norm f hf, fun a => slice_norm (g a) (hg a)] at hl
    exact hl
  have hg : Integrable (fun y => ∑ a, ∫ x, ‖G σ τ a x y‖ ^ 2) :=
    integrable_finsetSum _ fun a _ => (sq_int (hG.1 σ τ a)).integral_prod_right
  refine (integrable_prod_iff' hm).2 ⟨hy.mono fun _ h' => h'.1, ?_⟩
  refine ((hk.integral_prod_right.add hg).const_mul C).mono_nonneg
    hm.norm.prod_swap.integral_prod_right' (ae_of_all _ fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
  filter_upwards [hy] with y hy'
  simp only [Pi.add_apply, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) dist_nonneg)]
  exact hy'.2

set_option maxHeartbeats 1200000 in
lemma exchange_pos {K : Kernel} {N : ℝ} (hn : 0 < N) (hK : IsState K N)
    (hi : ∀ σ τ, Integrable (fun p : E3 × E3 => ‖K σ τ p.1 p.2‖ ^ 2 / dist p.1 p.2)) :
    0 < ∑ σ, ∑ τ, ∫ p : E3 × E3, ‖K σ τ p.1 p.2‖ ^ 2 / dist p.1 p.2 := by
  have hd : ∀ᵐ p : E3 × E3, p.1 ≠ p.2 := by
    rw [Measure.volume_eq_prod]
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
    exact ae_of_all _ fun x => (Measure.ae_ne volume x).mono fun _ h => h.symm
  have hnn : ∀ σ τ, 0 ≤ ∫ p : E3 × E3, ‖K σ τ p.1 p.2‖ ^ 2 / dist p.1 p.2 :=
    fun _ _ => integral_nonneg fun _ => div_nonneg (sq_nonneg _) dist_nonneg
  have hs := fun σ => Finset.sum_nonneg (s := Finset.univ) (fun τ _ => hnn σ τ)
  refine lt_of_le_of_ne (Finset.sum_nonneg fun σ _ => hs σ) ?_
  intro he
  apply hn.ne'
  rw [← hK.2.2.2.1, trace]
  refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ _ => ?_
  have hσ := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hs i)).mp he.symm σ (Finset.mem_univ _)
  have hτ := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn σ i)).mp hσ τ (Finset.mem_univ _)
  have hz := (integral_eq_zero_iff_of_nonneg
    (fun _ => div_nonneg (sq_nonneg _) dist_nonneg) (hi σ τ)).mp hτ
  apply integral_eq_zero_of_ae
  filter_upwards [hd, hz] with p hp hz'
  exact (div_eq_zero_iff.mp hz').resolve_right (dist_ne_zero.mpr hp)

set_option maxHeartbeats 1200000 in
lemma shifted_zero {ρ : E3 → ℝ} (hρ : Integrable ρ) {c : ℝ} (hc : 0 < c) :
    (∫ p : E3 × E3, ρ p.1 * ρ p.2 / dist p.1 p.2 - c) = 0 := by
  apply integral_undef
  intro hi
  obtain ⟨x, hx⟩ := hi.prod_right_ae.exists
  have hconst : Integrable (fun _ : E3 => c) := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball x 1), integrableOn_union]
    refine ⟨integrableOn_const measure_ball_ne_top, ?_⟩
    refine (((hρ.const_mul (ρ x)).norm.add hx.norm).restrict).mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hd : 1 ≤ dist x y := by
      rw [dist_comm]
      exact le_of_not_gt hy
    let a := ρ x * ρ y / dist x y
    calc
      ‖c‖ = ‖a - (a - c)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖a‖ + ‖a - c‖ := norm_sub_le _ _
      _ ≤ ‖ρ x * ρ y‖ + ‖a - c‖ := by
        apply add_le_add_left
        unfold a
        rw [norm_div, Real.norm_of_nonneg dist_nonneg]
        exact div_le_self (norm_nonneg _) hd
  exact (not_isFiniteMeasure_iff.mpr (measure_univ_of_isAddLeftInvariant (volume : Measure E3)))
    ((integrable_const_iff_isFiniteMeasure hc.ne').mp hconst)

set_option maxHeartbeats 1200000 in
lemma density_integral (K : Kernel)
    (hi : ∀ σ τ, Integrable (fun p : E3 × E3 => ‖K σ τ p.1 p.2‖ ^ 2 / dist p.1 0)) :
    (∫ x, density K x / dist x 0) =
      ∑ σ, ∑ τ, ∫ p : E3 × E3, ‖K σ τ p.1 p.2‖ ^ 2 / dist p.1 0 := by
  simp only [density, Finset.sum_div, ← integral_div]
  rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ fun τ _ =>
    (hi σ τ).integral_prod_left)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ (fun τ _ => (hi σ τ).integral_prod_left)]
  exact Finset.sum_congr rfl fun τ _ => (integral_prod _ (hi σ τ)).symm

end energy

set_option maxHeartbeats 1200000 in
theorem energyEq (hs : Slices) (hb : CoulBound) (z : ℝ) (K : Kernel) (N : ℝ) (hn : 0 < N) (hK : IsState K N) :
    (∀ σ τ, Integrable (fun p : E3 × E3 => ‖K σ τ p.1 p.2‖ ^ 2 / dist p.1 0)) ∧
    energy (atomPotential z) K = kinetic K - z * (∑ σ, ∑ τ, ∫ p : E3 × E3, ‖K σ τ p.1 p.2‖ ^ 2 / dist p.1 0) ∧
    energy (atomPotential z) K = kinetic K - z * (∫ x : E3, density K x / dist x 0) := by
  have hi := fun σ τ => energy.weighted hs hb hK σ τ (fun _ => 0) measurable_const
  have he := energy.exchange_pos hn hK (fun σ τ => energy.weighted hs hb hK σ τ id measurable_id)
  have hρ : Integrable (density K) := integrable_finsetSum _ fun σ _ =>
    integrable_finsetSum _ fun τ _ => (energy.sq_int (hK.1 σ τ)).integral_prod_left
  refine ⟨hi, ?_⟩
  rw [← energy.density_integral K hi, and_self]
  unfold energy
  simp only [energy.shifted_zero hρ (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) he), mul_zero, add_zero]
  rw [← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp [atomPotential, coulomb, div_mul_eq_mul_div, mul_div_assoc]

/- 逐切片积分单轨道下界，再由算子收缩性控制每个轨道的占据数。 -/

namespace lower

lemma mass (f : H) {k : E3 → ℂ} (hf : ∀ᵐ x, f x = k x) :
    ‖f‖ ^ 2 = ∫ x, ‖k x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← integral_complex_ofReal]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm.trans ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  rw [hx, Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K (k x)

def proj (K : Kernel) (σ τ : Fin 2) (v : H) (y : E3) : ℝ :=
  ‖∫ x, K τ σ y x * v x‖ ^ 2

lemma contraction {K : Kernel} {N : ℝ} (hK : IsState K N) (σ : Fin 2) (v : H)
    (hv : ‖v‖ = 1) : ∑ τ, ∫ y, proj K σ τ v y ≤ 1 := by
  let f : Fin 2 → E3 → ℂ := fun t x => if t = σ then v x else 0
  have hf (t) : MemLp (f t) 2 := by
    by_cases h : t = σ
    · simpa [f, h] using Lp.memLp v
    · simp [f, h]
  have hm : (∫ x, ‖v x‖ ^ 2) = 1 := by
    rw [← mass v (k := v) (Eventually.of_forall fun _ => rfl), hv, one_pow]
  have h := (hK.2.2.1 f hf).2
  fin_cases σ <;> simpa [apply, f, proj, hm] using h

set_option maxHeartbeats 1200000 in
lemma integrate {n : ℕ} (r : Fin n → ℝ) (l z : ℝ)
    (p : Fin n → E3 → ℝ) (m b : E3 × E3 → ℝ) (d : Fin 3 → E3 × E3 → ℝ)
    (hp : ∀ i, Integrable (p i)) (hm : Integrable m) (hb : Integrable b)
    (hd : ∀ a, Integrable (d a))
    (h : ∀ᵐ y, (∑ i, r i * p i y) + l * (∫ x, m (x,y)) ≤
      1/2 * (∑ a, ∫ x, d a (x,y)) - z * (∫ x, b (x,y))) :
    (∑ i, r i * ∫ y, p i y) + l * (∫ q, m q) ≤
      1/2 * (∑ a, ∫ q, d a q) - z * (∫ q, b q) := by
  have hp' := fun i (_ : i ∈ Finset.univ) => (hp i).const_mul (r i)
  have hd' := fun a (_ : a ∈ Finset.univ) => (hd a).integral_prod_right
  have h₁ := integrable_finsetSum _ hp'
  have h₂ := hm.integral_prod_right.const_mul l
  have h₃ := (integrable_finsetSum _ hd').const_mul (1/2 : ℝ)
  have h₄ := hb.integral_prod_right.const_mul z
  have hi := integral_mono_ae (h₁.add h₂) (h₃.sub h₄) h
  rw [integral_add' h₁ h₂, integral_sub' h₃ h₄, integral_finsetSum _ hp',
    integral_const_mul, integral_const_mul, integral_const_mul, integral_finsetSum _ hd'] at hi
  simp only [integral_const_mul, ← integral_prod_symm _ hm, ← integral_prod_symm _ hb,
    ← fun a => integral_prod_symm _ (hd a)] at hi
  exact hi

set_option maxHeartbeats 1200000 in
lemma pair (hs : Slices) {n : ℕ} {u : Fin n → H} (hu : Orthonormal ℂ u)
    {r : Fin n → ℝ} {z l : ℝ} (hlow : Lower z l u r)
    {K : Kernel} {N : ℝ} (hK : IsState K N) {G} (hG : WF K G) (σ τ : Fin 2)
    (hint : Integrable (fun p : E3 × E3 => ‖K σ τ p.1 p.2‖ ^ 2 / dist p.1 0)) :
    (∑ i, r i * ∫ y, proj K σ τ (u i) y) + l * (∫ p : E3 × E3, ‖K σ τ p.1 p.2‖ ^ 2) ≤
      1/2 * (∑ a, ∫ p : E3 × E3, ‖G σ τ a p.1 p.2‖ ^ 2) -
      z * (∫ p : E3 × E3, ‖K σ τ p.1 p.2‖ ^ 2 / dist p.1 0) := by
  have hslice : ∀ᵐ y : E3, ∃ (f : H) (g : D), W f g ∧
      ‖f‖ ^ 2 = (∫ x, ‖K σ τ x y‖ ^ 2) ∧
      V 0 f = (∫ x, ‖K σ τ x y‖ ^ 2 / dist x 0) ∧
      T g = (∑ a, ∫ x, ‖G σ τ a x y‖ ^ 2) ∧
      ∀ i, ‖⟪u i, f⟫_ℂ‖ ^ 2 = proj K σ τ (u i) y := by
    filter_upwards [hs K N hK G hG σ τ, Measure.ae_ae_of_ae_prod (hK.2.1 τ σ)]
      with y hy hsym
    obtain ⟨f, g, hw, hf, hg⟩ := hy
    refine ⟨f, g, hw, mass f hf, ?_, Finset.sum_congr rfl (fun a _ => mass (g a) (hg a)), ?_⟩
    · apply integral_congr_ae
      filter_upwards [hf] with x hx
      rw [hx]
    · intro i
      rw [norm_inner_symm, L2.inner_def, proj]
      congr 2
      apply integral_congr_ae
      filter_upwards [hf, hsym] with x hx he
      change K σ τ x y = conj (K τ σ y x) at he
      rw [RCLike.inner_apply', hx, he, starRingEnd_self_apply]
  have hm := (hK.1 σ τ).norm.integrable_sq
  refine integrate r l z (fun i => proj K σ τ (u i)) _ _ _ ?_ hm hint
    (fun a => (hG.1 σ τ a).norm.integrable_sq) ?_
  · intro i
    have hmeas : AEStronglyMeasurable (fun p : E3 × E3 => K τ σ p.1 p.2 * u i p.2) :=
      (hK.1 τ σ).1.mul (Lp.aestronglyMeasurable (u i)).comp_snd
    refine hm.integral_prod_right.mono'
      (hmeas.integral_prod_right'.norm.aemeasurable.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hslice] with y hy
    obtain ⟨f, g, _, hf, _, _, hp⟩ := hy
    change ‖proj K σ τ (u i) y‖ ≤ ∫ x, ‖K σ τ x y‖ ^ 2
    rw [← hp, ← hf, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      simpa only [hu.norm_eq_one i, one_mul] using norm_inner_le_norm (𝕜 := ℂ) (u i) f) 2
  · filter_upwards [hslice] with y hy
    obtain ⟨f, g, hw, hf, hv, ht, hp⟩ := hy
    simpa only [Q, hf, hv, ht, hp] using hlow f g hw

end lower

set_option maxHeartbeats 1200000 in
theorem lower (hs : Slices) {n : ℕ} (u : Fin n → H) (hu : Orthonormal ℂ u) (r : Fin n → ℝ)
    (hr : ∀ i, r i ≤ 0) (z l : ℝ) (hlow : Lower z l u r)
    (K : Kernel) (N : ℝ) (hK : IsState K N)
    (hint : ∀ σ τ, Integrable (fun p : E3 × E3 => ‖K σ τ p.1 p.2‖ ^ 2 / dist p.1 0)) :
    (2 * ∑ i, r i) + l * N ≤ kinetic K - z * ∑ σ, ∑ τ, ∫ p : E3 × E3, ‖K σ τ p.1 p.2‖ ^ 2 / dist p.1 0 := by
  rw [le_sub_iff_add_le]
  apply le_csInf
  · obtain ⟨G, hg, hw⟩ := hK.2.2.2.2
    exact ⟨1/2 * GT G, G, hg, hw, rfl⟩
  rintro e ⟨G, hg, hw, rfl⟩
  have hσ (σ : Fin 2) := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun τ _ =>
      lower.pair hs hu hlow hK ⟨hg, hw⟩ σ τ (hint σ τ)
    rw [Finset.sum_add_distrib, Finset.sum_comm] at h
    have hproj : (∑ i, r i) ≤ ∑ i, ∑ τ, r i * ∫ y, lower.proj K σ τ (u i) y := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.mul_sum]
      simpa only [mul_one] using mul_le_mul_of_nonpos_left
        (lower.contraction hK σ (u i) (hu.norm_eq_one i)) (hr i)
    exact (add_le_add_left hproj _).trans h
  have h := Finset.sum_le_sum (s := Finset.univ) fun σ _ => hσ σ
  rw [← hK.2.2.2.1, trace, ← le_sub_iff_add_le]
  simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using h

/- 两个自旋分量取相同的有限秩正交投影，验证弱导数、迹和算子约束。 -/

namespace proj

variable {n : ℕ} {u : Fin n → H}

lemma inner_int (f g : H) :
    ⟪f, g⟫_ℂ = ∫ x, conj (f x) * g x := by
  simp only [L2.inner_def, RCLike.inner_apply']

lemma self (f : H) : ⟪f, f⟫_ℂ = (↑(‖f‖ ^ 2) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K f

lemma sq_int (f : H) : (∫ x, ‖f x‖ ^ 2) = ‖f‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← self, inner_int]
  simp_rw [mul_comm (conj _) _, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma expansion (u : Fin n → H) (c : Fin n → ℂ) :
    ⇑(∑ i, c i • u i) =ᵐ[volume] fun x => ∑ i, c i * u i x := by
  refine (Lp.coeFn_fun_finsetSum Finset.univ (fun i => c i • u i)).trans ?_
  filter_upwards [ae_all_iff.2 (fun i => Lp.coeFn_smul (c i) (u i))] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

lemma expansion_sq (hu : Orthonormal ℂ u) (c : Fin n → ℂ) :
    ‖∑ i, c i • u i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← self, hu.inner_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma row_sq (hu : Orthonormal ℂ u) (c : Fin n → ℂ) :
    (∫ y, ‖∑ i, c i * conj (u i y)‖ ^ 2) = ∑ i, ‖c i‖ ^ 2 := by
  have h := expansion_sq hu (fun i => conj (c i))
  simp only [Complex.norm_conj] at h
  rw [← h, ← sq_int]
  apply integral_congr_ae
  filter_upwards [expansion u (fun i => conj (c i))] with y hy
  rw [hy, ← Complex.norm_conj (∑ i, conj (c i) * u i y)]
  simp only [map_sum, map_mul, starRingEnd_self_apply]

lemma rank_mem (v w : H) :
    MemLp (fun p : E3 × E3 => v p.1 * conj (w p.2)) 2 := by
  have hc : MemLp (fun x => conj (w x)) 2 := (Lp.memLp w).star
  rw [Measure.volume_eq_prod]
  refine (memLp_two_iff_integrable_sq_norm
    ((Lp.memLp v).1.comp_fst.mul hc.1.comp_snd)).2 ?_
  simp only [Pi.mul_apply, norm_mul, mul_pow, Complex.norm_conj]
  exact (Lp.memLp v).norm.integrable_sq.mul_prod (Lp.memLp w).norm.integrable_sq

lemma sum_mem (v u : Fin n → H) :
    MemLp (fun p : E3 × E3 => ∑ i, v i p.1 * conj (u i p.2)) 2 :=
  memLp_finsetSum _ fun i _ => rank_mem (v i) (u i)

lemma sum_sq (hu : Orthonormal ℂ u) (v : Fin n → H) :
    (∫ p : E3 × E3, ‖∑ i, v i p.1 * conj (u i p.2)‖ ^ 2) = ∑ i, ‖v i‖ ^ 2 := by
  rw [Measure.volume_eq_prod, integral_prod _ (sum_mem v u).norm.integrable_sq]
  have hr (x : E3) := row_sq hu (fun i => v i x)
  simp_rw [hr]
  rw [integral_finsetSum _ (fun i _ => (Lp.memLp (v i)).norm.integrable_sq)]
  simp_rw [sq_int]

set_option maxHeartbeats 1200000 in
lemma action (u : Fin n → H) (f : Fin 2 → E3 → ℂ) (σ : Fin 2) (hf : MemLp (f σ) 2) :
    apply (ker u) f σ =ᵐ[volume] ⇑(∑ i, ⟪u i, hf.toLp (f σ)⟫_ℂ • u i) := by
  refine EventuallyEq.trans ?_ (expansion u _).symm
  refine ae_of_all _ fun x => ?_
  unfold apply
  rw [Finset.sum_eq_single σ]
  · simp only [ker, if_true, Finset.sum_mul, mul_assoc]
    have hint (i : Fin n) : Integrable (fun y => conj (u i y) * f σ y) :=
      (Lp.memLp (u i)).star.integrable_mul hf
    rw [integral_finsetSum _ (fun i _ => (hint i).const_mul (u i x))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, mul_comm, inner_int]
    congr 1
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with y hy
    rw [hy]
  · intro τ _ hτ
    simp [ker, Ne.symm hτ]
  · simp

set_option maxHeartbeats 1200000 in
lemma action_bounds (hu : Orthonormal ℂ u) (f : Fin 2 → E3 → ℂ) (σ : Fin 2)
    (hf : MemLp (f σ) 2) :
    0 ≤ (∫ x, conj (f σ x) * apply (ker u) f σ x).re ∧
    (∫ x, ‖apply (ker u) f σ x‖ ^ 2) ≤ ∫ x, ‖f σ x‖ ^ 2 := by
  let g := hf.toLp (f σ)
  let c := fun i => ⟪u i, g⟫_ℂ
  let p := ∑ i, c i • u i
  have hp : apply (ker u) f σ =ᵐ[volume] ⇑p := action u f σ hf
  have hg : ⇑g =ᵐ[volume] f σ := hf.coeFn_toLp
  constructor
  · have h : (∫ x, conj (f σ x) * apply (ker u) f σ x) = ⟪g, p⟫_ℂ := by
      rw [inner_int]
      apply integral_congr_ae
      filter_upwards [hp, hg] with x hx hy using by rw [hx, hy]
    have he : ⟪g, p⟫_ℂ = ⟪p, p⟫_ℂ := by
      unfold p
      rw [hu.inner_sum, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right, mul_comm, ← inner_conj_symm g (u i)]
    rw [h, he, self, Complex.ofReal_re]
    exact sq_nonneg _
  · calc
      _ = ‖p‖ ^ 2 := by
        rw [← sq_int]
        exact integral_congr_ae (hp.mono fun x hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)
      _ = ∑ i, ‖c i‖ ^ 2 := expansion_sq hu c
      _ ≤ ‖g‖ ^ 2 := hu.sum_inner_products_le g
      _ = _ := by
        rw [← sq_int]
        exact integral_congr_ae (hg.mono fun x hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)

set_option maxHeartbeats 1200000 in
lemma test_sum (v u : Fin n → H) (ψ : E3 × E3 → ℝ) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) :
    (∫ p : E3 × E3, (∑ i, v i p.1 * conj (u i p.2)) * (ψ p : ℂ)) =
      ∑ i, ∫ y, (∫ x, v i x * (ψ (x, y) : ℂ)) * conj (u i y) := by
  have ht : MemLp (fun p => (ψ p : ℂ)) 2 :=
    (hψ.memLp_of_hasCompactSupport hc).ofReal
  have hi (i : Fin n) :
      Integrable (fun p : E3 × E3 => v i p.1 * conj (u i p.2) * (ψ p : ℂ)) :=
    (rank_mem (v i) (u i)).integrable_mul ht
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.volume_eq_prod, integral_prod_symm _ (hi i)]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun x => mul_right_comm _ _ _)

set_option maxHeartbeats 1200000 in
lemma weak (u : Fin n → H) (d : Fin n → D) (hw : ∀ i, W (u i) (d i)) :
    WF (ker u) (gradKer u d) := by
  constructor
  · intro σ τ a
    by_cases h : σ = τ
    · simp only [gradKer, if_pos h]
      exact sum_mem (fun i => d i a) u
    · simp [gradKer, h]
  intro φ hφ hc σ τ a
  by_cases h : σ = τ
  · simp only [ker, gradKer, if_pos h]
    rw [test_sum u u _ ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
          (hc.fderiv_apply ℝ (dirX a)),
        test_sum (fun i => d i a) u φ hφ.continuous hc, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with y
    have he : Isometry (fun x : E3 => (x, y)) := by
      intro x z
      simp [Prod.edist_eq]
    have hs := hw i (φ ∘ fun x => (x, y)) (hφ.comp (contDiff_prodMk_left y))
      (hc.comp_isClosedEmbedding he.isClosedEmbedding) a
    have hd (x : E3) :
        fderiv ℝ (φ ∘ fun z => (z, y)) x (EuclideanSpace.single a 1) =
          fderiv ℝ φ (x, y) (dirX a) := by
      rw [(((hφ.differentiable one_ne_zero) (x, y)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left x y)).fderiv]
      rfl
    simp only [hd, Function.comp_apply] at hs
    rw [hs, neg_mul]
  · simp [ker, gradKer, h]

end proj

set_option maxHeartbeats 1200000 in
theorem projState {n : ℕ} (u : Fin n → H) (d : Fin n → D) (hu : Orthonormal ℂ u)
    (hw : ∀ i, W (u i) (d i)) :
    IsState (ker u) (2 * (n : ℝ)) ∧ WF (ker u) (gradKer u d) ∧
    GT (gradKer u d) = 2 * ∑ i, T (d i) ∧
    (∀ x, density (ker u) x = 2 * ∑ i, ‖u i x‖ ^ 2) := by
  have hg := proj.weak u d hw
  refine ⟨⟨?_, ?_, ?_, ?_, gradKer u d, hg⟩, hg, ?_, ?_⟩
  · intro σ τ
    by_cases h : σ = τ
    · simp only [ker, if_pos h]
      exact proj.sum_mem u u
    · simp [ker, h]
  · intro σ τ
    refine ae_of_all _ fun p => ?_
    by_cases h : σ = τ
    · simp [ker, h, map_sum, mul_comm]
    · simp [ker, h, Ne.symm h]
  · intro f hf
    have hb (σ) := proj.action_bounds hu f σ (hf σ)
    constructor
    · rw [Complex.re_sum]
      exact Finset.sum_nonneg fun σ _ => (hb σ).1
    · exact Finset.sum_le_sum fun σ _ => (hb σ).2
  · simp [trace, ker, Fin.sum_univ_two, proj.sum_sq hu u, hu.norm_eq_one, two_mul]
  · have ha (a : Fin 3) := proj.sum_sq hu (fun i => d i a)
    simp only [T]
    rw [Finset.sum_comm (f := fun i a => ‖d i a‖ ^ 2)]
    simp [GT, gradKer, Fin.sum_univ_two, ha, two_mul]
  · intro x
    simp [density, ker, Fin.sum_univ_two, proj.row_sq hu (fun i => u i x), two_mul]

/- 取 n 个轨道，构造迹为 2n 且达到能量下界的态。 -/

lemma kinetic_le (K : Kernel) (G) (h : WF K G) : kinetic K ≤ 1/2 * GT G := by
  unfold kinetic
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨g, _, _, rfl⟩
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  · exact ⟨G, h.1, h.2, rfl⟩

lemma projV (hb : CoulBound) {n : ℕ} (u : Fin n → H) (d : Fin n → D) (hw : ∀ i, W (u i) (d i))
    (hρ : ∀ x, density (ker u) x = 2 * ∑ i, ‖u i x‖^2) :
    (∫ x, density (ker u) x / dist x 0) = 2 * ∑ i, V 0 (u i) := by
  obtain ⟨_, _, h⟩ := hb
  simp_rw [hρ, mul_div_assoc, Finset.sum_div]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (h _ _ (hw i) 0).1)]
  rfl

set_option maxHeartbeats 1200000 in
theorem fill (hb : CoulBound) (hm : Minim) (z : ℝ) (hz : 0 < z) (n : ℕ) (hn : 0 < n) :
    IsAttained z (2 * (n : ℝ)) := by
  obtain ⟨u, d, r, l, hu, hw, hr, he, hl⟩ := eigen hb hm z hz n
  have hp : 0 < 2 * (n : ℝ) := by positivity
  let L := 2 * (∑ i, r i) + l * (2 * (n : ℝ))
  have hmin (K : Kernel) (hK : IsState K (2 * (n : ℝ))) :
      L ≤ energy (atomPotential z) K := by
    obtain ⟨hi, hE, _⟩ := energyEq slices hb z K _ hp hK
    rw [hE]
    exact lower slices u hu r hr z l hl K _ hK hi
  obtain ⟨hK,hG,hT,hρ⟩ := projState u d hu hw
  refine ⟨ker u, hK, le_antisymm ?_ ?_⟩
  · apply le_trans _ (show L ≤ groundEnergy (atomPotential z) (2 * (n : ℝ)) from by
      apply le_csInf
      · exact ⟨_, ker u, hK, rfl⟩
      · rintro _ ⟨K, hk, rfl⟩
        exact hmin K hk)
    rw [(energyEq slices hb z _ _ hp hK).2.2, projV hb u d hw hρ]
    have ht := kinetic_le _ _ hG
    rw [hT] at ht
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
    simp only [Q, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    unfold L
    linarith only [ht, hsum]
  · apply csInf_le
    · refine ⟨L, ?_⟩
      rintro _ ⟨K, hk, rfl⟩
      exact hmin K hk
    · exact ⟨ker u, hK, rfl⟩

theorem minExists : CoulBound ∧ Minim := by
  have hm : Sing.Mass := massBound transBound
  have hl : Sing.Local := massLimit transBound
  have hb := Sing.bound hm
  have hc : CoulCompact := Sing.compact hm hl (by
    intro a f b g ha hf
    simpa only [neg_one_smul, sub_eq_add_neg] using eigen.w_add ha (eigen.w_smul hf (-1)))
  exact ⟨hb, minim hb hc trial⟩

end MI

theorem OMA.solution : type_of% @OMA.S_mueller_functional_negative_ions.main := by
  intro Z hZ
  have hz : 0 < (Z : ℝ) := by exact_mod_cast (show 0 < Z from hZ)
  exact ⟨2 * (Z : ℝ), by linarith, MI.fill MI.minExists.1 MI.minExists.2 Z hz Z hZ⟩

end
