import OMAStatements.S_mo_209075_c2
import Mathlib

namespace OMA.P_mo_209075_c2
open MeasureTheory ProbabilityTheory Filter OMA.S_mo_209075_c2
open scoped Topology NNReal

/-! ### Deterministic part -/

/-- `F(t) = ∫_0^t θ e^{θ s} f(s) ds`. -/
noncomputable def F (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, θ * Real.exp (θ * s) * f s

lemma periodicMean_periodic {θ τ : ℝ} {f : ℝ → ℝ} (hp : Function.Periodic f τ) :
    Function.Periodic (periodicMean θ τ f) τ := by
  intro t
  unfold periodicMean
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  have : t + τ - u = (t - u) + τ := by ring
  simp only [this, hp (t - u)]

lemma periodicMean_eq {θ τ : ℝ} {f : ℝ → ℝ} (hθ : 0 < θ) (hτ : 0 < τ) (hf : Continuous f)
    (hp : Function.Periodic f τ) (t : ℝ) :
    periodicMean θ τ f t = Real.exp (-θ * t) * (periodicMean θ τ f 0 + F θ f t) := by
  have hint : ∀ a b, IntervalIntegrable (fun s => θ * Real.exp (θ * s) * f s) volume a b :=
    fun a b => (by fun_prop : Continuous _).intervalIntegrable a b
  have h1 : ∀ t, periodicMean θ τ f t
      = Real.exp (-θ * t) / (1 - Real.exp (-θ * τ)) * (F θ f t - F θ f (t - τ)) := by
    intro t
    have e1 : F θ f t - F θ f (t - τ) = ∫ s in (t - τ)..t, θ * Real.exp (θ * s) * f s := by
      unfold F
      exact intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)
    have e2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := τ)
      (fun s => θ * Real.exp (θ * s) * f s) t
    rw [sub_zero] at e2
    rw [e1, ← e2]
    unfold periodicMean
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    have : Real.exp (-θ * u) = Real.exp (-θ * t) * Real.exp (θ * (t - u)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [this]; ring
  have h2 : F θ f (t - τ) = Real.exp (-θ * τ) * F θ f t + F θ f (0 - τ) := by
    have e1 : F θ f (t - τ) - F θ f (0 - τ)
        = ∫ s in (0 - τ)..(t - τ), θ * Real.exp (θ * s) * f s := by
      unfold F
      exact intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)
    have e2 := intervalIntegral.integral_comp_sub_right (a := 0) (b := t)
      (fun s => θ * Real.exp (θ * s) * f s) τ
    have e3 : (∫ s in (0 : ℝ)..t, θ * Real.exp (θ * (s - τ)) * f (s - τ))
        = Real.exp (-θ * τ) * F θ f t := by
      unfold F
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      have h3 : Real.exp (θ * (s - τ)) = Real.exp (-θ * τ) * Real.exp (θ * s) := by
        rw [← Real.exp_add]; congr 1; ring
      simp only [h3, hp.sub_eq s]; ring
    linarith [e1, e2, e3]
  have h0 : F θ f 0 = 0 := by simp [F]
  have hne : 1 - Real.exp (-θ * τ) ≠ 0 := by
    have : Real.exp (-θ * τ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  rw [h1 t, h1 0, h2, h0]
  simp only [mul_zero, Real.exp_zero]
  generalize Real.exp (-θ * τ) = E at hne ⊢
  field_simp
  ring

lemma hasDerivAt_periodicMean {θ τ : ℝ} {f : ℝ → ℝ} (hθ : 0 < θ) (hτ : 0 < τ)
    (hf : Continuous f) (hp : Function.Periodic f τ) (t : ℝ) :
    HasDerivAt (periodicMean θ τ f) (θ * (f t - periodicMean θ τ f t)) t := by
  have hc : Continuous fun s => θ * Real.exp (θ * s) * f s := by fun_prop
  have hF : HasDerivAt (F θ f) (θ * Real.exp (θ * t) * f t) t :=
    hc.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have hE : HasDerivAt (fun t => Real.exp (-θ * t)) (Real.exp (-θ * t) * (-θ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-θ)).exp
  have h := hE.mul (hF.const_add (periodicMean θ τ f 0))
  have he : periodicMean θ τ f
      = (fun t => Real.exp (-θ * t)) * fun t => periodicMean θ τ f 0 + F θ f t := by
    funext s; exact periodicMean_eq hθ hτ hf hp s
  have hx : Real.exp (-θ * t) * Real.exp (θ * t) = 1 := by
    rw [← Real.exp_add]; simp
  rw [← he] at h
  refine h.congr_deriv ?_
  rw [periodicMean_eq hθ hτ hf hp t]
  linear_combination (θ * f t) * hx

/-! ### Pathwise formula -/

lemma path_formula {θ σ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) {w x : ℝ≥0 → ℝ}
    (hw : Continuous w) (hx : Continuous x)
    (h : ∀ t : ℝ≥0, x t = x 0 + (∫ s in (0 : ℝ)..t, θ * (f s - x s.toNNReal)) + σ * w t)
    (t : ℝ≥0) :
    x t = Real.exp (-θ * t) * (x 0 + F θ f t
      - σ * ∫ s in (0 : ℝ)..t, θ * Real.exp (θ * s) * w s.toNNReal) + σ * w t := by
  set g : ℝ → ℝ := fun s => θ * (f s - x s.toNNReal) with hg
  have hgc : Continuous g := by
    have := hx.comp continuous_real_toNNReal
    simp only [Function.comp_def] at this
    fun_prop
  have hwc : Continuous fun s : ℝ => w s.toNNReal := hw.comp continuous_real_toNNReal
  set Y : ℝ → ℝ := fun t => x 0 + ∫ s in (0 : ℝ)..t, g s with hY
  have hYd : ∀ t, HasDerivAt Y (g t) t := fun t =>
    (hgc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
  have hYx : ∀ t : ℝ≥0, x t = Y t + σ * w t := h
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun s => Real.exp (θ * s) * Y s)
      (θ * Real.exp (θ * s) * f s - σ * (θ * Real.exp (θ * s) * w s.toNNReal)) s := by
    intro s hs
    rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hs
    have hE : HasDerivAt (fun t => Real.exp (θ * t)) (Real.exp (θ * s) * θ) s := by
      simpa using ((hasDerivAt_id s).const_mul θ).exp
    have h1 := hE.mul (hYd s)
    have h2 := hYx s.toNNReal
    rw [Real.coe_toNNReal s hs.1] at h2
    refine h1.congr_deriv ?_
    simp only [hg, h2]
    ring
  have hc1 : Continuous fun s => θ * Real.exp (θ * s) * f s := by fun_prop
  have hc2 : Continuous fun s : ℝ => σ * (θ * Real.exp (θ * s) * w s.toNNReal) := by fun_prop
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hc1.sub hc2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hI
  have hY0 : Y 0 = x 0 := by simp [hY]
  have he : Real.exp (-θ * t) * Real.exp (θ * t) = 1 := by
    rw [← Real.exp_add]; simp
  rw [hYx t]
  simp only [mul_zero, Real.exp_zero, one_mul, hY0] at hI
  unfold F
  linear_combination (-Y t) * he - Real.exp (-θ * t) * hI

/-! ### The noise term has mean zero -/

section Noise
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ}

/-- Joint measurability of a family with measurable members, sampled on a grid. -/
lemma grid_measurable (v : ℕ → Ω → ℝ) (hv : ∀ k, Measurable (v k)) (n : ℕ) :
    Measurable fun p : ℝ × Ω => v ⌊p.1.toNNReal * ((n : ℝ≥0) + 1)⌋₊ p.2 := by
  have h1 : Measurable fun q : ℕ × Ω => v q.1 q.2 := measurable_from_prod_countable_right hv
  have h2 : Measurable fun p : ℝ × Ω => ⌊p.1.toNNReal * ((n : ℝ≥0) + 1)⌋₊ := by
    refine Nat.measurable_floor.comp ?_
    exact (measurable_real_toNNReal.comp measurable_fst).mul_const _
  exact h1.comp (h2.prodMk measurable_snd)

lemma grid_tendsto (a : ℝ≥0) :
    Tendsto (fun n : ℕ => (⌊a * ((n : ℝ≥0) + 1)⌋₊ : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 a) := by
  rw [← NNReal.tendsto_coe]
  have h3 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h4 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (a : ℝ)) a.coe_nonneg).comp h3
  refine h4.congr fun n => ?_
  have h5 : ⌊a * ((n : ℝ≥0) + 1)⌋₊ = ⌊(a : ℝ) * ((n : ℝ) + 1)⌋₊ := by
    refine eq_of_forall_le_iff fun k => ?_
    rw [Nat.le_floor_iff zero_le, Nat.le_floor_iff (by positivity), ← NNReal.coe_le_coe]
    push_cast
    rfl
  simp only [Function.comp_apply, h5]
  push_cast
  rfl

omit [IsProbabilityMeasure P] in
lemma aesm_uncurry (hW : IsBrownianReal W P) (ν : Measure ℝ) [SFinite ν] :
    AEStronglyMeasurable (fun p : ℝ × Ω => W p.1.toNNReal p.2) (ν.prod P) := by
  have hm : ∀ t, AEMeasurable (W t) P := fun t => (hW.hasLaw_eval t).aemeasurable
  have hm' : ∀ n k : ℕ, ∃ v : Ω → ℝ, Measurable v ∧
      W ((k : ℝ≥0) / ((n : ℝ≥0) + 1)) =ᵐ[P] v := fun n k => hm _
  choose v hv hve using hm'
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (n : ℕ) (p : ℝ × Ω) => v n ⌊p.1.toNNReal * ((n : ℝ≥0) + 1)⌋₊ p.2)
    (fun n => (grid_measurable (v n) (hv n) n).aestronglyMeasurable) ?_
  have hae : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) ∧
      ∀ n k : ℕ, W ((k : ℝ≥0) / ((n : ℝ≥0) + 1)) ω = v n k ω := by
    refine hW.cont.and ?_
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro k
    exact hve n k
  have hae' := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := P)).ae hae
  filter_upwards [hae'] with p hp
  obtain ⟨hc, he⟩ := hp
  simp only [← he]
  exact (hc.tendsto _).comp (grid_tendsto _)

lemma abs_moment (hW : IsBrownianReal W P) (t : ℝ≥0) :
    Integrable (W t) P ∧ ∫ ω, ‖W t ω‖ ∂P ≤ 1 + t := by
  have hl := hW.hasLaw_eval t
  have h2 : MemLp (W t) 2 P := by
    have := memLp_id_gaussianReal (μ := 0) (v := t) 2
    rw [← hl.map_eq] at this
    exact (memLp_map_measure_iff aestronglyMeasurable_id hl.aemeasurable).mp (by simpa using this)
  have hv : ∫ ω, (W t ω) ^ 2 ∂P = t := by
    have h := hl.variance_eq
    rw [variance_id_gaussianReal, variance_of_integral_eq_zero hl.aemeasurable
      (hW.integral_eval t)] at h
    exact h
  have hi : Integrable (W t) P := h2.integrable (by norm_num)
  refine ⟨hi, ?_⟩
  calc ∫ ω, ‖W t ω‖ ∂P ≤ ∫ ω, (1 + (W t ω) ^ 2) ∂P := by
        refine integral_mono hi.norm ((integrable_const _).add h2.integrable_sq) fun ω => ?_
        simp only [Real.norm_eq_abs]
        nlinarith [sq_abs (W t ω), sq_nonneg (|W t ω| - 1), abs_nonneg (W t ω)]
    _ = 1 + t := by
        rw [integral_add (integrable_const _) h2.integrable_sq, hv]; simp

lemma noise_mean (hW : IsBrownianReal W P) (θ : ℝ) (t : ℝ≥0) :
    Integrable (fun ω => ∫ s in (0 : ℝ)..t, θ * Real.exp (θ * s) * W s.toNNReal ω) P ∧
    ∫ ω, (∫ s in (0 : ℝ)..t, θ * Real.exp (θ * s) * W s.toNNReal ω) ∂P = 0 := by
  simp only [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  set ν : Measure ℝ := volume.restrict (Set.Ioc 0 (t : ℝ)) with hν
  have hsm : AEStronglyMeasurable
      (fun p : ℝ × Ω => θ * Real.exp (θ * p.1) * W p.1.toNNReal p.2) (ν.prod P) :=
    (by fun_prop : Measurable fun p : ℝ × Ω => θ * Real.exp (θ * p.1)).aestronglyMeasurable.mul
      (aesm_uncurry hW ν)
  have hint : Integrable
      (fun p : ℝ × Ω => θ * Real.exp (θ * p.1) * W p.1.toNNReal p.2) (ν.prod P) := by
    rw [integrable_prod_iff hsm]
    refine ⟨Eventually.of_forall fun s =>
      (abs_moment hW s.toNNReal).1.const_mul (θ * Real.exp (θ * s)), ?_⟩
    have hb : Integrable (fun s : ℝ => |θ * Real.exp (θ * s)| * (1 + (s.toNNReal : ℝ))) ν := by
      have hc : Continuous fun s : ℝ => |θ * Real.exp (θ * s)| * (1 + (s.toNNReal : ℝ)) := by
        fun_prop
      exact (hc.integrableOn_Icc (μ := volume) (a := 0) (b := (t : ℝ))).mono_set
        Set.Ioc_subset_Icc_self
    refine hb.mono' hsm.norm.integral_prod_right' (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [norm_mul (θ * Real.exp (θ * s)), integral_const_mul]
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_moment hW _).2 (abs_nonneg _)
  refine ⟨hint.integral_prod_right, ?_⟩
  rw [← integral_integral_swap (f := fun (s : ℝ) (ω : Ω) =>
    θ * Real.exp (θ * s) * W s.toNNReal ω) hint]
  simp [integral_const_mul, hW.integral_eval]

lemma mean_formula {X : ℝ≥0 → Ω → ℝ} {θ σ : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hW : IsBrownianReal W P) (h0 : Integrable (X 0) P) (hX : IsSolution P θ σ f W X)
    (t : ℝ≥0) :
    Integrable (X t) P ∧
    ∫ ω, X t ω ∂P = Real.exp (-θ * t) * ((∫ ω, X 0 ω ∂P) + F θ f t) := by
  have hae : X t =ᵐ[P] fun ω => Real.exp (-θ * t) * (X 0 ω + F θ f t
      - σ * ∫ s in (0 : ℝ)..t, θ * Real.exp (θ * s) * W s.toNNReal ω) + σ * W t ω := by
    filter_upwards [hW.cont, hX.continuous_paths, hX.equation] with ω h1 h2 h3
    exact path_formula hf h1 h2 h3 t
  obtain ⟨hn, hn0⟩ := noise_mean hW θ t
  have hw := (abs_moment hW t).1
  have i1 := h0.add (integrable_const (μ := P) (F θ f t))
  have i2 := hn.const_mul σ
  have i3 := (i1.sub i2).const_mul (Real.exp (-θ * t))
  have i4 := hw.const_mul σ
  refine ⟨(i3.add i4).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae]
  have e1 := integral_add i3 i4
  have e2 := integral_sub i1 i2
  have e3 := integral_add h0 (integrable_const (μ := P) (F θ f t))
  simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul, hn0, hW.integral_eval,
    integral_const, probReal_univ, one_smul, mul_zero, add_zero, sub_zero] at e1 e2 e3
  rw [e1, e2, e3]

end Noise

end OMA.P_mo_209075_c2

open MeasureTheory ProbabilityTheory Filter OMA.S_mo_209075_c2 OMA.P_mo_209075_c2 in
open scoped Topology NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_209075_c2.main := by
  intro Ω _ P _ θ σ τ f W X hθ _ hτ hf hp hW h0 hX
  have hm := mean_formula hf hW h0 hX
  have hper := periodicMean_periodic (θ := θ) hp
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hdiff : Tendsto (fun t : ℝ≥0 => (∫ ω, X t ω ∂P) - periodicMean θ τ f t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ≥0 => Real.exp (-θ * t)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact hcoe.const_mul_atTop_of_neg (by linarith)
    have h2 := h1.mul_const ((∫ ω, X 0 ω ∂P) - periodicMean θ τ f 0)
    rw [zero_mul] at h2
    refine h2.congr fun t => ?_
    rw [(hm t).2, periodicMean_eq hθ hτ hf hp t]
    ring
  refine ⟨fun t => (hm t).1, hper, hdiff, fun L => ⟨fun hL => ?_, fun hL => ?_⟩⟩
  · have hq : Tendsto (fun t : ℝ≥0 => periodicMean θ τ f t) atTop (𝓝 L) := by
      simpa using hL.sub hdiff
    have hqc : ∀ t, periodicMean θ τ f t = L := by
      intro t
      have hs : Tendsto (fun n : ℕ => t + n * τ) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hτ)
      have h1 := hq.comp (tendsto_real_toNNReal_atTop.comp hs)
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
      filter_upwards [hs.eventually_ge_atTop 0] with n hn
      simp only [Function.comp_apply, Real.coe_toNNReal _ hn]
      exact (hper.nat_mul n t).symm
    intro t
    have hd := hasDerivAt_periodicMean hθ hτ hf hp t
    have he : periodicMean θ τ f = fun _ => L := funext hqc
    rw [he] at hd
    have := hd.unique (hasDerivAt_const t L)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hθ.ne'
    · linarith
  · have hfc : f = fun _ => L := funext hL
    have hqc : ∀ t, periodicMean θ τ f t = L := by
      intro t
      have he : periodicMean θ τ f = fun _ => periodicMean θ τ f t := by
        funext s; simp [periodicMean, hfc]
      have hd := hasDerivAt_periodicMean hθ hτ hf hp t
      have hd' : HasDerivAt (periodicMean θ τ f) 0 t := by
        rw [he]; exact hasDerivAt_const _ _
      have := hd.unique hd'
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hθ.ne'
      · linarith [hL t]
    simpa [hqc] using hdiff.add_const L
