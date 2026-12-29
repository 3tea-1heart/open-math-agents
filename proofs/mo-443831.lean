import OMAStatements.S_mo_443831

open scoped Topology Complex
open Set Filter Metric MeasureTheory Real
open OMA.S_mo_443831

namespace OMA.P_mo_443831

/-! ## Section 1: Basic utilities, bracket estimates, and holomorphic parametric integrals -/

/-- The strip `Ω = {z ∈ ℂ | |Im z| < π / 2}`. -/
def strip : Set ℂ := {z : ℂ | |z.im| < Real.pi / 2}

lemma isOpen_strip : IsOpen strip := by
  have hcont : Continuous (fun z : ℂ => |z.im|) := continuous_abs.comp Complex.continuous_im
  exact isOpen_lt hcont continuous_const

lemma mem_strip_of_real (t : ℝ) : (t : ℂ) ∈ strip := by
  simp [strip, Real.pi_pos]

lemma neg_mem_strip {z : ℂ} (hz : z ∈ strip) : -z ∈ strip := by
  simpa [strip] using hz

lemma smul_mem_strip {z : ℂ} (hz : z ∈ strip) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (u : ℂ) * z ∈ strip := by
  simp only [strip, Set.mem_ofPred_eq] at hz ⊢
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    abs_mul, abs_of_nonneg hu0]
  calc u * |z.im| ≤ 1 * |z.im| := mul_le_mul_of_nonneg_right hu1 (abs_nonneg _)
    _ = |z.im| := one_mul _
    _ < Real.pi / 2 := hz

lemma bracket_nonneg (x : ℝ) : 0 ≤ bracket x :=
  div_nonneg (abs_nonneg x) (by positivity)

lemma bracket_pos {x : ℝ} (hx : x ≠ 0) : 0 < bracket x :=
  div_pos (abs_pos.mpr hx) (by positivity)

lemma bracket_lt_one (x : ℝ) : bracket x < 1 := by
  unfold bracket
  rw [div_lt_one (by positivity)]
  linarith

lemma bracket_le_one (x : ℝ) : bracket x ≤ 1 := le_of_lt (bracket_lt_one x)

lemma bracket_le_abs (x : ℝ) : bracket x ≤ |x| := by
  unfold bracket
  exact div_le_self (abs_nonneg x) (by linarith [abs_nonneg x])

lemma bracket_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : bracket x ≤ bracket y := by
  unfold bracket
  rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma half_abs_le_bracket {x : ℝ} (hx : |x| ≤ 1) : |x| / 2 ≤ bracket x := by
  unfold bracket
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [abs_nonneg x]

lemma half_le_bracket {x : ℝ} (hx : 1 ≤ |x|) : 1 / 2 ≤ bracket x := by
  unfold bracket
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

lemma log_two_div_bracket_pos {x : ℝ} (hx : x ≠ 0) : 0 < Real.log (2 / bracket x) := by
  apply Real.log_pos
  rw [one_lt_div (bracket_pos hx)]
  linarith [bracket_lt_one x]

/-- Holomorphy of a parametric interval integral `z ↦ ∫ t in a..b, F z t` on an open set `Ω ⊆ ℂ`,
when `F` is jointly continuous on `Ω × [a, b]` and holomorphic in `z` for each `t ∈ [a, b]`. -/
lemma hasDerivAt_intervalIntegral_complex {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {F : ℂ → ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn (Function.uncurry F) (Ω ×ˢ Icc a b))
    (hd : ∀ t ∈ Icc a b, DifferentiableOn ℂ (fun z => F z t) Ω)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    HasDerivAt (fun z => ∫ t in a..b, F z t)
      (∫ t in a..b, deriv (fun w => F w t) z₀) z₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
  set ρ := r / 2 with hρ_def
  have hρ : 0 < ρ := by positivity
  have hcb : closedBall z₀ ρ ⊆ Ω := fun w hw => hball (by
    rw [mem_ball]; exact lt_of_le_of_lt (mem_closedBall.mp hw) (by linarith))
  have hcomp : IsCompact (closedBall z₀ ρ ×ˢ Icc a b) :=
    (isCompact_closedBall z₀ ρ).prod isCompact_Icc
  have hcont_cb : ContinuousOn (Function.uncurry F) (closedBall z₀ ρ ×ˢ Icc a b) :=
    hc.mono (Set.prod_mono hcb Subset.rfl)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont_cb
  set M' := max M 0
  have hF_bd : ∀ z ∈ closedBall z₀ ρ, ∀ t ∈ Icc a b, ‖F z t‖ ≤ M' := fun z hz t ht =>
    (hM (z, t) ⟨hz, ht⟩).trans (le_max_left _ _)
  have hderiv_bd : ∀ z ∈ ball z₀ (ρ / 2), ∀ t ∈ Icc a b,
      ‖deriv (fun w => F w t) z‖ ≤ M' / (ρ / 2) := by
    intro z hz t ht
    have hball_sub : closedBall z (ρ / 2) ⊆ closedBall z₀ ρ := by
      intro w hw
      rw [mem_closedBall] at hw ⊢
      calc dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle w z z₀
        _ ≤ ρ / 2 + ρ / 2 := add_le_add hw (le_of_lt (mem_ball.mp hz))
        _ = ρ := by ring
    have hdiff_on : DiffContOnCl ℂ (fun w => F w t) (ball z (ρ / 2)) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball z (by positivity)]
      exact (hd t ht).mono (hball_sub.trans hcb)
    have hsph : ∀ w ∈ sphere z (ρ / 2), ‖F w t‖ ≤ M' := fun w hw =>
      hF_bd w (hball_sub (sphere_subset_closedBall hw)) t ht
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hdiff_on hsph
    simpa using this
  have hcont_t : ∀ z ∈ Ω, ContinuousOn (F z) (Icc a b) := fun z hz =>
    hc.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hz, ht⟩)
  have huIoc_sub : ∀ t, t ∈ Set.uIoc a b → t ∈ Icc a b := fun t ht => by
    rw [Set.uIoc_of_le hab] at ht
    exact Set.Ioc_subset_Icc_self ht
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := fun z t => deriv (fun w => F w t) z)
    (s := ball z₀ (ρ / 2)) (bound := fun _ => M' / (ρ / 2))
    (Metric.ball_mem_nhds z₀ (by positivity)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Metric.ball_mem_nhds z₀ (by positivity : 0 < ρ / 2)] with z hz
    have hzΩ : z ∈ Ω := hcb (ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))
    exact ((hcont_t z hzΩ).mono (fun t ht => huIoc_sub t ht)).aestronglyMeasurable
      measurableSet_uIoc
  · exact (hcont_t z₀ hz₀).intervalIntegrable_of_Icc hab
  · -- Measurability of `t ↦ deriv (fun w => F w t) z₀` as pointwise limit of difference quotients
    let hstep : ℕ → ℂ := fun n => (((ρ / 2) / ((n : ℝ) + 1) : ℝ) : ℂ)
    let seq : ℕ → ℝ → ℂ := fun n t => (hstep n)⁻¹ * (F (z₀ + hstep n) t - F z₀ t)
    have hstep_mem : ∀ n, z₀ + hstep n ∈ Ω := fun n => by
      apply hcb
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      have hpos : 0 ≤ (ρ / 2) / ((n : ℝ) + 1) := by positivity
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
      exact (div_le_self (by positivity) (by linarith)).trans (by linarith)
    have hseq_meas : ∀ n, AEStronglyMeasurable (seq n) (volume.restrict (Set.uIoc a b)) := fun n => by
      have hc1 : ContinuousOn (fun t => F (z₀ + hstep n) t) (Set.uIoc a b) :=
        (hcont_t _ (hstep_mem n)).mono (fun t ht => huIoc_sub t ht)
      have hc0 : ContinuousOn (F z₀) (Set.uIoc a b) :=
        (hcont_t _ hz₀).mono (fun t ht => huIoc_sub t ht)
      exact (continuousOn_const.mul (hc1.sub hc0)).aestronglyMeasurable measurableSet_uIoc
    have hstep_tendsto : Tendsto hstep atTop (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => (ρ / 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h0c := (Complex.continuous_ofReal.tendsto 0).comp h0
        simpa [hstep, Function.comp_def] using h0c
      · simp only [hstep, Set.mem_compl_singleton_iff, Complex.ofReal_ne_zero]
        exact ne_of_gt (by positivity)
    refine aestronglyMeasurable_of_tendsto_ae atTop hseq_meas ?_
    rw [ae_restrict_iff' measurableSet_uIoc]
    refine ae_of_all _ fun t ht => ?_
    have hda : HasDerivAt (fun w => F w t) (deriv (fun w => F w t) z₀) z₀ :=
      ((hd t (huIoc_sub t ht)).differentiableAt (hΩ.mem_nhds hz₀)).hasDerivAt
    have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hda).comp hstep_tendsto
    simpa [seq, Function.comp_def, smul_eq_mul] using hsl
  · exact ae_of_all _ fun t ht z hz => hderiv_bd z hz t (huIoc_sub t ht)
  · exact intervalIntegrable_const
  · exact ae_of_all _ fun t ht z hz =>
      ((hd t (huIoc_sub t ht)).differentiableAt
        (hΩ.mem_nhds (hcb (ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))))).hasDerivAt

lemma differentiableOn_intervalIntegral_complex {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {F : ℂ → ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn (Function.uncurry F) (Ω ×ˢ Icc a b))
    (hd : ∀ t ∈ Icc a b, DifferentiableOn ℂ (fun z => F z t) Ω) :
    DifferentiableOn ℂ (fun z => ∫ t in a..b, F z t) Ω := fun _ hz =>
  (hasDerivAt_intervalIntegral_complex hΩ hab hc hd hz).differentiableAt.differentiableWithinAt

/-! ## Section 2: The complex potential `Gc` on `strip` -/

/-- The analytic part `1 / sinh² z - 1 / z²`, extended continuously to `-1 / 3` at `z = 0`. -/
noncomputable def sinhInvDiff (z : ℂ) : ℂ :=
  if z = 0 then -(1 / 3 : ℂ) else 1 / Complex.sinh z ^ 2 - 1 / z ^ 2

/-- Complex extension of the Liouville potential `G_{α,β}` to `ℂ`. -/
noncomputable def Gc (α β : ℝ) (z : ℂ) : ℂ :=
  (((α ^ 2 - 1 / 4 : ℝ) : ℂ)) * sinhInvDiff z -
    (((β ^ 2 - 1 / 4 : ℝ) : ℂ)) / Complex.cosh z ^ 2

lemma Gc_ofReal (α β t : ℝ) : Gc α β (t : ℂ) = (G α β t : ℂ) := by
  unfold Gc G sinhInvDiff
  by_cases ht : t = 0
  · subst ht
    simp [Complex.cosh_zero]
    ring
  · have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp [ht, htc, Complex.ofReal_sinh, Complex.ofReal_cosh]

lemma sinhInvDiff_neg (z : ℂ) : sinhInvDiff (-z) = sinhInvDiff z := by
  unfold sinhInvDiff
  by_cases hz : z = 0
  · subst hz; simp
  · simp [hz, Complex.sinh_neg]

lemma Gc_neg (α β : ℝ) (z : ℂ) : Gc α β (-z) = Gc α β z := by
  simp [Gc, sinhInvDiff_neg, Complex.cosh_neg]

lemma sinh_ne_zero_of_mem_strip {z : ℂ} (hz : z ∈ strip) (hz0 : z ≠ 0) :
    Complex.sinh z ≠ 0 := by
  intro h
  have hexp : Complex.exp (2 * z) = 1 := by
    have hsub : Complex.exp z - Complex.exp (-z) = 0 := by
      have hdef : Complex.sinh z = (Complex.exp z - Complex.exp (-z)) / 2 := rfl
      rw [hdef] at h
      exact (div_eq_zero_iff.mp h).resolve_right (by norm_num)
    have heq : Complex.exp z = Complex.exp (-z) := sub_eq_zero.mp hsub
    calc Complex.exp (2 * z) = Complex.exp z * Complex.exp z := by
          rw [two_mul, Complex.exp_add]
      _ = Complex.exp z * Complex.exp (-z) := by rw [← heq]
      _ = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [Complex.exp_eq_one_iff] at hexp
  obtain ⟨k, hk⟩ := hexp
  have him : z.im = k * Real.pi := by
    have := congr_arg Complex.im hk
    simp [Complex.mul_im] at this
    linarith
  have hre : z.re = 0 := by
    have := congr_arg Complex.re hk
    simp [Complex.mul_re] at this
    linarith
  have hk0 : k = 0 := by
    simp only [strip, Set.mem_ofPred_eq] at hz
    rw [him, abs_mul, abs_of_pos Real.pi_pos] at hz
    have h1 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have h2 : |k| < 1 := by exact_mod_cast h1
    rw [abs_lt] at h2; omega
  apply hz0
  apply Complex.ext
  · simp [hre]
  · simp [him, hk0]

lemma cosh_ne_zero_of_mem_strip {z : ℂ} (hz : z ∈ strip) :
    Complex.cosh z ≠ 0 := by
  intro h
  have hexp : Complex.exp (2 * z + Real.pi * Complex.I) = 1 := by
    have hadd : Complex.exp z + Complex.exp (-z) = 0 := by
      have hdef : Complex.cosh z = (Complex.exp z + Complex.exp (-z)) / 2 := rfl
      rw [hdef] at h
      exact (div_eq_zero_iff.mp h).resolve_right (by norm_num)
    have heq : Complex.exp z = -Complex.exp (-z) := eq_neg_of_add_eq_zero_left hadd
    rw [Complex.exp_add, Complex.exp_pi_mul_I, two_mul, Complex.exp_add]
    calc Complex.exp z * Complex.exp z * (-1)
        = Complex.exp z * (-Complex.exp (-z)) * (-1) := by rw [← heq]
      _ = Complex.exp z * Complex.exp (-z) := by ring
      _ = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [Complex.exp_eq_one_iff] at hexp
  obtain ⟨k, hk⟩ := hexp
  have him : 2 * z.im + Real.pi = k * (2 * Real.pi) := by
    have := congr_arg Complex.im hk
    simp [Complex.mul_im, Complex.add_im] at this
    linarith
  simp only [strip, Set.mem_ofPred_eq] at hz
  have him2 : |2 * z.im| < Real.pi := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h1 : |(2 * (k : ℝ) - 1) * Real.pi| < Real.pi := by
    have : (2 * (k : ℝ) - 1) * Real.pi = 2 * z.im := by linarith
    rwa [this]
  rw [abs_mul, abs_of_pos Real.pi_pos] at h1
  have h2 : |2 * (k : ℝ) - 1| < 1 := by nlinarith [Real.pi_pos]
  have h3 : |2 * k - 1| < 1 := by exact_mod_cast h2
  rw [abs_lt] at h3; omega

lemma norm_sinh_sub_taylor_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.sinh z - (z + z ^ 3 / 6)‖ ≤ ‖z‖ ^ 4 := by
  have h1 := Complex.exp_bound (x := z) (n := 4) hz (by norm_num)
  have h2 := Complex.exp_bound (x := -z) (n := 4) (by simpa using hz) (by norm_num)
  have hsum1 : ∑ m ∈ Finset.range 4, z ^ m / (m.factorial : ℂ) =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hsum2 : ∑ m ∈ Finset.range 4, (-z) ^ m / (m.factorial : ℂ) =
      1 - z + z ^ 2 / 2 - z ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  rw [hsum1] at h1
  rw [hsum2] at h2
  have hdiff : Complex.sinh z - (z + z ^ 3 / 6) =
      ((Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6)) -
       (Complex.exp (-z) - (1 - z + z ^ 2 / 2 - z ^ 3 / 6))) / 2 := by
    change (Complex.exp z - Complex.exp (-z)) / 2 - (z + z ^ 3 / 6) = _
    ring
  rw [hdiff, norm_div, Complex.norm_ofNat]
  have hconst : ((Nat.succ 4 : ℕ) : ℝ) * (((Nat.factorial 4 : ℕ) : ℝ) * (4 : ℝ))⁻¹ ≤ 1 := by
    norm_num [Nat.factorial]
  have h1' : ‖Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6)‖ ≤ ‖z‖ ^ 4 :=
    h1.trans (mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) 4) hconst)
  have h2' : ‖Complex.exp (-z) - (1 - z + z ^ 2 / 2 - z ^ 3 / 6)‖ ≤ ‖z‖ ^ 4 := by
    simpa using h2.trans (mul_le_of_le_one_right (pow_nonneg (norm_nonneg (-z)) 4) hconst)
  calc ‖(Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6)) -
        (Complex.exp (-z) - (1 - z + z ^ 2 / 2 - z ^ 3 / 6))‖ / 2
      ≤ (‖Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6)‖ +
         ‖Complex.exp (-z) - (1 - z + z ^ 2 / 2 - z ^ 3 / 6)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (‖z‖ ^ 4 + ‖z‖ ^ 4) / 2 := by gcongr
    _ = ‖z‖ ^ 4 := by ring

lemma continuousAt_sinhInvDiff_zero : ContinuousAt sinhInvDiff 0 := by
  rw [continuousAt_iff_punctured_nhds, sinhInvDiff, if_pos rfl]
  have h1 : Tendsto (fun z : ℂ => (Complex.sinh z - z) / z ^ 3) (𝓝[≠] 0) (𝓝 (1 / 6 : ℂ)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min 1 ε, lt_min zero_lt_one hε, fun z hz hdist => ?_⟩
    have hz0 : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
    have hzn : ‖z‖ < min 1 ε := by simpa [dist_eq_norm] using hdist
    have hzn1 : ‖z‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hzn (min_le_left _ _))
    have hznε : ‖z‖ < ε := lt_of_lt_of_le hzn (min_le_right _ _)
    rw [dist_eq_norm]
    have heq : (Complex.sinh z - z) / z ^ 3 - 1 / 6 =
        (Complex.sinh z - (z + z ^ 3 / 6)) / z ^ 3 := by
      field_simp [hz0]; ring
    rw [heq, norm_div, norm_pow]
    calc ‖Complex.sinh z - (z + z ^ 3 / 6)‖ / ‖z‖ ^ 3
        ≤ ‖z‖ ^ 4 / ‖z‖ ^ 3 := by gcongr; exact norm_sinh_sub_taylor_le hzn1
      _ = ‖z‖ := by
        have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        field_simp [ne_of_gt hzp]
      _ < ε := hznε
  have h2 : Tendsto (fun z : ℂ => Complex.sinh z / z) (𝓝[≠] 0) (𝓝 (1 : ℂ)) := by
    have hsub : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        Complex.sinh z / z = 1 + z ^ 2 * ((Complex.sinh z - z) / z ^ 3) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz0 : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
      field_simp [hz0]; ring
    rw [tendsto_congr' hsub]
    have hzero : Tendsto (fun z : ℂ => z ^ 2) (𝓝[≠] 0) (𝓝 (0 : ℂ)) := by
      simpa using ((continuous_pow 2 : Continuous fun z : ℂ => z ^ 2).continuousAt
        (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.add (hzero.mul h1)
  have h3 : Tendsto (fun z : ℂ => (Complex.sinh z + z) / z) (𝓝[≠] 0) (𝓝 (2 : ℂ)) := by
    have hsub : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (Complex.sinh z + z) / z = Complex.sinh z / z + 1 := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz0 : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
      field_simp [hz0]
    rw [tendsto_congr' hsub]
    simpa [one_add_one_eq_two] using h2.add (tendsto_const_nhds (x := (1 : ℂ)))
  have hcomb : Tendsto
      (fun z : ℂ => -((Complex.sinh z - z) / z ^ 3) * ((Complex.sinh z + z) / z) /
        (Complex.sinh z / z) ^ 2)
      (𝓝[≠] 0) (𝓝 (-(1 / 6 : ℂ) * 2 / 1 ^ 2)) :=
    ((h1.neg.mul h3).div (h2.pow 2) (by norm_num))
  have hval : -(1 / 6 : ℂ) * 2 / 1 ^ 2 = -(1 / 3 : ℂ) := by ring
  rw [hval] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (isOpen_strip.mem_nhds (mem_strip_of_real 0))] with z hz hzst
  have hz0 : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
  have hsh : Complex.sinh z ≠ 0 := sinh_ne_zero_of_mem_strip hzst hz0
  simp only [sinhInvDiff, if_neg hz0]
  field_simp [hz0, hsh]
  ring

lemma differentiableOn_sinhInvDiff : DifferentiableOn ℂ sinhInvDiff strip := by
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (isOpen_strip.mem_nhds (mem_strip_of_real 0))]
  refine ⟨?_, continuousAt_sinhInvDiff_zero⟩
  have heq : EqOn sinhInvDiff (fun z => 1 / Complex.sinh z ^ 2 - 1 / z ^ 2) (strip \ {0}) := by
    intro z hz
    simp only [sinhInvDiff, if_neg (Set.mem_singleton_iff.not.mp hz.2)]
  refine DifferentiableOn.congr ?_ heq
  intro z hz
  have hz0 : z ≠ 0 := hz.2
  have hsh : Complex.sinh z ≠ 0 := sinh_ne_zero_of_mem_strip hz.1 hz0
  exact (((differentiableAt_const 1).div (Complex.differentiable_sinh.differentiableAt.pow 2)
    (pow_ne_zero 2 hsh)).sub
    ((differentiableAt_const 1).div (differentiableAt_id.pow 2) (pow_ne_zero 2 hz0))).differentiableWithinAt

lemma differentiableOn_Gc (α β : ℝ) : DifferentiableOn ℂ (Gc α β) strip := by
  unfold Gc
  refine (differentiableOn_const _ |>.mul differentiableOn_sinhInvDiff).sub ?_
  refine (differentiableOn_const _).div (Complex.differentiable_cosh.differentiableOn.pow 2) ?_
  intro z hz
  exact pow_ne_zero 2 (cosh_ne_zero_of_mem_strip hz)

lemma norm_sinh_ge_of_re_ge_half {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    Real.exp z.re / 4 ≤ ‖Complex.sinh z‖ := by
  have hdef : Complex.sinh z = (Complex.exp z - Complex.exp (-z)) / 2 := rfl
  rw [hdef, norm_div, Complex.norm_ofNat]
  have h1 : ‖Complex.exp z‖ - ‖Complex.exp (-z)‖ ≤ ‖Complex.exp z - Complex.exp (-z)‖ :=
    norm_sub_norm_le _ _
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at h1
  have h2 : Real.exp (-z.re) ≤ Real.exp z.re / 2 := by
    rw [Real.exp_neg, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hge1 : 1 ≤ 2 * z.re := by linarith
    have hexp1 : 2 ≤ Real.exp (2 * z.re) := by
      have := Real.add_one_le_exp (2 * z.re)
      linarith
    have hmul : Real.exp z.re * Real.exp z.re = Real.exp (2 * z.re) := by
      rw [← Real.exp_add, two_mul]
    rw [inv_mul_le_iff₀ (Real.exp_pos z.re)]
    nlinarith [Real.exp_pos z.re]
  linarith

lemma norm_cosh_ge_of_re_ge_half {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    Real.exp z.re / 4 ≤ ‖Complex.cosh z‖ := by
  have hdef : Complex.cosh z = (Complex.exp z + Complex.exp (-z)) / 2 := rfl
  rw [hdef, norm_div, Complex.norm_ofNat]
  have h1 : ‖Complex.exp z‖ - ‖Complex.exp (-z)‖ ≤ ‖Complex.exp z + Complex.exp (-z)‖ := by
    have := norm_sub_norm_le (Complex.exp z) (-Complex.exp (-z))
    simpa [sub_neg_eq_add] using this
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at h1
  have h2 : Real.exp (-z.re) ≤ Real.exp z.re / 2 := by
    rw [Real.exp_neg, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hexp1 : 2 ≤ Real.exp (2 * z.re) := by
      have := Real.add_one_le_exp (2 * z.re)
      linarith
    have hmul : Real.exp z.re * Real.exp z.re = Real.exp (2 * z.re) := by
      rw [← Real.exp_add, two_mul]
    rw [inv_mul_le_iff₀ (Real.exp_pos z.re)]
    nlinarith [Real.exp_pos z.re]
  linarith

lemma norm_Gc_le_on_ball (α β : ℝ) {t : ℝ} (ht : 1 ≤ t) {z : ℂ}
    (hz : z ∈ closedBall (t : ℂ) (1 / 2)) :
    ‖Gc α β z‖ ≤ (|α ^ 2 - 1 / 4| * 20 + |β ^ 2 - 1 / 4| * 16) / t ^ 2 := by
  have hdist : ‖z - (t : ℂ)‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
  have hre : t - 1 / 2 ≤ z.re := by
    have := (Complex.abs_re_le_norm (z - (t : ℂ))).trans hdist
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    linarith [(abs_le.mp this).1]
  have hre_half : 1 / 2 ≤ z.re := by linarith
  have hre_pos : t / 2 ≤ z.re := by linarith
  have hz_norm : t / 2 ≤ ‖z‖ := hre_pos.trans (Complex.re_le_norm z)
  have hz0 : z ≠ 0 := by
    intro h; subst h; simp at hre_half; norm_num at hre_half
  have hexp_ge : t ≤ Real.exp z.re := by
    have := Real.add_one_le_exp z.re
    linarith
  have hsh : t / 4 ≤ ‖Complex.sinh z‖ :=
    (div_le_div_of_nonneg_right hexp_ge (by norm_num)).trans (norm_sinh_ge_of_re_ge_half hre_half)
  have hch : t / 4 ≤ ‖Complex.cosh z‖ :=
    (div_le_div_of_nonneg_right hexp_ge (by norm_num)).trans (norm_cosh_ge_of_re_ge_half hre_half)
  have ht_pos : 0 < t := by linarith
  have hinv_sh : ‖(1 : ℂ) / Complex.sinh z ^ 2‖ ≤ 16 / t ^ 2 := by
    rw [norm_div, norm_one, norm_pow, div_le_div_iff₀ (pow_pos (by linarith) 2) (pow_pos ht_pos 2)]
    nlinarith
  have hinv_z : ‖(1 : ℂ) / z ^ 2‖ ≤ 4 / t ^ 2 := by
    rw [norm_div, norm_one, norm_pow, div_le_div_iff₀ (pow_pos (by linarith) 2) (pow_pos ht_pos 2)]
    nlinarith
  have hinv_ch : ‖(1 : ℂ) / Complex.cosh z ^ 2‖ ≤ 16 / t ^ 2 := by
    rw [norm_div, norm_one, norm_pow, div_le_div_iff₀ (pow_pos (by linarith) 2) (pow_pos ht_pos 2)]
    nlinarith
  have hsid : ‖sinhInvDiff z‖ ≤ 20 / t ^ 2 := by
    simp only [sinhInvDiff, if_neg hz0]
    calc ‖1 / Complex.sinh z ^ 2 - 1 / z ^ 2‖
        ≤ ‖(1 : ℂ) / Complex.sinh z ^ 2‖ + ‖(1 : ℂ) / z ^ 2‖ := norm_sub_le _ _
      _ ≤ 16 / t ^ 2 + 4 / t ^ 2 := add_le_add hinv_sh hinv_z
      _ = 20 / t ^ 2 := by ring
  unfold Gc
  calc ‖(((α ^ 2 - 1 / 4 : ℝ) : ℂ)) * sinhInvDiff z -
          (((β ^ 2 - 1 / 4 : ℝ) : ℂ)) / Complex.cosh z ^ 2‖
      ≤ ‖(((α ^ 2 - 1 / 4 : ℝ) : ℂ)) * sinhInvDiff z‖ +
        ‖(((β ^ 2 - 1 / 4 : ℝ) : ℂ)) / Complex.cosh z ^ 2‖ := norm_sub_le _ _
    _ = |α ^ 2 - 1 / 4| * ‖sinhInvDiff z‖ +
        |β ^ 2 - 1 / 4| * ‖(1 : ℂ) / Complex.cosh z ^ 2‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_real,
          Real.norm_eq_abs, norm_div, norm_one, mul_one_div]
    _ ≤ |α ^ 2 - 1 / 4| * (20 / t ^ 2) + |β ^ 2 - 1 / 4| * (16 / t ^ 2) := by
        gcongr
    _ = (|α ^ 2 - 1 / 4| * 20 + |β ^ 2 - 1 / 4| * 16) / t ^ 2 := by ring

lemma norm_iteratedDeriv_Gc_le (α β : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ‖iteratedDeriv k (Gc α β) (t : ℂ)‖ ≤ C / t ^ 2 := by
  set M := |α ^ 2 - 1 / 4| * 20 + |β ^ 2 - 1 / 4| * 16
  refine ⟨(k.factorial : ℝ) * 2 ^ k * M, by positivity, fun t ht => ?_⟩
  have hsub : closedBall (t : ℂ) (1 / 2) ⊆ strip := by
    intro z hz
    simp only [strip, Set.mem_ofPred_eq]
    have hdist : ‖z - (t : ℂ)‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have him : |z.im| ≤ 1 / 2 := by
      have := (Complex.abs_im_le_norm (z - (t : ℂ))).trans hdist
      simpa using this
    linarith [Real.pi_gt_three]
  have hdiff : DiffContOnCl ℂ (Gc α β) (ball (t : ℂ) (1 / 2)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball (t : ℂ) (by norm_num)]
    exact (differentiableOn_Gc α β).mono hsub
  have hsph : ∀ z ∈ sphere (t : ℂ) (1 / 2), ‖Gc α β z‖ ≤ M / t ^ 2 := fun z hz =>
    norm_Gc_le_on_ball α β ht (sphere_subset_closedBall hz)
  have hbd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n := k)
    (by norm_num : (0 : ℝ) < 1 / 2) hdiff hsph
  calc ‖iteratedDeriv k (Gc α β) (t : ℂ)‖
      ≤ (k.factorial : ℝ) * (M / t ^ 2) / (1 / 2) ^ k := hbd
    _ = (k.factorial : ℝ) * 2 ^ k * M / t ^ 2 := by
        rw [one_div, inv_pow, div_inv_eq_mul]; ring

lemma integral_abs_G_unit_pos (α : ℝ) (β : ℤ) :
    0 < ∫ v in (0 : ℝ)..1, |G α (β : ℝ) v| := by
  have hcont : ContinuousOn (fun v : ℝ => |G α (β : ℝ) v|) (Icc 0 1) := by
    have hc : ContinuousOn (fun v : ℝ => Gc α (β : ℝ) (v : ℂ)) (Icc 0 1) :=
      ((differentiableOn_Gc α (β : ℝ)).continuousOn).comp Complex.continuous_ofReal.continuousOn
        (fun v _ => mem_strip_of_real v)
    have hnorm : ContinuousOn (fun v : ℝ => ‖Gc α (β : ℝ) (v : ℂ)‖) (Icc 0 1) :=
      continuous_norm.comp_continuousOn hc
    refine hnorm.congr fun v _ => ?_
    dsimp only
    rw [Gc_ofReal, Complex.norm_real, Real.norm_eq_abs]
  have hne : ∃ v ∈ Icc (0 : ℝ) 1, 0 < |G α (β : ℝ) v| := by
    by_cases h0 : G α (β : ℝ) 0 ≠ 0
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, abs_pos.mpr h0⟩
    · push Not at h0
      refine ⟨1, ⟨zero_le_one, le_rfl⟩, abs_pos.mpr ?_⟩
      have hb_ne : ((β : ℝ) ^ 2 - 1 / 4) ≠ 0 := by
        intro hb
        have h4 : (4 : ℝ) * (β : ℝ) ^ 2 = 1 := by linarith
        have h4z : 4 * β ^ 2 = 1 := by exact_mod_cast h4
        have hmod := congr_arg (· % 4) h4z
        omega
      have ha_eq : α ^ 2 - 1 / 4 = -3 * ((β : ℝ) ^ 2 - 1 / 4) := by
        simp [G] at h0
        linarith
      have hG1 : G α (β : ℝ) 1 =
          -((β : ℝ) ^ 2 - 1 / 4) * (3 * (1 / Real.sinh 1 ^ 2 - 1) + 1 / Real.cosh 1 ^ 2) := by
        simp only [G, one_ne_zero, if_false, one_pow, div_one, ha_eq]
        ring
      rw [hG1]
      refine mul_ne_zero (neg_ne_zero.mpr hb_ne) ?_
      have he : (2.7 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9
        linarith
      have he_inv : Real.exp (-1) < 0.4 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith
      have hsh1 : (1.15 : ℝ) < Real.sinh 1 := by
        rw [Real.sinh_eq]; linarith
      have hch1 : (1.35 : ℝ) < Real.cosh 1 := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-1)]
      have hsh_inv : 1 / Real.sinh 1 ^ 2 < 0.76 := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      have hch_inv : 1 / Real.cosh 1 ^ 2 < 0.55 := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      linarith
  obtain ⟨v₀, hv₀, hv₀_pos⟩ := hne
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun _ => abs_nonneg _)
    (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).mpr (by
      -- Use continuity at v₀ to get an open subinterval of (0, 1) where |G| > 0
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hcont v₀ hv₀ (|G α (β : ℝ) v₀| / 2)
        (half_pos hv₀_pos)
      have hpos_on : ∀ v ∈ Icc (0 : ℝ) 1, |v - v₀| < δ → 0 < |G α (β : ℝ) v| := by
        intro v hv hdv
        have := hball v hv (by simpa [Real.dist_eq] using hdv)
        rw [Real.dist_eq] at this
        linarith [(abs_lt.mp this).1]
      -- Find a nonempty open interval (a', b') ⊆ Ioc 0 1 ∩ {v | |v - v₀| < δ}
      by_cases hv1 : v₀ < 1
      · set b' := min 1 (v₀ + δ / 2)
        have hlt : v₀ < b' := lt_min hv1 (by linarith)
        have hsub : Ioo v₀ b' ⊆ Function.support (fun v => |G α (β : ℝ) v|) ∩ Ioc 0 1 := by
          intro v hv
          refine ⟨ne_of_gt (hpos_on v ⟨by linarith [hv₀.1, hv.1], by linarith [hv.2, min_le_left 1 (v₀ + δ / 2)]⟩ ?_),
            ⟨by linarith [hv₀.1, hv.1], by linarith [hv.2, min_le_left 1 (v₀ + δ / 2)]⟩⟩
          rw [abs_lt]
          constructor <;> linarith [hv.1, hv.2, min_le_right 1 (v₀ + δ / 2)]
        calc (0 : ENNReal) < volume (Ioo v₀ b') := by simp [Real.volume_Ioo, sub_pos.mpr hlt]
          _ ≤ _ := measure_mono hsub
      · have hv1' : v₀ = 1 := le_antisymm hv₀.2 (not_lt.mp hv1)
        set a' := max 0 (1 - δ / 2)
        have hlt : a' < 1 := max_lt zero_lt_one (by linarith)
        have hsub : Ioo a' 1 ⊆ Function.support (fun v => |G α (β : ℝ) v|) ∩ Ioc 0 1 := by
          intro v hv
          refine ⟨ne_of_gt (hpos_on v ⟨by linarith [hv.1, le_max_left 0 (1 - δ / 2)], le_of_lt hv.2⟩ ?_),
            ⟨by linarith [hv.1, le_max_left 0 (1 - δ / 2)], le_of_lt hv.2⟩⟩
          rw [hv1', abs_lt]
          constructor <;> linarith [hv.1, hv.2, le_max_right 0 (1 - δ / 2)]
        calc (0 : ENNReal) < volume (Ioo a' 1) := by simp [Real.volume_Ioo, sub_pos.mpr hlt]
          _ ≤ _ := measure_mono hsub)

/-! ## Section 3: Holomorphic coefficients `bCoeff` and `aCoeff` -/

/-- The even holomorphic coefficient `b_m(z)` from Brandolini–Gigante Lemma 1.1, written via
parametric `[0, 1]` integrals so that holomorphy on `strip` is immediate with no removable
singularity at `z = 0`. -/
noncomputable def bCoeff (α β : ℝ) : ℕ → ℂ → ℂ
  | 0, _ => ((2 ^ α * Real.Gamma (α + 1) : ℝ) : ℂ)
  | m + 1, z =>
    -(1 / 2 : ℂ) * ∫ u in (0 : ℝ)..1,
      ((u : ℂ) ^ m) *
        (deriv (deriv (bCoeff α β m)) ((u : ℂ) * z) +
          (1 - 2 * (α : ℂ)) *
            (∫ v in (0 : ℝ)..1, deriv (deriv (bCoeff α β m)) ((v : ℂ) * ((u : ℂ) * z))) -
          Gc α β ((u : ℂ) * z) * bCoeff α β m ((u : ℂ) * z))

/-- The Brandolini–Gigante coefficient `a_m(z) = z^m b_m(z)`. -/
noncomputable def aCoeff (α β : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  z ^ m * bCoeff α β m z

lemma aCoeff_zero (α β : ℝ) (z : ℂ) :
    aCoeff α β 0 z = ((2 ^ α * Real.Gamma (α + 1) : ℝ) : ℂ) := by
  simp [aCoeff, bCoeff]

lemma deriv_even_odd {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f strip)
    (heven : ∀ z ∈ strip, f (-z) = f z) {z : ℂ} (hz : z ∈ strip) :
    deriv f (-z) = -deriv f z := by
  have h1 : HasDerivAt (fun w => f (-w)) (deriv f (-z) * (-1)) z := by
    have hd : HasDerivAt f (deriv f (-z)) (-z) :=
      (hf.differentiableAt (isOpen_strip.mem_nhds (neg_mem_strip hz))).hasDerivAt
    exact hd.comp z (hasDerivAt_neg z)
  have h2 : HasDerivAt f (deriv f z) z :=
    (hf.differentiableAt (isOpen_strip.mem_nhds hz)).hasDerivAt
  have heq : (fun w => f (-w)) =ᶠ[𝓝 z] f := by
    filter_upwards [isOpen_strip.mem_nhds hz] with w hw
    exact heven w hw
  have h3 : HasDerivAt (fun w => f (-w)) (deriv f z) z := h2.congr_of_eventuallyEq heq
  have := h1.unique h3
  linear_combination -this

lemma deriv2_even {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f strip)
    (heven : ∀ z ∈ strip, f (-z) = f z) {z : ℂ} (hz : z ∈ strip) :
    deriv (deriv f) (-z) = deriv (deriv f) z := by
  have hfd : DifferentiableOn ℂ (deriv f) strip := hf.deriv isOpen_strip
  have h1 : HasDerivAt (fun w => deriv f (-w)) (deriv (deriv f) (-z) * (-1)) z := by
    have hd : HasDerivAt (deriv f) (deriv (deriv f) (-z)) (-z) :=
      (hfd.differentiableAt (isOpen_strip.mem_nhds (neg_mem_strip hz))).hasDerivAt
    exact hd.comp z (hasDerivAt_neg z)
  have h2 : HasDerivAt (fun w => -deriv f w) (-deriv (deriv f) z) z :=
    ((hfd.differentiableAt (isOpen_strip.mem_nhds hz)).hasDerivAt).neg
  have heq : (fun w => deriv f (-w)) =ᶠ[𝓝 z] (fun w => -deriv f w) := by
    filter_upwards [isOpen_strip.mem_nhds hz] with w hw
    exact deriv_even_odd hf heven hw
  have h3 : HasDerivAt (fun w => deriv f (-w)) (-deriv (deriv f) z) z :=
    h2.congr_of_eventuallyEq heq
  have := h1.unique h3
  linear_combination -this

lemma differentiableOn_bCoeff_and_even (α β : ℝ) :
    ∀ m : ℕ, DifferentiableOn ℂ (bCoeff α β m) strip ∧
      ∀ z ∈ strip, bCoeff α β m (-z) = bCoeff α β m z := by
  intro m
  induction m with
  | zero =>
    exact ⟨differentiableOn_const _, fun _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨hdiff_m, heven_m⟩ := ih
    have hdiff_d1 : DifferentiableOn ℂ (deriv (bCoeff α β m)) strip := hdiff_m.deriv isOpen_strip
    have hdiff_d2 : DifferentiableOn ℂ (deriv (deriv (bCoeff α β m))) strip :=
      hdiff_d1.deriv isOpen_strip
    -- Step 1: `g(w) = ∫ v in 0..1, b_m'' (v * w)` is holomorphic on `strip` and even
    let g : ℂ → ℂ := fun w => ∫ v in (0 : ℝ)..1, deriv (deriv (bCoeff α β m)) ((v : ℂ) * w)
    have hmul_cont : Continuous (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) :=
      (Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst
    have hmul_maps : MapsTo (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) (strip ×ˢ Icc (0 : ℝ) 1) strip :=
      fun p hp => smul_mem_strip hp.1 hp.2.1 hp.2.2
    have hg_diff : DifferentiableOn ℂ g strip := by
      refine differentiableOn_intervalIntegral_complex isOpen_strip zero_le_one ?_ ?_
      · exact hdiff_d2.continuousOn.comp hmul_cont.continuousOn hmul_maps
      · intro v hv
        exact hdiff_d2.comp (differentiableOn_const _ |>.mul differentiableOn_id)
          (fun w hw => smul_mem_strip hw hv.1 hv.2)
    have hg_even : ∀ w ∈ strip, g (-w) = g w := by
      intro w hw
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le zero_le_one] at hv
      have hvw : (v : ℂ) * w ∈ strip := smul_mem_strip hw hv.1 hv.2
      rw [mul_neg]
      exact deriv2_even hdiff_m heven_m hvw
    -- Step 2: `H(w) = b_m''(w) + (1 - 2α) g(w) - Gc(w) b_m(w)` is holomorphic on `strip` and even
    let H : ℂ → ℂ := fun w =>
      deriv (deriv (bCoeff α β m)) w + (1 - 2 * (α : ℂ)) * g w - Gc α β w * bCoeff α β m w
    have hH_diff : DifferentiableOn ℂ H strip :=
      (hdiff_d2.add (differentiableOn_const _ |>.mul hg_diff)).sub
        ((differentiableOn_Gc α β).mul hdiff_m)
    have hH_even : ∀ w ∈ strip, H (-w) = H w := by
      intro w hw
      simp only [H, deriv2_even hdiff_m heven_m hw, hg_even w hw, Gc_neg, heven_m w hw]
    -- Step 3: `b_{m+1}(z) = -(1/2) ∫ u in 0..1, u^m H(u * z)` is holomorphic on `strip` and even
    have hdiff_succ : DifferentiableOn ℂ (bCoeff α β (m + 1)) strip := by
      refine differentiableOn_const _ |>.mul ?_
      refine differentiableOn_intervalIntegral_complex isOpen_strip zero_le_one ?_ ?_
      · have hc1 : ContinuousOn (fun p : ℂ × ℝ => ((p.2 : ℂ) ^ m)) (strip ×ˢ Icc (0 : ℝ) 1) :=
          ((Complex.continuous_ofReal.comp continuous_snd).pow m).continuousOn
        have hc2 : ContinuousOn (fun p : ℂ × ℝ => H ((p.2 : ℂ) * p.1)) (strip ×ˢ Icc (0 : ℝ) 1) :=
          hH_diff.continuousOn.comp hmul_cont.continuousOn hmul_maps
        exact hc1.mul hc2
      · intro u hu
        exact differentiableOn_const _ |>.mul
          (hH_diff.comp (differentiableOn_const _ |>.mul differentiableOn_id)
            (fun z hz => smul_mem_strip hz hu.1 hu.2))
    have heven_succ : ∀ z ∈ strip, bCoeff α β (m + 1) (-z) = bCoeff α β (m + 1) z := by
      intro z hz
      simp only [bCoeff]
      congr 1
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have huz : (u : ℂ) * z ∈ strip := smul_mem_strip hz hu.1 hu.2
      rw [mul_neg]
      exact congr_arg (((u : ℂ) ^ m) * ·) (hH_even _ huz)
    exact ⟨hdiff_succ, heven_succ⟩

lemma differentiableOn_bCoeff (α β : ℝ) (m : ℕ) : DifferentiableOn ℂ (bCoeff α β m) strip :=
  (differentiableOn_bCoeff_and_even α β m).1

lemma bCoeff_even (α β : ℝ) (m : ℕ) {z : ℂ} (hz : z ∈ strip) :
    bCoeff α β m (-z) = bCoeff α β m z :=
  (differentiableOn_bCoeff_and_even α β m).2 z hz

lemma differentiableOn_aCoeff (α β : ℝ) (m : ℕ) : DifferentiableOn ℂ (aCoeff α β m) strip :=
  (differentiableOn_id.pow m).mul (differentiableOn_bCoeff α β m)

/-- For an even holomorphic function `f` on `strip` and `s > 0`,
`∫ v in 0..1, f''(v * s) = f'(s) / s`. -/
lemma integral_deriv2_eq_deriv_div {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f strip)
    (heven : ∀ z ∈ strip, f (-z) = f z) {s : ℝ} (hs : 0 < s) :
    (∫ v in (0 : ℝ)..1, deriv (deriv f) ((v : ℂ) * (s : ℂ))) = deriv f (s : ℂ) / (s : ℂ) := by
  have hfd : DifferentiableOn ℂ (deriv f) strip := hf.deriv isOpen_strip
  have hfd2 : DifferentiableOn ℂ (deriv (deriv f)) strip := hfd.deriv isOpen_strip
  have h0 : deriv f 0 = 0 := by
    have := deriv_even_odd hf heven (mem_strip_of_real 0)
    simp only [Complex.ofReal_zero, neg_zero] at this
    have h2 : (2 : ℂ) * deriv f 0 = 0 := by linear_combination this
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hhas : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => deriv f ((x : ℂ) * (s : ℂ)))
        (deriv (deriv f) ((v : ℂ) * (s : ℂ)) * (s : ℂ)) v := by
    intro v hv
    rw [Set.uIcc_of_le zero_le_one] at hv
    have hmem : (v : ℂ) * (s : ℂ) ∈ strip := smul_mem_strip (mem_strip_of_real s) hv.1 hv.2
    have h1 : HasDerivAt (deriv f) (deriv (deriv f) ((v * s : ℝ) : ℂ)) ((v * s : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul]
      exact (hfd.differentiableAt (isOpen_strip.mem_nhds hmem)).hasDerivAt
    have h1r : HasDerivAt (fun x : ℝ => deriv f ((x * s : ℝ) : ℂ))
        (deriv (deriv f) ((v : ℂ) * (s : ℂ)) * (s : ℂ)) v := by
      have hof : HasDerivAt (fun y : ℝ => deriv f (y : ℂ))
          (deriv (deriv f) ((v * s : ℝ) : ℂ)) (v * s) := h1.comp_ofReal
      have hmul : HasDerivAt (fun x : ℝ => x * s) (1 * s) v := (hasDerivAt_id v).mul_const s
      have hcomp := hof.scomp v hmul
      simpa [Function.comp_def, one_mul, Complex.real_smul, Complex.ofReal_mul, mul_comm] using hcomp
    simpa [Complex.ofReal_mul] using h1r
  have hint : IntervalIntegrable (fun v : ℝ => deriv (deriv f) ((v : ℂ) * (s : ℂ)) * (s : ℂ))
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    have hc : ContinuousOn (fun v : ℝ => deriv (deriv f) ((v : ℂ) * (s : ℂ))) (Icc 0 1) :=
      hfd2.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
        (fun v hv => smul_mem_strip (mem_strip_of_real s) hv.1 hv.2)
    exact hc.mul continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hhas hint
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, h0, sub_zero] at hftc
  rw [intervalIntegral.integral_mul_const] at hftc
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
  rw [eq_div_iff hsc]
  exact hftc

/-- Brandolini–Gigante recurrence (1.1) on `(0, ∞)`:
`a_m''(t) + ((1 - 2α - 2m) / t) a_m'(t) + ((2αm + m^2) / t^2 - G(t)) a_m(t) + 2 a_{m+1}'(t) = 0`. -/
lemma aCoeff_recurrence (α β : ℝ) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (aCoeff α β m)) (t : ℂ) +
      ((1 - 2 * (α : ℂ) - 2 * (m : ℂ)) / (t : ℂ)) * deriv (aCoeff α β m) (t : ℂ) +
      (((2 * (α : ℂ) * (m : ℂ) + (m : ℂ) ^ 2) / (t : ℂ) ^ 2) - Gc α β (t : ℂ)) *
        aCoeff α β m (t : ℂ) +
      2 * deriv (aCoeff α β (m + 1)) (t : ℂ) = 0 := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  have hbm_diff := differentiableOn_bCoeff α β m
  have hbm_even : ∀ z ∈ strip, bCoeff α β m (-z) = bCoeff α β m z := fun _ hz => bCoeff_even α β m hz
  have hbm_d1 := hbm_diff.deriv isOpen_strip
  have hbm_d2 := hbm_d1.deriv isOpen_strip
  -- Express `a_{m+1}(x)` for `x > 0` as `-(1/2) ∫ s in 0..x, s^m H(s)`
  let g : ℂ → ℂ := fun w => ∫ v in (0 : ℝ)..1, deriv (deriv (bCoeff α β m)) ((v : ℂ) * w)
  let H : ℂ → ℂ := fun w =>
    deriv (deriv (bCoeff α β m)) w + (1 - 2 * (α : ℂ)) * g w - Gc α β w * bCoeff α β m w
  have hg_cont : ContinuousOn g strip := by
    have hmul_cont : Continuous (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) :=
      (Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst
    have hmul_maps : MapsTo (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) (strip ×ˢ Icc (0 : ℝ) 1) strip :=
      fun p hp => smul_mem_strip hp.1 hp.2.1 hp.2.2
    exact (differentiableOn_intervalIntegral_complex
      (F := fun w v => deriv (deriv (bCoeff α β m)) ((v : ℂ) * w)) isOpen_strip zero_le_one
      (hbm_d2.continuousOn.comp hmul_cont.continuousOn hmul_maps)
      (fun v hv => hbm_d2.comp (differentiableOn_const _ |>.mul differentiableOn_id)
        (fun w hw => smul_mem_strip hw hv.1 hv.2))).continuousOn
  have hH_cont : ContinuousOn H strip :=
    (hbm_d2.continuousOn.add (continuousOn_const.mul hg_cont)).sub
      ((differentiableOn_Gc α β).continuousOn.mul hbm_diff.continuousOn)
  -- For `x > 0`, `aCoeff α β (m + 1) x = -(1/2) ∫ s in 0..x, (s:ℂ)^m * H s`
  have ha_eq : ∀ x : ℝ, 0 < x →
      aCoeff α β (m + 1) (x : ℂ) = -(1 / 2 : ℂ) * ∫ s in (0 : ℝ)..x, ((s : ℂ) ^ m) * H (s : ℂ) := by
    intro x hx
    simp only [aCoeff, bCoeff]
    have hcomp := intervalIntegral.integral_comp_mul_right
      (f := fun s : ℝ => ((s : ℂ) ^ m) * H (s : ℂ)) (a := (0 : ℝ)) (b := 1) (ne_of_gt hx)
    simp only [zero_mul, one_mul] at hcomp
    -- `∫ u in 0..1, ((u * x : ℝ) : ℂ)^m * H ((u * x : ℝ) : ℂ) = x⁻¹ • ∫ s in 0..x, ...`
    have hsub : (∫ u in (0 : ℝ)..1, ((u : ℂ) ^ m) * H ((u : ℂ) * (x : ℂ))) =
        ((x : ℂ) ^ (m + 1))⁻¹ * ∫ s in (0 : ℝ)..x, ((s : ℂ) ^ m) * H (s : ℂ) := by
      have h1 : ∀ u : ℝ, ((u * x : ℝ) : ℂ) ^ m * H ((u * x : ℝ) : ℂ) =
          (x : ℂ) ^ m * (((u : ℂ) ^ m) * H ((u : ℂ) * (x : ℂ))) := by
        intro u; push_cast; rw [mul_pow]; ring
      have h2 : (∫ u in (0 : ℝ)..1, ((u * x : ℝ) : ℂ) ^ m * H ((u * x : ℝ) : ℂ)) =
          (x : ℂ) ^ m * ∫ u in (0 : ℝ)..1, ((u : ℂ) ^ m) * H ((u : ℂ) * (x : ℂ)) := by
        simp_rw [h1, intervalIntegral.integral_const_mul]
      rw [h2] at hcomp
      rw [Complex.real_smul] at hcomp
      have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
      have hxm : (x : ℂ) ^ m ≠ 0 := pow_ne_zero m hxc
      calc (∫ u in (0 : ℝ)..1, ((u : ℂ) ^ m) * H ((u : ℂ) * (x : ℂ)))
          = ((x : ℂ) ^ m)⁻¹ * ((x : ℂ) ^ m * ∫ u in (0 : ℝ)..1, ((u : ℂ) ^ m) * H ((u : ℂ) * (x : ℂ))) := by
            rw [inv_mul_cancel_left₀ hxm]
        _ = ((x : ℂ) ^ m)⁻¹ * ((x⁻¹ : ℝ) * ∫ s in (0 : ℝ)..x, ((s : ℂ) ^ m) * H (s : ℂ)) := by
            rw [hcomp]
        _ = ((x : ℂ) ^ (m + 1))⁻¹ * ∫ s in (0 : ℝ)..x, ((s : ℂ) ^ m) * H (s : ℂ) := by
            push_cast; rw [pow_succ, mul_inv, mul_assoc]
    rw [← mul_assoc, mul_comm ((x : ℂ) ^ (m + 1)) (-(1 / 2 : ℂ)), mul_assoc, hsub, ← mul_assoc]
    have hxm1 : (x : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (Complex.ofReal_ne_zero.mpr (ne_of_gt hx))
    rw [mul_assoc (-(1 / 2 : ℂ)), mul_inv_cancel_left₀ hxm1]
  -- Differentiate `x ↦ aCoeff α β (m + 1) (x : ℂ)` at `t > 0`
  have hd_left : HasDerivAt (fun x : ℝ => aCoeff α β (m + 1) (x : ℂ))
      (deriv (aCoeff α β (m + 1)) (t : ℂ)) t :=
    ((differentiableOn_aCoeff α β (m + 1)).differentiableAt
      (isOpen_strip.mem_nhds (mem_strip_of_real t))).hasDerivAt.comp_ofReal
  have hd_right : HasDerivAt (fun x : ℝ => -(1 / 2 : ℂ) * ∫ s in (0 : ℝ)..x, ((s : ℂ) ^ m) * H (s : ℂ))
      (-(1 / 2 : ℂ) * (((t : ℂ) ^ m) * H (t : ℂ))) t := by
    have hcont_int : Continuous (fun s : ℝ => ((s : ℂ) ^ m) * H (s : ℂ)) := by
      have hcH : Continuous (fun s : ℝ => H (s : ℂ)) :=
        hH_cont.comp_continuous Complex.continuous_ofReal mem_strip_of_real
      exact (Complex.continuous_ofReal.pow m).mul hcH
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hcont_int.intervalIntegrable 0 t)
      (hcont_int.stronglyMeasurableAtFilter volume (𝓝 t))
      hcont_int.continuousAt
    exact hftc.const_mul (-(1 / 2 : ℂ))
  have heq_nhds : (fun x : ℝ => aCoeff α β (m + 1) (x : ℂ)) =ᶠ[𝓝 t]
      (fun x : ℝ => -(1 / 2 : ℂ) * ∫ s in (0 : ℝ)..x, ((s : ℂ) ^ m) * H (s : ℂ)) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact ha_eq x hx
  have hda_succ : deriv (aCoeff α β (m + 1)) (t : ℂ) = -(1 / 2 : ℂ) * (((t : ℂ) ^ m) * H (t : ℂ)) :=
    hd_left.unique (hd_right.congr_of_eventuallyEq heq_nhds)
  -- Express `a_m'` and `a_m''` in terms of `b_m`, `b_m'`, `b_m''`
  have hda1 : deriv (aCoeff α β m) (t : ℂ) =
      (m : ℂ) * (t : ℂ) ^ (m - 1) * bCoeff α β m (t : ℂ) +
      (t : ℂ) ^ m * deriv (bCoeff α β m) (t : ℂ) := by
    have h1 : HasDerivAt (fun z => z ^ m) ((m : ℂ) * (t : ℂ) ^ (m - 1)) (t : ℂ) :=
      hasDerivAt_pow m (t : ℂ)
    have h2 : HasDerivAt (bCoeff α β m) (deriv (bCoeff α β m) (t : ℂ)) (t : ℂ) :=
      (hbm_diff.differentiableAt (isOpen_strip.mem_nhds (mem_strip_of_real t))).hasDerivAt
    exact (h1.mul h2).deriv
  have hda1_nhds : ∀ᶠ z in 𝓝 (t : ℂ), deriv (aCoeff α β m) z =
      (m : ℂ) * z ^ (m - 1) * bCoeff α β m z + z ^ m * deriv (bCoeff α β m) z := by
    filter_upwards [isOpen_strip.mem_nhds (mem_strip_of_real t)] with z hz
    have h1 : HasDerivAt (fun w => w ^ m) ((m : ℂ) * z ^ (m - 1)) z := hasDerivAt_pow m z
    have h2 : HasDerivAt (bCoeff α β m) (deriv (bCoeff α β m) z) z :=
      (hbm_diff.differentiableAt (isOpen_strip.mem_nhds hz)).hasDerivAt
    exact (h1.mul h2).deriv
  have hda2 : deriv (deriv (aCoeff α β m)) (t : ℂ) =
      (m : ℂ) * ((m - 1 : ℕ) : ℂ) * (t : ℂ) ^ (m - 2) * bCoeff α β m (t : ℂ) +
      2 * (m : ℂ) * (t : ℂ) ^ (m - 1) * deriv (bCoeff α β m) (t : ℂ) +
      (t : ℂ) ^ m * deriv (deriv (bCoeff α β m)) (t : ℂ) := by
    have h1 : HasDerivAt (fun z => (m : ℂ) * z ^ (m - 1))
        ((m : ℂ) * (((m - 1 : ℕ) : ℂ) * (t : ℂ) ^ (m - 1 - 1))) (t : ℂ) :=
      (hasDerivAt_pow (m - 1) (t : ℂ)).const_mul (m : ℂ)
    have h2 : HasDerivAt (bCoeff α β m) (deriv (bCoeff α β m) (t : ℂ)) (t : ℂ) :=
      (hbm_diff.differentiableAt (isOpen_strip.mem_nhds (mem_strip_of_real t))).hasDerivAt
    have h3 : HasDerivAt (fun z => z ^ m) ((m : ℂ) * (t : ℂ) ^ (m - 1)) (t : ℂ) :=
      hasDerivAt_pow m (t : ℂ)
    have h4 : HasDerivAt (deriv (bCoeff α β m)) (deriv (deriv (bCoeff α β m)) (t : ℂ)) (t : ℂ) :=
      (hbm_d1.differentiableAt (isOpen_strip.mem_nhds (mem_strip_of_real t))).hasDerivAt
    have htot := ((h1.mul h2).add (h3.mul h4)).congr_of_eventuallyEq hda1_nhds
    rw [htot.deriv, Nat.sub_sub]
    ring
  -- Substitute `g(t) = b_m'(t) / t` and simplify algebraically (case split `m = 0`, `m = 1`, `m ≥ 2`)
  have hgt : g (t : ℂ) = deriv (bCoeff α β m) (t : ℂ) / (t : ℂ) :=
    integral_deriv2_eq_deriv_div hbm_diff hbm_even ht
  rw [hda_succ, hda2, hda1]
  simp only [H, aCoeff, hgt]
  rcases m with _ | m
  · simp; ring
  · rcases m with _ | m
    · simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_zero, zero_mul, mul_zero]
      field_simp [htc]; ring
    · have h1 : (t : ℂ) ^ (m + 2) = (t : ℂ) ^ m * (t : ℂ) ^ 2 := by rw [pow_add]
      have h2 : (t : ℂ) ^ (m + 1) = (t : ℂ) ^ m * (t : ℂ) := by rw [pow_succ]
      simp only [Nat.add_sub_cancel]
      rw [h1, h2]
      push_cast
      field_simp [htc]
      ring

lemma norm_iteratedDeriv_inv_le (k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    ‖iteratedDeriv k (fun z : ℂ => z⁻¹) (t : ℂ)‖ ≤ (k.factorial : ℝ) * 2 ^ (k + 1) / t := by
  have hdiff : DiffContOnCl ℂ (fun z : ℂ => z⁻¹) (ball (t : ℂ) (1 / 2)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball (t : ℂ) (by norm_num)]
    intro z hz
    have hre : t / 2 ≤ z.re := by
      have hdist : ‖z - (t : ℂ)‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
      have := (Complex.abs_re_le_norm (z - (t : ℂ))).trans hdist
      simp only [Complex.sub_re, Complex.ofReal_re] at this
      linarith [(abs_le.mp this).1]
    have hz0 : z ≠ 0 := by intro h; subst h; simp at hre; linarith
    exact (differentiableAt_id.inv hz0).differentiableWithinAt
  have hsph : ∀ z ∈ sphere (t : ℂ) (1 / 2), ‖z⁻¹‖ ≤ 2 / t := by
    intro z hz
    have hdist : ‖z - (t : ℂ)‖ ≤ 1 / 2 := by
      simpa [mem_closedBall, dist_eq_norm] using sphere_subset_closedBall hz
    have hre : t / 2 ≤ z.re := by
      have := (Complex.abs_re_le_norm (z - (t : ℂ))).trans hdist
      simp only [Complex.sub_re, Complex.ofReal_re] at this
      linarith [(abs_le.mp this).1]
    have hzn : t / 2 ≤ ‖z‖ := hre.trans (Complex.re_le_norm z)
    rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hbd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n := k)
    (by norm_num : (0 : ℝ) < 1 / 2) hdiff hsph
  calc ‖iteratedDeriv k (fun z : ℂ => z⁻¹) (t : ℂ)‖
      ≤ (k.factorial : ℝ) * (2 / t) / (1 / 2) ^ k := hbd
    _ = (k.factorial : ℝ) * 2 ^ (k + 1) / t := by
        rw [one_div, inv_pow, div_inv_eq_mul, pow_succ]; ring

lemma norm_iteratedDeriv_inv_sq_le (k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    ‖iteratedDeriv k (fun z : ℂ => (z ^ 2)⁻¹) (t : ℂ)‖ ≤ (k.factorial : ℝ) * 2 ^ (k + 2) / t ^ 2 := by
  have hdiff : DiffContOnCl ℂ (fun z : ℂ => (z ^ 2)⁻¹) (ball (t : ℂ) (1 / 2)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball (t : ℂ) (by norm_num)]
    intro z hz
    have hre : t / 2 ≤ z.re := by
      have hdist : ‖z - (t : ℂ)‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
      have := (Complex.abs_re_le_norm (z - (t : ℂ))).trans hdist
      simp only [Complex.sub_re, Complex.ofReal_re] at this
      linarith [(abs_le.mp this).1]
    have hz0 : z ≠ 0 := by intro h; subst h; simp at hre; linarith
    exact ((differentiableAt_id.pow 2).inv (pow_ne_zero 2 hz0)).differentiableWithinAt
  have hsph : ∀ z ∈ sphere (t : ℂ) (1 / 2), ‖(z ^ 2)⁻¹‖ ≤ 4 / t ^ 2 := by
    intro z hz
    have hdist : ‖z - (t : ℂ)‖ ≤ 1 / 2 := by
      simpa [mem_closedBall, dist_eq_norm] using sphere_subset_closedBall hz
    have hre : t / 2 ≤ z.re := by
      have := (Complex.abs_re_le_norm (z - (t : ℂ))).trans hdist
      simp only [Complex.sub_re, Complex.ofReal_re] at this
      linarith [(abs_le.mp this).1]
    have hzn : t / 2 ≤ ‖z‖ := hre.trans (Complex.re_le_norm z)
    rw [norm_inv, norm_pow, inv_eq_one_div, div_le_div_iff₀ (pow_pos (by linarith) 2) (by positivity)]
    nlinarith
  have hbd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n := k)
    (by norm_num : (0 : ℝ) < 1 / 2) hdiff hsph
  calc ‖iteratedDeriv k (fun z : ℂ => (z ^ 2)⁻¹) (t : ℂ)‖
      ≤ (k.factorial : ℝ) * (4 / t ^ 2) / (1 / 2) ^ k := hbd
    _ = (k.factorial : ℝ) * 2 ^ (k + 2) / t ^ 2 := by
        rw [one_div, inv_pow, div_inv_eq_mul, pow_succ, pow_succ]; ring

lemma differentiableOn_iteratedDeriv_complex {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) : ∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n f) U
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | n + 1 => by
    rw [iteratedDeriv_succ]
    exact (differentiableOn_iteratedDeriv_complex hU hf n).deriv hU

/-- Decay of `a_m` and all its derivatives on `[1, ∞)`: `a_m` is bounded on `[1, ∞)` and
`a_m^{(k)}(t) = O(1 / t^2)` for all `k ≥ 1`. -/
lemma aCoeff_decay (α β : ℝ) :
    ∀ m : ℕ, (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ‖aCoeff α β m (t : ℂ)‖ ≤ C) ∧
      (∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
        ‖iteratedDeriv k (aCoeff α β m) (t : ℂ)‖ ≤ C / t ^ 2) := by
  intro m
  induction m with
  | zero =>
    refine ⟨⟨‖((2 ^ α * Real.Gamma (α + 1) : ℝ) : ℂ)‖, norm_nonneg _, fun t _ => by
      simp [aCoeff_zero]⟩, fun k hk => ⟨0, le_rfl, fun t ht => ?_⟩⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hconst : aCoeff α β 0 = fun _ => ((2 ^ α * Real.Gamma (α + 1) : ℝ) : ℂ) := by
      ext z; exact aCoeff_zero α β z
    have hd0 : deriv (fun _ : ℂ => ((2 ^ α * Real.Gamma (α + 1) : ℝ) : ℂ)) = fun _ => 0 := by
      ext z; exact deriv_const z _
    rw [hconst, iteratedDeriv_succ', hd0]
    have hzero : ∀ n : ℕ, iteratedDeriv n (fun _ : ℂ => (0 : ℂ)) = fun _ => 0 := by
      intro n
      induction n with
      | zero => ext z; simp
      | succ n ihn =>
        ext z
        rw [iteratedDeriv_succ, ihn, deriv_const]
    simp
  | succ m ih =>
    obtain ⟨⟨C0, hC0_nn, hC0⟩, ih_deriv⟩ := ih
    -- First show `∀ k ≥ 1, ‖iteratedDeriv k (a_{m+1}) t‖ ≤ C / t^2` on `[1, ∞)`
    have hderiv_succ : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
        ‖iteratedDeriv k (aCoeff α β (m + 1)) (t : ℂ)‖ ≤ C / t ^ 2 := by
      intro k hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      -- Note: `2 * deriv (a_{m+1}) z = -(a_m'' + c1 * z⁻¹ * a_m' + c2 * (z^2)⁻¹ * a_m - Gc * a_m)`
      -- on the open right half-strip `{z ∈ strip | 0 < z.re}`!
      let U : Set ℂ := strip ∩ {z : ℂ | 0 < z.re}
      have hU_open : IsOpen U := isOpen_strip.inter (isOpen_lt continuous_const Complex.continuous_re)
      let c1 : ℂ := 1 - 2 * (α : ℂ) - 2 * (m : ℂ)
      let c2 : ℂ := 2 * (α : ℂ) * (m : ℂ) + (m : ℂ) ^ 2
      let rhs : ℂ → ℂ := fun z =>
        -(1 / 2 : ℂ) * (deriv (deriv (aCoeff α β m)) z +
          c1 * (z⁻¹ * deriv (aCoeff α β m) z) +
          c2 * ((z ^ 2)⁻¹ * aCoeff α β m z) -
          Gc α β z * aCoeff α β m z)
      have hdiff_am := differentiableOn_aCoeff α β m
      have hdiff_am1 := hdiff_am.deriv isOpen_strip
      have hdiff_am2 := hdiff_am1.deriv isOpen_strip
      have hinv : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) U := fun z hz =>
        (differentiableAt_id.inv (by intro h; subst h; simp [U] at hz)).differentiableWithinAt
      have hinv2 : DifferentiableOn ℂ (fun z : ℂ => (z ^ 2)⁻¹) U := fun z hz =>
        ((differentiableAt_id.pow 2).inv (pow_ne_zero 2 (by intro h; subst h; simp [U] at hz))).differentiableWithinAt
      have hdiff_rhs : DifferentiableOn ℂ rhs U :=
        differentiableOn_const _ |>.mul
          (((hdiff_am2.mono inter_subset_left).add
            (differentiableOn_const _ |>.mul (hinv.mul (hdiff_am1.mono inter_subset_left)))).add
            (differentiableOn_const _ |>.mul (hinv2.mul (hdiff_am.mono inter_subset_left))) |>.sub
            (((differentiableOn_Gc α β).mono inter_subset_left).mul (hdiff_am.mono inter_subset_left)))
      have heq_real : ∀ t : ℝ, 0 < t → deriv (aCoeff α β (m + 1)) (t : ℂ) = rhs (t : ℂ) := by
        intro t ht
        have hrec := aCoeff_recurrence α β m ht
        simp only [rhs, c1, c2, div_eq_mul_inv] at hrec ⊢
        have hrec' : deriv (aCoeff α β (m + 1)) (t : ℂ) =
            -(1 * (2 : ℂ)⁻¹) * (deriv (deriv (aCoeff α β m)) (t : ℂ) +
              (1 - 2 * (α : ℂ) - 2 * (m : ℂ)) * ((t : ℂ)⁻¹ * deriv (aCoeff α β m) (t : ℂ)) +
              (2 * (α : ℂ) * (m : ℂ) + (m : ℂ) ^ 2) * (((t : ℂ) ^ 2)⁻¹ * aCoeff α β m (t : ℂ)) -
              Gc α β (t : ℂ) * aCoeff α β m (t : ℂ)) := by
          have h2ne : (2 : ℂ) ≠ 0 := by norm_num
          apply mul_left_cancel₀ h2ne
          linear_combination hrec
        exact hrec'
      have heq_iter : ∀ (n : ℕ) (t : ℝ), 0 < t →
          iteratedDeriv n (deriv (aCoeff α β (m + 1))) (t : ℂ) = iteratedDeriv n rhs (t : ℂ) := by
        intro n
        induction n with
        | zero => intro t ht; simpa using heq_real t ht
        | succ n ihn =>
          intro t ht
          rw [iteratedDeriv_succ, iteratedDeriv_succ]
          have h1 : DifferentiableAt ℂ (iteratedDeriv n (deriv (aCoeff α β (m + 1)))) (t : ℂ) :=
            (differentiableOn_iteratedDeriv_complex isOpen_strip
              ((differentiableOn_aCoeff α β (m + 1)).deriv isOpen_strip) n).differentiableAt
              (isOpen_strip.mem_nhds (mem_strip_of_real t))
          have h2 : DifferentiableAt ℂ (iteratedDeriv n rhs) (t : ℂ) :=
            (differentiableOn_iteratedDeriv_complex hU_open hdiff_rhs n).differentiableAt
              (hU_open.mem_nhds ⟨mem_strip_of_real t, by simpa using ht⟩)
          have h1r := h1.hasDerivAt.comp_ofReal
          have h2r := h2.hasDerivAt.comp_ofReal
          have hev : (fun x : ℝ => iteratedDeriv n (deriv (aCoeff α β (m + 1))) (x : ℂ)) =ᶠ[𝓝 t]
              (fun x : ℝ => iteratedDeriv n rhs (x : ℂ)) := by
            filter_upwards [Ioi_mem_nhds ht] with x hx
            exact ihn x hx
          exact h1r.unique (h2r.congr_of_eventuallyEq hev)
      have ham_bd : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t →
          ‖iteratedDeriv i (aCoeff α β m) (t : ℂ)‖ ≤ if i = 0 then B else B / t ^ 2 := by
        intro i
        rcases i with _ | i
        · exact ⟨C0, hC0_nn, fun t ht => by simpa using hC0 t ht⟩
        · obtain ⟨B, hB_nn, hB⟩ := ih_deriv (i + 1) (Nat.succ_pos i)
          exact ⟨B, hB_nn, fun t ht => by simpa using hB t ht⟩
      choose Bam hBam_nn hBam using ham_bd
      choose BG hBG_nn hBG using norm_iteratedDeriv_Gc_le α β
      let C_tot : ℝ := (1 / 2) * (Bam (j + 2) +
        ‖c1‖ * (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((i.factorial : ℝ) * 2 ^ (i + 1)) * Bam (j - i + 1)) +
        ‖c2‖ * (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((i.factorial : ℝ) * 2 ^ (i + 2)) * Bam (j - i)) +
        (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * BG i * Bam (j - i)))
      have hC_tot_nn : 0 ≤ C_tot := by
        refine mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg (hBam_nn _) ?_) ?_) ?_)
        · exact mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ =>
            mul_nonneg (by positivity) (hBam_nn _))
        · exact mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ =>
            mul_nonneg (by positivity) (hBam_nn _))
        · exact Finset.sum_nonneg fun i _ =>
            mul_nonneg (mul_nonneg (by positivity) (hBG_nn _)) (hBam_nn _)
      refine ⟨C_tot, hC_tot_nn, fun t ht => ?_⟩
      have ht_pos : 0 < t := by linarith
      have htU : (t : ℂ) ∈ U := ⟨mem_strip_of_real t, by simpa using ht_pos⟩
      have hts : (t : ℂ) ∈ strip := mem_strip_of_real t
      rw [iteratedDeriv_succ', heq_iter j t ht_pos]
      have hcd_am : ContDiffAt ℂ j (aCoeff α β m) (t : ℂ) :=
        (hdiff_am.contDiffOn isOpen_strip).contDiffAt (isOpen_strip.mem_nhds hts) |>.of_le le_top
      have hcd_am1 : ContDiffAt ℂ j (deriv (aCoeff α β m)) (t : ℂ) :=
        (hdiff_am1.contDiffOn isOpen_strip).contDiffAt (isOpen_strip.mem_nhds hts) |>.of_le le_top
      have hcd_am2 : ContDiffAt ℂ j (deriv (deriv (aCoeff α β m))) (t : ℂ) :=
        (hdiff_am2.contDiffOn isOpen_strip).contDiffAt (isOpen_strip.mem_nhds hts) |>.of_le le_top
      have hcd_Gc : ContDiffAt ℂ j (Gc α β) (t : ℂ) :=
        ((differentiableOn_Gc α β).contDiffOn isOpen_strip).contDiffAt (isOpen_strip.mem_nhds hts) |>.of_le le_top
      have hcd_inv : ContDiffAt ℂ j (fun z : ℂ => z⁻¹) (t : ℂ) :=
        (hinv.contDiffOn hU_open).contDiffAt (hU_open.mem_nhds htU) |>.of_le le_top
      have hcd_inv2 : ContDiffAt ℂ j (fun z : ℂ => (z ^ 2)⁻¹) (t : ℂ) :=
        (hinv2.contDiffOn hU_open).contDiffAt (hU_open.mem_nhds htU) |>.of_le le_top
      -- Split `iteratedDeriv j rhs (t : ℂ)` into the 4 terms
      have hrhs_eq : iteratedDeriv j rhs (t : ℂ) =
          -(1 / 2 : ℂ) * (iteratedDeriv j (deriv (deriv (aCoeff α β m))) (t : ℂ) +
            c1 * iteratedDeriv j (fun z => z⁻¹ * deriv (aCoeff α β m) z) (t : ℂ) +
            c2 * iteratedDeriv j (fun z => (z ^ 2)⁻¹ * aCoeff α β m z) (t : ℂ) -
            iteratedDeriv j (fun z => Gc α β z * aCoeff α β m z) (t : ℂ)) := by
        simp only [rhs]
        rw [iteratedDeriv_const_mul_field]
        congr 1
        have hsub : iteratedDeriv j
            ((fun z => deriv (deriv (aCoeff α β m)) z + c1 * (z⁻¹ * deriv (aCoeff α β m) z) +
              c2 * ((z ^ 2)⁻¹ * aCoeff α β m z)) - fun z => Gc α β z * aCoeff α β m z) (t : ℂ) =
            iteratedDeriv j (fun z => deriv (deriv (aCoeff α β m)) z + c1 * (z⁻¹ * deriv (aCoeff α β m) z) +
              c2 * ((z ^ 2)⁻¹ * aCoeff α β m z)) (t : ℂ) -
            iteratedDeriv j (fun z => Gc α β z * aCoeff α β m z) (t : ℂ) :=
          iteratedDeriv_sub ((hcd_am2.add (contDiffAt_const.mul (hcd_inv.mul hcd_am1))).add
            (contDiffAt_const.mul (hcd_inv2.mul hcd_am))) (hcd_Gc.mul hcd_am)
        have hadd1 : iteratedDeriv j
            ((fun z => deriv (deriv (aCoeff α β m)) z + c1 * (z⁻¹ * deriv (aCoeff α β m) z)) +
              fun z => c2 * ((z ^ 2)⁻¹ * aCoeff α β m z)) (t : ℂ) =
            iteratedDeriv j (fun z => deriv (deriv (aCoeff α β m)) z + c1 * (z⁻¹ * deriv (aCoeff α β m) z)) (t : ℂ) +
            iteratedDeriv j (fun z => c2 * ((z ^ 2)⁻¹ * aCoeff α β m z)) (t : ℂ) :=
          iteratedDeriv_add (hcd_am2.add (contDiffAt_const.mul (hcd_inv.mul hcd_am1)))
            (contDiffAt_const.mul (hcd_inv2.mul hcd_am))
        have hadd2 : iteratedDeriv j
            (deriv (deriv (aCoeff α β m)) + fun z => c1 * (z⁻¹ * deriv (aCoeff α β m) z)) (t : ℂ) =
            iteratedDeriv j (deriv (deriv (aCoeff α β m))) (t : ℂ) +
            iteratedDeriv j (fun z => c1 * (z⁻¹ * deriv (aCoeff α β m) z)) (t : ℂ) :=
          iteratedDeriv_add hcd_am2 (contDiffAt_const.mul (hcd_inv.mul hcd_am1))
        change iteratedDeriv j ((fun z => deriv (deriv (aCoeff α β m)) z + c1 * (z⁻¹ * deriv (aCoeff α β m) z) +
              c2 * ((z ^ 2)⁻¹ * aCoeff α β m z)) - fun z => Gc α β z * aCoeff α β m z) (t : ℂ) = _
        rw [hsub]
        change iteratedDeriv j ((fun z => deriv (deriv (aCoeff α β m)) z + c1 * (z⁻¹ * deriv (aCoeff α β m) z)) +
              fun z => c2 * ((z ^ 2)⁻¹ * aCoeff α β m z)) (t : ℂ) - _ = _
        rw [hadd1]
        change iteratedDeriv j (deriv (deriv (aCoeff α β m)) + fun z => c1 * (z⁻¹ * deriv (aCoeff α β m) z)) (t : ℂ) + _ - _ = _
        rw [hadd2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
      rw [hrhs_eq, norm_mul]
      have hhalf : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by simp
      rw [hhalf]
      -- Bound each of the 4 terms by `.../ t^2`
      have hT1 : ‖iteratedDeriv j (deriv (deriv (aCoeff α β m))) (t : ℂ)‖ ≤ Bam (j + 2) / t ^ 2 := by
        have heq : iteratedDeriv j (deriv (deriv (aCoeff α β m))) (t : ℂ) =
            iteratedDeriv (j + 2) (aCoeff α β m) (t : ℂ) := by
          rw [iteratedDeriv_succ', iteratedDeriv_succ']
        rw [heq]
        simpa using hBam (j + 2) t ht
      have hT2 : ‖iteratedDeriv j (fun z => z⁻¹ * deriv (aCoeff α β m) z) (t : ℂ)‖ ≤
          (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((i.factorial : ℝ) * 2 ^ (i + 1)) * Bam (j - i + 1)) / t ^ 2 := by
        change ‖iteratedDeriv j ((fun z : ℂ => z⁻¹) * deriv (aCoeff α β m)) (t : ℂ)‖ ≤ _
        rw [iteratedDeriv_mul hcd_inv hcd_am1, Finset.sum_div]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have hi1 := norm_iteratedDeriv_inv_le i ht
        have hi2 : ‖iteratedDeriv (j - i) (deriv (aCoeff α β m)) (t : ℂ)‖ ≤ Bam (j - i + 1) / t ^ 2 := by
          rw [← iteratedDeriv_succ']
          simpa using hBam (j - i + 1) t ht
        have hi1' : ‖iteratedDeriv i (fun z : ℂ => z⁻¹) (t : ℂ)‖ ≤ (i.factorial : ℝ) * 2 ^ (i + 1) :=
          hi1.trans (div_le_self (by positivity) ht)
        calc (j.choose i : ℝ) * ‖iteratedDeriv i (fun z : ℂ => z⁻¹) (t : ℂ)‖ *
              ‖iteratedDeriv (j - i) (deriv (aCoeff α β m)) (t : ℂ)‖
            ≤ (j.choose i : ℝ) * ((i.factorial : ℝ) * 2 ^ (i + 1)) * (Bam (j - i + 1) / t ^ 2) := by
              gcongr
          _ = (j.choose i : ℝ) * ((i.factorial : ℝ) * 2 ^ (i + 1)) * Bam (j - i + 1) / t ^ 2 := by ring
      have hT3 : ‖iteratedDeriv j (fun z => (z ^ 2)⁻¹ * aCoeff α β m z) (t : ℂ)‖ ≤
          (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((i.factorial : ℝ) * 2 ^ (i + 2)) * Bam (j - i)) / t ^ 2 := by
        change ‖iteratedDeriv j ((fun z : ℂ => (z ^ 2)⁻¹) * aCoeff α β m) (t : ℂ)‖ ≤ _
        rw [iteratedDeriv_mul hcd_inv2 hcd_am, Finset.sum_div]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have hi1 := norm_iteratedDeriv_inv_sq_le i ht
        have hi2 : ‖iteratedDeriv (j - i) (aCoeff α β m) (t : ℂ)‖ ≤ Bam (j - i) := by
          have := hBam (j - i) t ht
          split_ifs at this with h0
          · exact this
          · exact this.trans (div_le_self (hBam_nn _) (by nlinarith))
        calc (j.choose i : ℝ) * ‖iteratedDeriv i (fun z : ℂ => (z ^ 2)⁻¹) (t : ℂ)‖ *
              ‖iteratedDeriv (j - i) (aCoeff α β m) (t : ℂ)‖
            ≤ (j.choose i : ℝ) * ((i.factorial : ℝ) * 2 ^ (i + 2) / t ^ 2) * Bam (j - i) := by
              gcongr
          _ = (j.choose i : ℝ) * ((i.factorial : ℝ) * 2 ^ (i + 2)) * Bam (j - i) / t ^ 2 := by ring
      have hT4 : ‖iteratedDeriv j (fun z => Gc α β z * aCoeff α β m z) (t : ℂ)‖ ≤
          (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * BG i * Bam (j - i)) / t ^ 2 := by
        change ‖iteratedDeriv j (Gc α β * aCoeff α β m) (t : ℂ)‖ ≤ _
        rw [iteratedDeriv_mul hcd_Gc hcd_am, Finset.sum_div]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have hi1 := hBG i t ht
        have hi2 : ‖iteratedDeriv (j - i) (aCoeff α β m) (t : ℂ)‖ ≤ Bam (j - i) := by
          have := hBam (j - i) t ht
          split_ifs at this with h0
          · exact this
          · exact this.trans (div_le_self (hBam_nn _) (by nlinarith))
        calc (j.choose i : ℝ) * ‖iteratedDeriv i (Gc α β) (t : ℂ)‖ *
              ‖iteratedDeriv (j - i) (aCoeff α β m) (t : ℂ)‖
            ≤ (j.choose i : ℝ) * (BG i / t ^ 2) * Bam (j - i) := by
              have hnn : 0 ≤ (j.choose i : ℝ) * (BG i / t ^ 2) :=
                mul_nonneg (Nat.cast_nonneg _) (div_nonneg (hBG_nn i) (sq_nonneg t))
              gcongr
          _ = (j.choose i : ℝ) * BG i * Bam (j - i) / t ^ 2 := by ring
      have hnorm_sum : ‖iteratedDeriv j (deriv (deriv (aCoeff α β m))) (t : ℂ) +
            c1 * iteratedDeriv j (fun z => z⁻¹ * deriv (aCoeff α β m) z) (t : ℂ) +
            c2 * iteratedDeriv j (fun z => (z ^ 2)⁻¹ * aCoeff α β m z) (t : ℂ) -
            iteratedDeriv j (fun z => Gc α β z * aCoeff α β m z) (t : ℂ)‖ ≤
          ‖iteratedDeriv j (deriv (deriv (aCoeff α β m))) (t : ℂ)‖ +
          ‖c1‖ * ‖iteratedDeriv j (fun z => z⁻¹ * deriv (aCoeff α β m) z) (t : ℂ)‖ +
          ‖c2‖ * ‖iteratedDeriv j (fun z => (z ^ 2)⁻¹ * aCoeff α β m z) (t : ℂ)‖ +
          ‖iteratedDeriv j (fun z => Gc α β z * aCoeff α β m z) (t : ℂ)‖ := by
        calc _ ≤ ‖iteratedDeriv j (deriv (deriv (aCoeff α β m))) (t : ℂ) +
                  c1 * iteratedDeriv j (fun z => z⁻¹ * deriv (aCoeff α β m) z) (t : ℂ) +
                  c2 * iteratedDeriv j (fun z => (z ^ 2)⁻¹ * aCoeff α β m z) (t : ℂ)‖ +
                ‖iteratedDeriv j (fun z => Gc α β z * aCoeff α β m z) (t : ℂ)‖ := norm_sub_le _ _
          _ ≤ ‖iteratedDeriv j (deriv (deriv (aCoeff α β m))) (t : ℂ) +
                c1 * iteratedDeriv j (fun z => z⁻¹ * deriv (aCoeff α β m) z) (t : ℂ)‖ +
              ‖c2 * iteratedDeriv j (fun z => (z ^ 2)⁻¹ * aCoeff α β m z) (t : ℂ)‖ +
              ‖iteratedDeriv j (fun z => Gc α β z * aCoeff α β m z) (t : ℂ)‖ := by gcongr; exact norm_add_le _ _
          _ ≤ _ := by gcongr; exact (norm_add_le _ _).trans (by rw [norm_mul]); rw [norm_mul]
      calc (1 / 2 : ℝ) * ‖_‖
          ≤ (1 / 2 : ℝ) * (Bam (j + 2) / t ^ 2 +
              ‖c1‖ * ((∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((i.factorial : ℝ) * 2 ^ (i + 1)) * Bam (j - i + 1)) / t ^ 2) +
              ‖c2‖ * ((∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((i.factorial : ℝ) * 2 ^ (i + 2)) * Bam (j - i)) / t ^ 2) +
              (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * BG i * Bam (j - i)) / t ^ 2) := by
            gcongr; exact hnorm_sum.trans (by gcongr)
        _ = C_tot / t ^ 2 := by simp only [C_tot]; ring
    -- Deduce boundedness of `a_{m+1}` on `[1, ∞)` from `‖a'_{m+1}(s)‖ ≤ C1 / s^2`
    obtain ⟨C1, hC1_nn, hC1⟩ := hderiv_succ 1 le_rfl
    refine ⟨⟨‖aCoeff α β (m + 1) (1 : ℂ)‖ + C1, by positivity, fun t ht => ?_⟩, hderiv_succ⟩
    have hftc : aCoeff α β (m + 1) (t : ℂ) - aCoeff α β (m + 1) (1 : ℂ) =
        ∫ s in (1 : ℝ)..t, deriv (aCoeff α β (m + 1)) (s : ℂ) := by
      have hhas : ∀ s ∈ Set.uIcc (1 : ℝ) t,
          HasDerivAt (fun x : ℝ => aCoeff α β (m + 1) (x : ℂ))
            (deriv (aCoeff α β (m + 1)) (s : ℂ)) s := fun s _ =>
        ((differentiableOn_aCoeff α β (m + 1)).differentiableAt
          (isOpen_strip.mem_nhds (mem_strip_of_real s))).hasDerivAt.comp_ofReal
      have hint : IntervalIntegrable (fun s : ℝ => deriv (aCoeff α β (m + 1)) (s : ℂ)) volume 1 t :=
        (((differentiableOn_aCoeff α β (m + 1)).deriv isOpen_strip).continuousOn.comp_continuous
          Complex.continuous_ofReal mem_strip_of_real).intervalIntegrable 1 t
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hhas hint).symm
    have hint_bd : ‖∫ s in (1 : ℝ)..t, deriv (aCoeff α β (m + 1)) (s : ℂ)‖ ≤ C1 := by
      have h1 : ‖∫ s in (1 : ℝ)..t, deriv (aCoeff α β (m + 1)) (s : ℂ)‖ ≤
          ∫ s in (1 : ℝ)..t, C1 / s ^ 2 := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht ?_ ?_
        · exact ae_of_all _ fun s hs => by
            simpa [iteratedDeriv_one] using hC1 s (le_of_lt hs.1)
        · exact ContinuousOn.intervalIntegrable_of_Icc ht
            (continuousOn_const.div (continuousOn_id.pow 2) fun s hs => pow_ne_zero 2 (by linarith [hs.1]))
      have h2 : ∫ s in (1 : ℝ)..t, C1 / s ^ 2 = C1 * (1 - t⁻¹) := by
        have hhas : ∀ s ∈ Set.uIcc (1 : ℝ) t, HasDerivAt (fun x : ℝ => -(C1 * x⁻¹)) (C1 / s ^ 2) s := by
          intro s hs
          rw [Set.uIcc_of_le ht] at hs
          have hs0 : s ≠ 0 := by linarith [hs.1]
          have := ((hasDerivAt_inv hs0).const_mul C1).neg
          simpa [div_eq_mul_inv, Pi.neg_def] using this
        have hint : IntervalIntegrable (fun s : ℝ => C1 / s ^ 2) volume 1 t :=
          ContinuousOn.intervalIntegrable_of_Icc ht
            (continuousOn_const.div (continuousOn_id.pow 2) fun s hs => pow_ne_zero 2 (by linarith [hs.1]))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhas hint]
        ring
      rw [h2] at h1
      have hlt : 1 - t⁻¹ ≤ 1 := by linarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ t)]
      exact h1.trans (mul_le_of_le_one_right hC1_nn hlt)
    calc ‖aCoeff α β (m + 1) (t : ℂ)‖
        = ‖aCoeff α β (m + 1) (1 : ℂ) + (aCoeff α β (m + 1) (t : ℂ) - aCoeff α β (m + 1) (1 : ℂ))‖ := by
          ring_nf
      _ ≤ ‖aCoeff α β (m + 1) (1 : ℂ)‖ + ‖aCoeff α β (m + 1) (t : ℂ) - aCoeff α β (m + 1) (1 : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ ‖aCoeff α β (m + 1) (1 : ℂ)‖ + C1 := by rw [hftc]; gcongr

/-- Combined global bound on `a'_{m+1}(t)` for all `t > 0`:
`‖a'_{m+1}(t)‖ ≤ C * t^m` on `(0, 1]` and `‖a'_{m+1}(t)‖ ≤ C / t^2` on `[1, ∞)`. -/
lemma norm_deriv_aCoeff_succ_bound (α β : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ t : ℝ, 0 < t → t ≤ 1 → ‖deriv (aCoeff α β (m + 1)) (t : ℂ)‖ ≤ C * t ^ m) ∧
      (∀ t : ℝ, 1 ≤ t → ‖deriv (aCoeff α β (m + 1)) (t : ℂ)‖ ≤ C / t ^ 2) := by
  obtain ⟨Cinf, hCinf_nn, hCinf⟩ := (aCoeff_decay α β (m + 1)).2 1 le_rfl
  have hb_cont : ContinuousOn (fun t : ℝ => bCoeff α β (m + 1) (t : ℂ)) (Icc 0 1) :=
    (differentiableOn_bCoeff α β (m + 1)).continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun t _ => mem_strip_of_real t)
  have hbd_cont : ContinuousOn (fun t : ℝ => deriv (bCoeff α β (m + 1)) (t : ℂ)) (Icc 0 1) :=
    ((differentiableOn_bCoeff α β (m + 1)).deriv isOpen_strip).continuousOn.comp
      Complex.continuous_ofReal.continuousOn (fun t _ => mem_strip_of_real t)
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hb_cont
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hbd_cont
  set C0 := (m + 1 : ℝ) * max M0 0 + max M1 0
  set C := max (max C0 Cinf) 1
  refine ⟨C, by positivity, fun t ht0 ht1 => ?_, fun t ht => ?_⟩
  · have hda : deriv (aCoeff α β (m + 1)) (t : ℂ) =
        ((m + 1 : ℕ) : ℂ) * (t : ℂ) ^ m * bCoeff α β (m + 1) (t : ℂ) +
        (t : ℂ) ^ (m + 1) * deriv (bCoeff α β (m + 1)) (t : ℂ) := by
      have h1 : HasDerivAt (fun z : ℂ => z ^ (m + 1)) (((m + 1 : ℕ) : ℂ) * (t : ℂ) ^ m) (t : ℂ) := by
        simpa using hasDerivAt_pow (m + 1) (t : ℂ)
      have h2 : HasDerivAt (bCoeff α β (m + 1)) (deriv (bCoeff α β (m + 1)) (t : ℂ)) (t : ℂ) :=
        ((differentiableOn_bCoeff α β (m + 1)).differentiableAt
          (isOpen_strip.mem_nhds (mem_strip_of_real t))).hasDerivAt
      exact (h1.mul h2).deriv
    rw [hda]
    have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt ht0, ht1⟩
    have hb0 : ‖bCoeff α β (m + 1) (t : ℂ)‖ ≤ max M0 0 := (hM0 t ht_mem).trans (le_max_left _ _)
    have hb1 : ‖deriv (bCoeff α β (m + 1)) (t : ℂ)‖ ≤ max M1 0 := (hM1 t ht_mem).trans (le_max_left _ _)
    calc ‖((m + 1 : ℕ) : ℂ) * (t : ℂ) ^ m * bCoeff α β (m + 1) (t : ℂ) +
            (t : ℂ) ^ (m + 1) * deriv (bCoeff α β (m + 1)) (t : ℂ)‖
        ≤ ‖((m + 1 : ℕ) : ℂ) * (t : ℂ) ^ m * bCoeff α β (m + 1) (t : ℂ)‖ +
          ‖(t : ℂ) ^ (m + 1) * deriv (bCoeff α β (m + 1)) (t : ℂ)‖ := norm_add_le _ _
      _ = ((m + 1 : ℝ) * t ^ m) * ‖bCoeff α β (m + 1) (t : ℂ)‖ +
          t ^ (m + 1) * ‖deriv (bCoeff α β (m + 1)) (t : ℂ)‖ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
          push_cast; rfl
      _ ≤ ((m + 1 : ℝ) * t ^ m) * max M0 0 + t ^ (m + 1) * max M1 0 := by gcongr
      _ ≤ ((m + 1 : ℝ) * t ^ m) * max M0 0 + (t ^ m * 1) * max M1 0 := by
          gcongr
          rw [pow_succ]; exact mul_le_mul_of_nonneg_left ht1 (pow_nonneg (le_of_lt ht0) m)
      _ = C0 * t ^ m := by simp only [C0]; ring
      _ ≤ C * t ^ m := by
          gcongr; exact (le_max_left C0 Cinf).trans (le_max_left _ 1)
  · have h1 := hCinf t ht
    rw [iteratedDeriv_one] at h1
    exact h1.trans (div_le_div_of_nonneg_right ((le_max_right C0 Cinf).trans (le_max_left _ 1)) (by positivity))

/-! ## Section 4: Scaled Bessel functions `eBessel` and their exact identities -/

/-- The `k`-th term of the entire Bessel power series `S_ν(w)`. -/
noncomputable def besselTerm (ν : ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  (-1 : ℂ) ^ k / ((k.factorial : ℂ) * Complex.Gamma ((ν : ℂ) + k + 1)) * (w / 2) ^ (2 * k)

/-- The entire power series `S_ν(w) = ∑' k, (-1)^k / (k! Γ(ν + k + 1)) * (w/2)^{2k}`. -/
noncomputable def besselSeries (ν : ℝ) (w : ℂ) : ℂ :=
  ∑' k : ℕ, besselTerm ν k w

/-- The scaled Bessel function `e_ν(λ, t) = t^{ν+1/2} / 2^ν * S_ν(λ t) = 𝒥_ν(λ t) / λ^{ν+1/2}`. -/
noncomputable def eBessel (ν : ℝ) (lam : ℂ) (t : ℝ) : ℂ :=
  (((t ^ (ν + 1 / 2) / 2 ^ ν : ℝ) : ℂ)) * besselSeries ν (lam * (t : ℂ))

lemma ofReal_mul_cpow {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ((t : ℂ) * z) ^ s = (t : ℂ) ^ s * z ^ s := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero htc hz),
    Complex.cpow_def_of_ne_zero htc, Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add, ← add_mul]
  congr 1
  rw [Complex.log_mul htc hz]
  · simp [Complex.arg_ofReal_of_nonneg (le_of_lt ht), Complex.neg_pi_lt_arg, Complex.arg_le_pi]

lemma calJ_div_cpow_eq_eBessel (ν : ℝ) {lam : ℂ} (hlam : lam ≠ 0) {t : ℝ} (ht : 0 < t) :
    calJ ν (lam * (t : ℂ)) / lam ^ ((ν : ℂ) + 1 / 2) = eBessel ν lam t := by
  unfold calJ besselJ eBessel besselSeries besselTerm
  have ht_nn : 0 ≤ t := le_of_lt ht
  have ht2_pos : 0 < t / 2 := by positivity
  have ht2_nn : 0 ≤ t / 2 := le_of_lt ht2_pos
  have h1 : (lam * (t : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) =
      (t : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * lam ^ ((1 / 2 : ℝ) : ℂ) := by
    rw [mul_comm, ofReal_mul_cpow ht hlam]
  have h2 : (lam * (t : ℂ) / 2) ^ (ν : ℂ) =
      ((t / 2 : ℝ) : ℂ) ^ (ν : ℂ) * lam ^ (ν : ℂ) := by
    have heq : lam * (t : ℂ) / 2 = ((t / 2 : ℝ) : ℂ) * lam := by push_cast; ring
    rw [heq, ofReal_mul_cpow ht2_pos hlam]
  have h3 : lam ^ ((1 / 2 : ℝ) : ℂ) * lam ^ (ν : ℂ) = lam ^ ((ν : ℂ) + 1 / 2) := by
    rw [← Complex.cpow_add _ _ hlam]
    congr 1; push_cast; ring
  have hlam_pow_ne : lam ^ ((ν : ℂ) + 1 / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hlam]
    exact Complex.exp_ne_zero _
  have h4 : (t : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * ((t / 2 : ℝ) : ℂ) ^ (ν : ℂ) =
      (((t ^ (ν + 1 / 2) / 2 ^ ν : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_cpow ht_nn, ← Complex.ofReal_cpow ht2_nn, ← Complex.ofReal_mul]
    congr 1
    rw [Real.div_rpow ht_nn (by norm_num : (0 : ℝ) ≤ 2), mul_div_assoc',
      ← Real.rpow_add ht, add_comm]
  calc (lam * (t : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) *
        ((lam * (t : ℂ) / 2) ^ (ν : ℂ) * ∑' k, besselTerm ν k (lam * (t : ℂ))) /
        lam ^ ((ν : ℂ) + 1 / 2)
      = ((t : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * ((t / 2 : ℝ) : ℂ) ^ (ν : ℂ)) *
        (lam ^ ((1 / 2 : ℝ) : ℂ) * lam ^ (ν : ℂ)) *
        (∑' k, besselTerm ν k (lam * (t : ℂ))) / lam ^ ((ν : ℂ) + 1 / 2) := by
        rw [h1, h2]; ring
    _ = (((t ^ (ν + 1 / 2) / 2 ^ ν : ℝ) : ℂ)) * (∑' k, besselTerm ν k (lam * (t : ℂ))) := by
        rw [h3, h4, mul_assoc, mul_comm (lam ^ ((ν : ℂ) + 1 / 2)), ← mul_assoc,
          mul_div_cancel_right₀ _ hlam_pow_ne]

lemma gamma_add_nat_pos {ν : ℝ} (hν : -1 < ν) (k : ℕ) :
    0 < Real.Gamma (ν + (k : ℝ) + 1) :=
  Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])

lemma gamma_add_nat_ge {ν : ℝ} (hν : -1 < ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ Real.Gamma (ν + (k : ℝ) + 1) := by
  refine ⟨min (Real.Gamma (ν + 1)) (Real.Gamma (ν + 2)),
    lt_min (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)), fun k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · have : ν + ((1 : ℕ) : ℝ) + 1 = ν + 2 := by norm_num; ring
      rw [this]; exact min_le_right _ _
    · have hrec : Real.Gamma (ν + ((k + 1 + 1 : ℕ) : ℝ) + 1) =
          (ν + ((k + 1 : ℕ) : ℝ) + 1) * Real.Gamma (ν + ((k + 1 : ℕ) : ℝ) + 1) := by
        have h1 : ν + ((k + 1 + 1 : ℕ) : ℝ) + 1 = (ν + ((k + 1 : ℕ) : ℝ) + 1) + 1 := by
          push_cast; ring
        rw [h1, Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) k])]
      rw [hrec]
      have hge1 : 1 ≤ ν + ((k + 1 : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hnn : 0 ≤ Real.Gamma (ν + ((k + 1 : ℕ) : ℝ) + 1) :=
        le_of_lt (gamma_add_nat_pos hν (k + 1))
      exact ih.trans (le_mul_of_one_le_left hnn hge1)

lemma norm_besselTerm_le {ν : ℝ} (hν : -1 < ν) (R : ℝ) (_hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (w : ℂ), ‖w‖ ≤ R →
      ‖besselTerm ν k w‖ ≤ C * ((R / 2) ^ 2) ^ k / (k.factorial : ℝ) := by
  obtain ⟨c, hc_pos, hc⟩ := gamma_add_nat_ge hν
  refine ⟨c⁻¹, inv_pos.mpr hc_pos, fun k w hw => ?_⟩
  unfold besselTerm
  have hgam : Complex.Gamma ((ν : ℂ) + (k : ℂ) + 1) = ((Real.Gamma (ν + (k : ℝ) + 1) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    congr 1; push_cast; ring
  rw [hgam, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (gamma_add_nat_pos hν k), norm_pow, norm_div, Complex.norm_ofNat]
  have hpow : (‖w‖ / 2) ^ (2 * k) ≤ ((R / 2) ^ 2) ^ k := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2) k
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  calc 1 / ((k.factorial : ℝ) * Real.Gamma (ν + (k : ℝ) + 1)) * (‖w‖ / 2) ^ (2 * k)
      ≤ 1 / ((k.factorial : ℝ) * c) * ((R / 2) ^ 2) ^ k := by
        gcongr
        exact hc k
    _ = c⁻¹ * ((R / 2) ^ 2) ^ k / (k.factorial : ℝ) := by field_simp [ne_of_gt hc_pos, ne_of_gt hfac_pos]

lemma summable_besselTerm {ν : ℝ} (hν : -1 < ν) (w : ℂ) : Summable (fun k => besselTerm ν k w) := by
  obtain ⟨C, _, hC⟩ := norm_besselTerm_le hν ‖w‖ (norm_nonneg w)
  have hmaj : Summable (fun k : ℕ => C * ((‖w‖ / 2) ^ 2) ^ k / (k.factorial : ℝ)) := by
    have hexp := Real.summable_pow_div_factorial ((‖w‖ / 2) ^ 2)
    simpa [mul_div_assoc] using hexp.mul_left C
  exact Summable.of_norm_bounded hmaj (fun k => hC k w le_rfl)

/-- Term-by-term derivative of `besselSeries ν`: `S'_ν(w) = -(w / 2) * S_{ν+1}(w)`. -/
lemma hasDerivAt_besselSeries {ν : ℝ} (hν : -1 < ν) (w : ℂ) :
    HasDerivAt (besselSeries ν) (-(w / 2) * besselSeries (ν + 1) w) w := by
  set R : ℝ := ‖w‖ + 1
  have hR : 0 < R := by positivity
  -- Derivative of each term `k`
  let f' : ℕ → ℂ → ℂ := fun k z =>
    match k with
    | 0 => 0
    | j + 1 => -(z / 2) * besselTerm (ν + 1) j z
  have hterm_deriv : ∀ (k : ℕ) (z : ℂ), HasDerivAt (fun u => besselTerm ν k u) (f' k z) z := by
    intro k z
    rcases k with _ | j
    · have hc : (fun u : ℂ => besselTerm ν 0 u) = fun _ => besselTerm ν 0 0 := by
        ext u; simp [besselTerm]
      rw [hc]
      exact hasDerivAt_const z _
    · have h1 : HasDerivAt (fun u : ℂ => (u / 2) ^ (2 * (j + 1)))
          (((2 * (j + 1) : ℕ) : ℂ) * (z / 2) ^ (2 * (j + 1) - 1) * (1 / 2)) z := by
        have hdiv : HasDerivAt (fun u : ℂ => u / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
        exact (hasDerivAt_pow (2 * (j + 1)) (z / 2)).comp z hdiv
      have h2 := h1.const_mul ((-1 : ℂ) ^ (j + 1) / (((j + 1).factorial : ℂ) * Complex.Gamma ((ν : ℂ) + (j + 1 : ℕ) + 1)))
      refine h2.congr_deriv ?_
      simp only [f', besselTerm]
      have hfac : ((j + 1).factorial : ℂ) = ((j + 1 : ℕ) : ℂ) * (j.factorial : ℂ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hpow : (z / 2) ^ (2 * (j + 1) - 1) = (z / 2) * (z / 2) ^ (2 * j) := by
        have : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
        rw [this, pow_succ']
      have hgam : Complex.Gamma ((ν : ℂ) + ((j + 1 : ℕ) : ℂ) + 1) =
          Complex.Gamma (((ν + 1 : ℝ) : ℂ) + (j : ℂ) + 1) := by
        congr 1; push_cast; ring
      have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      rw [hfac, hpow, hgam, pow_succ]
      push_cast
      field_simp [hj1]
  obtain ⟨C, _, hC⟩ := norm_besselTerm_le (by linarith : -1 < ν + 1) R (le_of_lt hR)
  let u : ℕ → ℝ := fun k =>
    match k with
    | 0 => 0
    | j + 1 => (R / 2) * (C * ((R / 2) ^ 2) ^ j / (j.factorial : ℝ))
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hexp := Real.summable_pow_div_factorial ((R / 2) ^ 2)
    simpa [u, mul_div_assoc] using (hexp.mul_left C).mul_left (R / 2)
  have hf'_bd : ∀ k z, z ∈ ball w 1 → ‖f' k z‖ ≤ u k := by
    intro k z hz
    rcases k with _ | j
    · simp [f', u]
    · have hzn : ‖z‖ ≤ R := by
        have h1 : ‖z - w‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hz
        have h2 := norm_add_le (z - w) w
        rw [sub_add_cancel] at h2
        linarith
      simp only [f', u, norm_mul, norm_neg, norm_div, Complex.norm_ofNat]
      exact mul_le_mul (by linarith) (hC j z hzn) (norm_nonneg _) (by positivity)
  have hhas := hasDerivAt_tsum_of_isPreconnected (g := fun k z => besselTerm ν k z) (g' := f')
    (u := u) (t := ball w 1) hu_sum isOpen_ball (convex_ball w 1).isPreconnected
    (fun k z _ => hterm_deriv k z) hf'_bd (mem_ball_self zero_lt_one) (summable_besselTerm hν w)
    (mem_ball_self zero_lt_one)
  refine hhas.congr_deriv ?_
  rw [(Summable.of_norm_bounded hu_sum (fun k => hf'_bd k w (mem_ball_self zero_lt_one))).tsum_eq_zero_add]
  simp only [f', zero_add, tsum_mul_left]
  rfl

/-- Exact series identity `(ν + 1) S_{ν+1}(w) + (w / 2) S'_{ν+1}(w) = S_ν(w)`. -/
lemma besselSeries_shift {ν : ℝ} (hν : -1 < ν) (w : ℂ) :
    ((ν + 1 : ℝ) : ℂ) * besselSeries (ν + 1) w + (w / 2) * deriv (besselSeries (ν + 1)) w =
      besselSeries ν w := by
  have hd := (hasDerivAt_besselSeries (by linarith : -1 < ν + 1) w).deriv
  rw [hd]
  unfold besselSeries
  have hs1 : Summable (fun k => ((ν + 1 : ℝ) : ℂ) * besselTerm (ν + 1) k w) :=
    (summable_besselTerm (by linarith : -1 < ν + 1) w).mul_left _
  have hs2 : Summable (fun k => (w / 2) * (-(w / 2) * besselTerm (ν + 1 + 1) k w)) :=
    ((summable_besselTerm (by linarith : -1 < ν + 1 + 1) w).mul_left _).mul_left _
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  have hs2' : Summable (fun k : ℕ => match k with
      | 0 => (0 : ℂ)
      | j + 1 => (w / 2) * (-(w / 2) * besselTerm (ν + 1 + 1) j w)) := by
    rw [← summable_nat_add_iff 1]; exact hs2
  have hshift : (∑' k : ℕ, (w / 2) * (-(w / 2) * besselTerm (ν + 1 + 1) k w)) =
      ∑' k : ℕ, match k with
        | 0 => (0 : ℂ)
        | j + 1 => (w / 2) * (-(w / 2) * besselTerm (ν + 1 + 1) j w) := by
    rw [hs2'.tsum_eq_zero_add]
    simp
  rw [hshift, ← hs1.tsum_add hs2']
  congr 1; ext k
  rcases k with _ | j
  · simp only [besselTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
      Nat.cast_zero, add_zero]
    have hgam : Complex.Gamma (((ν + 1 : ℝ) : ℂ) + 1) = ((ν + 1 : ℝ) : ℂ) * Complex.Gamma ((ν : ℂ) + 1) := by
      have : ((ν + 1 : ℝ) : ℂ) = (ν : ℂ) + 1 := by push_cast; ring
      rw [this, Complex.Gamma_add_one]
      have hpos : 0 < ν + 1 := by linarith
      exact_mod_cast ne_of_gt hpos
    rw [hgam]
    have hne : ((ν + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    field_simp [hne]
  · simp only [besselTerm]
    set G := Complex.Gamma ((ν : ℂ) + ((j + 1 : ℕ) : ℂ) + 1)
    have hgam1 : Complex.Gamma (((ν + 1 : ℝ) : ℂ) + ((j + 1 : ℕ) : ℂ) + 1) =
        ((ν + 1 + (j + 1 : ℕ) : ℝ) : ℂ) * G := by
      have h1 : (((ν + 1 : ℝ) : ℂ) + ((j + 1 : ℕ) : ℂ) + 1) =
          ((ν : ℂ) + ((j + 1 : ℕ) : ℂ) + 1) + 1 := by push_cast; ring
      rw [h1, Complex.Gamma_add_one]
      · congr 1; push_cast; ring
      · have : ((ν : ℂ) + ((j + 1 : ℕ) : ℂ) + 1) = ((ν + (j + 1 : ℕ) + 1 : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.ofReal_ne_zero]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hgam2 : Complex.Gamma (((ν + 1 + 1 : ℝ) : ℂ) + (j : ℂ) + 1) =
        Complex.Gamma (((ν + 1 : ℝ) : ℂ) + ((j + 1 : ℕ) : ℂ) + 1) := by
      congr 1; push_cast; ring
    have hfac : ((j + 1).factorial : ℂ) = ((j + 1 : ℕ) : ℂ) * (j.factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpow : (w / 2) ^ (2 * (j + 1)) = (w / 2) * ((w / 2) * (w / 2) ^ (2 * j)) := by
      have : 2 * (j + 1) = 2 * j + 2 := by omega
      rw [this, pow_add, pow_two]; ring
    have hne1 : ((ν + 1 + (j + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
    have hne2 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have hne3 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hne4 : G ≠ 0 := by
      have : G = ((Real.Gamma (ν + ((j + 1 : ℕ) : ℝ) + 1) : ℝ) : ℂ) := by
        rw [← Complex.Gamma_ofReal]; simp only [G]; congr 1; push_cast; ring
      rw [this, Complex.ofReal_ne_zero]
      exact ne_of_gt (gamma_add_nat_pos hν (j + 1))
    rw [hgam2, hgam1, hfac, hpow, pow_succ]
    field_simp [hne1, hne2, hne3, hne4]
    push_cast
    ring

lemma hasDerivAt_comp_mul_ofReal {f : ℂ → ℂ} {f' lam : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' (lam * (t : ℂ))) :
    HasDerivAt (fun x : ℝ => f (lam * (x : ℂ))) (f' * lam) t := by
  have h1 : HasDerivAt (fun z : ℂ => f (lam * z)) (f' * lam) (t : ℂ) := by
    have hmul : HasDerivAt (fun z : ℂ => lam * z) (lam * 1) (t : ℂ) :=
      (hasDerivAt_id (t : ℂ)).const_mul lam
    simpa [Function.comp_def, mul_one] using hf.comp (t : ℂ) hmul
  exact h1.comp_ofReal

/-- First derivative of `eBessel`: `e'_{ν+1}(λ, t) = ((1/2 - (ν + 1))/t) e_{ν+1}(λ, t) + e_ν(λ, t)`. -/
lemma hasDerivAt_eBessel_succ {ν : ℝ} (hν : -1 < ν) (lam : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (eBessel (ν + 1) lam)
      (((1 / 2 - (ν + 1) : ℝ) : ℂ) / (t : ℂ) * eBessel (ν + 1) lam t + eBessel ν lam t) t := by
  have h1 : HasDerivAt (fun x : ℝ => (((x ^ ((ν + 1) + 1 / 2) / 2 ^ (ν + 1) : ℝ) : ℂ)))
      ((((((ν + 1) + 1 / 2) * t ^ ((ν + 1) + 1 / 2 - 1) / 2 ^ (ν + 1) : ℝ) : ℂ))) t :=
    ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))).div_const _).ofReal_comp
  have h2 : HasDerivAt (fun x : ℝ => besselSeries (ν + 1) (lam * (x : ℂ)))
      (deriv (besselSeries (ν + 1)) (lam * (t : ℂ)) * lam) t :=
    hasDerivAt_comp_mul_ofReal
      (hasDerivAt_besselSeries (by linarith : -1 < ν + 1) (lam * (t : ℂ))).differentiableAt.hasDerivAt
  refine (h1.mul h2).congr_deriv ?_
  have hshift := besselSeries_shift hν (lam * (t : ℂ))
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  have h2ν : (2 : ℝ) ^ (ν + 1) = 2 * 2 ^ ν := by rw [Real.rpow_add two_pos, Real.rpow_one]; ring
  have hpow1 : t ^ ((ν + 1) + 1 / 2) = t * t ^ (ν + 1 / 2) := by
    have : (ν + 1) + 1 / 2 = (ν + 1 / 2) + 1 := by ring
    rw [this, Real.rpow_add ht, Real.rpow_one]; ring
  have hpow2 : t ^ ((ν + 1) + 1 / 2 - 1) = t ^ (ν + 1 / 2) := by congr 1; ring
  unfold eBessel
  rw [h2ν, hpow1, hpow2]
  set tp : ℂ := ((t ^ (ν + 1 / 2) : ℝ) : ℂ)
  push_cast
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have h2pne : ((2 ^ ν : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos two_pos ν))
  field_simp [htc, h2ne, h2pne]
  have htp : ((t ^ ((ν * 2 + 1) / 2) : ℝ) : ℂ) = tp := by
    simp only [tp]; congr 2; ring
  rw [htp]
  have hshift' : ((ν : ℂ) + 1) * besselSeries (ν + 1) (lam * (t : ℂ)) +
      lam * (t : ℂ) / 2 * deriv (besselSeries (ν + 1)) (lam * (t : ℂ)) =
      besselSeries ν (lam * (t : ℂ)) := by
    simpa using hshift
  linear_combination (4 : ℂ) * tp * hshift'

/-- First derivative of `eBessel ν`:
`e'_ν(λ, t) = ((ν + 1/2)/t) e_ν(λ, t) - λ^2 e_{ν+1}(λ, t)`. -/
lemma hasDerivAt_eBessel {ν : ℝ} (hν : -1 < ν) (lam : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (eBessel ν lam)
      (((ν + 1 / 2 : ℝ) : ℂ) / (t : ℂ) * eBessel ν lam t - lam ^ 2 * eBessel (ν + 1) lam t) t := by
  have h1 : HasDerivAt (fun x : ℝ => (((x ^ (ν + 1 / 2) / 2 ^ ν : ℝ) : ℂ)))
      ((((ν + 1 / 2) * t ^ (ν + 1 / 2 - 1) / 2 ^ ν : ℝ) : ℂ)) t :=
    ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))).div_const _).ofReal_comp
  have h2 : HasDerivAt (fun x : ℝ => besselSeries ν (lam * (x : ℂ)))
      ((-(lam * (t : ℂ) / 2) * besselSeries (ν + 1) (lam * (t : ℂ))) * lam) t :=
    hasDerivAt_comp_mul_ofReal (hasDerivAt_besselSeries hν (lam * (t : ℂ)))
  refine (h1.mul h2).congr_deriv ?_
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  have h2ν : (2 : ℝ) ^ (ν + 1) = 2 * 2 ^ ν := by rw [Real.rpow_add two_pos, Real.rpow_one]; ring
  have hpow1 : t ^ ((ν + 1) + 1 / 2) = t * t ^ (ν + 1 / 2) := by
    have : (ν + 1) + 1 / 2 = (ν + 1 / 2) + 1 := by ring
    rw [this, Real.rpow_add ht, Real.rpow_one]; ring
  have hpow2 : t ^ (ν + 1 / 2 - 1) = t ^ (ν + 1 / 2) / t := by
    rw [Real.rpow_sub ht, Real.rpow_one]
  unfold eBessel
  rw [h2ν, hpow1, hpow2]
  push_cast
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have h2pne : ((2 ^ ν : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos two_pos ν))
  field_simp [htc, h2ne, h2pne]
  ring

/-- The Bessel ODE for `eBessel ν`:
`e''_ν(λ, t) = ((ν^2 - 1/4) / t^2 - λ^2) * e_ν(λ, t)`. -/
lemma hasDerivAt_deriv_eBessel {ν : ℝ} (hν : -1 < ν) (lam : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (eBessel ν lam))
      ((((ν ^ 2 - 1 / 4 : ℝ) : ℂ) / (t : ℂ) ^ 2 - lam ^ 2) * eBessel ν lam t) t := by
  have hev : deriv (eBessel ν lam) =ᶠ[𝓝 t]
      fun x : ℝ => ((ν + 1 / 2 : ℝ) : ℂ) / (x : ℂ) * eBessel ν lam x - lam ^ 2 * eBessel (ν + 1) lam x := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact (hasDerivAt_eBessel hν lam hx).deriv
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  have hinv : HasDerivAt (fun x : ℝ => ((ν + 1 / 2 : ℝ) : ℂ) / (x : ℂ))
      (-(((ν + 1 / 2 : ℝ) : ℂ) / (t : ℂ) ^ 2)) t := by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)⁻¹) (-((t : ℂ) ^ 2)⁻¹) t :=
      (hasDerivAt_inv htc).comp_ofReal
    simpa [div_eq_mul_inv, mul_neg] using h1.const_mul ((ν + 1 / 2 : ℝ) : ℂ)
  have hterm1 := hinv.mul (hasDerivAt_eBessel hν lam ht)
  have hterm2 := (hasDerivAt_eBessel_succ hν lam ht).const_mul (lam ^ 2)
  refine ((hterm1.sub hterm2).congr_of_eventuallyEq hev).congr_deriv ?_
  push_cast
  field_simp [htc]
  ring

/-! ## Section 5: Small-argument Bessel bounds, 2nd-order ODE Grönwall, and global Bessel bounds -/

lemma besselSeries_zero {ν : ℝ} : besselSeries ν 0 = (Complex.Gamma ((ν : ℂ) + 1))⁻¹ := by
  unfold besselSeries
  rw [tsum_eq_single 0]
  · simp [besselTerm]
  · intro k hk
    have h2k : 2 * k ≠ 0 := by omega
    simp [besselTerm, zero_pow h2k]

lemma continuous_besselSeries {ν : ℝ} (hν : -1 < ν) : Continuous (besselSeries ν) :=
  continuous_iff_continuousAt.mpr fun w => (hasDerivAt_besselSeries hν w).continuousAt

/-- On a small disk `‖w‖ ≤ r` (`0 < r ≤ 1`), `besselSeries ν w` is bounded above and away from `0`,
and `besselSeries (ν + 1) w` is bounded above. -/
lemma exists_small_bessel_radius {ν : ℝ} (hν : -1 < ν) :
    ∃ r c₁ c₂ : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ w : ℂ, ‖w‖ ≤ r →
        c₁ ≤ ‖besselSeries ν w‖ ∧ ‖besselSeries ν w‖ ≤ c₂ ∧ ‖besselSeries (ν + 1) w‖ ≤ c₂ := by
  have h0_val : ‖besselSeries ν 0‖ = (Real.Gamma (ν + 1))⁻¹ := by
    rw [besselSeries_zero, norm_inv]
    have hg : Complex.Gamma ((ν : ℂ) + 1) = ((Real.Gamma (ν + 1) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl
    rw [hg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.Gamma_pos_of_pos (by linarith))]
  have h0_pos : 0 < ‖besselSeries ν 0‖ := by
    rw [h0_val]; exact inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (continuous_besselSeries hν).continuousAt (‖besselSeries ν 0‖ / 2) (half_pos h0_pos)
  set r := min (δ / 2) 1
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) zero_lt_one
  have hr_le : r ≤ 1 := min_le_right _ _
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (continuous_besselSeries (by linarith : -1 < ν + 1)).continuousOn
  set c₁ := ‖besselSeries ν 0‖ / 2
  set c₂ := max (3 * ‖besselSeries ν 0‖ / 2) (max M1 1)
  refine ⟨r, c₁, c₂, hr_pos, hr_le, half_pos h0_pos, by positivity, fun w hw => ?_⟩
  have hw_lt : dist w 0 < δ := by
    rw [dist_zero_right]
    exact lt_of_le_of_lt hw (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
  have hdist := hδ hw_lt
  rw [dist_eq_norm] at hdist
  have hlo : c₁ ≤ ‖besselSeries ν w‖ := by
    have := norm_sub_norm_le (besselSeries ν 0) (besselSeries ν w)
    rw [norm_sub_rev] at this
    dsimp only [c₁] at hdist ⊢
    linarith
  have hhi : ‖besselSeries ν w‖ ≤ 3 * ‖besselSeries ν 0‖ / 2 := by
    have := norm_sub_norm_le (besselSeries ν w) (besselSeries ν 0)
    dsimp only [c₁] at hdist
    linarith
  have hw1 : w ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall, dist_zero_right]; exact hw.trans hr_le
  exact ⟨hlo, hhi.trans (le_max_left _ _), (hM1 w hw1).trans ((le_max_left M1 1).trans (le_max_right _ _))⟩

/-- Continuous Grönwall inequality on `[a, b]`: if `E ≥ 0`, `g ≥ 0` are continuous on `[a, b]` and
`E(t) ≤ A + ∫ s in a..t, g(s) * E(s)`, then `E(t) ≤ A * exp(∫ s in a..t, g(s))`. -/
lemma gronwall_continuous {a b A : ℝ} (hab : a ≤ b) (_hA : 0 ≤ A) {E g : ℝ → ℝ}
    (hE_cont : ContinuousOn E (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hg_nn : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hineq : ∀ t ∈ Icc a b, E t ≤ A + ∫ s in a..t, g s * E s) :
    ∀ t ∈ Icc a b, E t ≤ A * Real.exp (∫ s in a..t, g s) := by
  let F : ℝ → ℝ := fun t => A + ∫ s in a..t, g s * E s
  let Gint : ℝ → ℝ := fun t => ∫ s in a..t, g s
  let H : ℝ → ℝ := fun t => F t * Real.exp (-Gint t)
  have hF_cont : ContinuousOn F (Icc a b) := by
    refine continuousOn_const.add ?_
    have hint : IntegrableOn (fun s => g s * E s) (Set.uIcc a b) volume := by
      rw [Set.uIcc_of_le hab]
      exact (hg_cont.mul hE_cont).integrableOn_Icc
    simpa [Set.uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval (a := a) (b := b) hint
  have hG_cont : ContinuousOn Gint (Icc a b) := by
    have hint : IntegrableOn g (Set.uIcc a b) volume := by
      rw [Set.uIcc_of_le hab]
      exact hg_cont.integrableOn_Icc
    simpa [Set.uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval (a := a) (b := b) hint
  have hH_cont : ContinuousOn H (Icc a b) :=
    hF_cont.mul (Real.continuous_exp.comp_continuousOn hG_cont.neg)
  have hH_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt H (g t * (E t - F t) * Real.exp (-Gint t)) t := by
    intro t ht
    have ht_icc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hF_d : HasDerivAt F (g t * E t) t := by
      have hint : IntervalIntegrable (fun s => g s * E s) volume a t :=
        ((hg_cont.mul hE_cont).mono (Icc_subset_Icc_right ht_icc.2)).intervalIntegrable_of_Icc ht_icc.1
      have hsm : StronglyMeasurableAtFilter (fun s => g s * E s) (𝓝 t) volume :=
        ((hg_cont.mul hE_cont).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
      have hca : ContinuousAt (fun s => g s * E s) t :=
        (hg_cont.mul hE_cont).continuousAt (Icc_mem_nhds ht.1 ht.2)
      simpa [F] using (intervalIntegral.integral_hasDerivAt_right hint hsm hca).const_add A
    have hG_d : HasDerivAt Gint (g t) t := by
      have hint : IntervalIntegrable g volume a t :=
        (hg_cont.mono (Icc_subset_Icc_right ht_icc.2)).intervalIntegrable_of_Icc ht_icc.1
      have hsm : StronglyMeasurableAtFilter g (𝓝 t) volume :=
        (hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
      have hca : ContinuousAt g t := hg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
      exact intervalIntegral.integral_hasDerivAt_right hint hsm hca
    have hexp : HasDerivAt (fun x => Real.exp (-Gint x)) (Real.exp (-Gint t) * (-g t)) t :=
      hG_d.neg.exp
    refine (hF_d.mul hexp).congr_deriv ?_
    ring
  have hH_anti : AntitoneOn H (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hH_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hH_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hH_deriv t ht).deriv]
      have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (hg_nn t ht') (sub_nonpos.mpr (hineq t ht')))
        (le_of_lt (Real.exp_pos _))
  intro t ht
  have hle : H t ≤ H a := hH_anti ⟨le_rfl, hab⟩ ht ht.1
  have hHa : H a = A := by simp [H, F, Gint]
  rw [hHa] at hle
  have hFt : F t ≤ A * Real.exp (Gint t) := by
    have := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos (Gint t)))
    simpa [H, mul_assoc, ← Real.exp_add] using this
  exact (hineq t ht).trans hFt

lemma norm_cos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have hdef : Complex.cos z = (Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2 := by
    rw [Complex.cos]
  rw [hdef, norm_div, Complex.norm_ofNat]
  have h1 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp]; simp
  calc ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ / 2
      ≤ (‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ = (Real.exp (-z.im) + Real.exp z.im) / 2 := by rw [h1, h2]
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by
        gcongr
        · exact neg_le_abs z.im
        · exact le_abs_self z.im
    _ = Real.exp |z.im| := by ring

lemma norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have hdef : Complex.sin z = (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2 := by
    rw [Complex.sin]
  rw [hdef, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; simp
  calc ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ / 2
      ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ = (Real.exp z.im + Real.exp (-z.im)) / 2 := by rw [h1, h2]
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by
        gcongr
        · exact le_abs_self z.im
        · exact neg_le_abs z.im
    _ = Real.exp |z.im| := by ring

/-- 2nd-order ODE Grönwall bound for `u'' + λ² u = q(t) u` on `[t₀, t₁]`. -/
lemma ode2_gronwall_bound {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁) {lam : ℂ} (hlam : lam ≠ 0)
    {u u' q : ℝ → ℂ}
    (hu : ∀ t ∈ Icc t₀ t₁, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Icc t₀ t₁, HasDerivAt u' (q t * u t - lam ^ 2 * u t) t)
    (hq_cont : ContinuousOn q (Icc t₀ t₁)) :
    ∀ t ∈ Icc t₀ t₁,
      ‖u t‖ + ‖u' t‖ / ‖lam‖ ≤
        2 * (‖u t₀‖ + ‖u' t₀‖ / ‖lam‖) *
          Real.exp (|lam.im| * (t - t₀) + (2 / ‖lam‖) * ∫ s in t₀..t, ‖q s‖) := by
  have hu_cont : ContinuousOn u (Icc t₀ t₁) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hu'_cont : ContinuousOn u' (Icc t₀ t₁) := fun t ht => (hu' t ht).continuousAt.continuousWithinAt
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  -- Variation of parameters for `u(t)` and `u'(t)` on `[t₀, t]`
  have hvop_u : ∀ t ∈ Icc t₀ t₁,
      u t = Complex.cos (lam * ((t - t₀ : ℝ) : ℂ)) * u t₀ +
        Complex.sin (lam * ((t - t₀ : ℝ) : ℂ)) / lam * u' t₀ +
        ∫ s in t₀..t, Complex.sin (lam * ((t - s : ℝ) : ℂ)) / lam * (q s * u s) := by
    intro t ht
    have hhas : ∀ s ∈ Set.uIcc t₀ t,
        HasDerivAt (fun x : ℝ => Complex.cos (lam * ((t - x : ℝ) : ℂ)) * u x +
            Complex.sin (lam * ((t - x : ℝ) : ℂ)) / lam * u' x)
          (Complex.sin (lam * ((t - s : ℝ) : ℂ)) / lam * (q s * u s)) s := by
      intro s hs
      rw [Set.uIcc_of_le ht.1] at hs
      have hs' : s ∈ Icc t₀ t₁ := ⟨hs.1, hs.2.trans ht.2⟩
      have hlin : HasDerivAt (fun z : ℂ => lam * ((t : ℂ) - z)) (lam * (-1)) (s : ℂ) := by
        simpa using ((hasDerivAt_const (s : ℂ) (t : ℂ)).sub (hasDerivAt_id (s : ℂ))).const_mul lam
      have hcos : HasDerivAt (fun x : ℝ => Complex.cos (lam * ((t - x : ℝ) : ℂ)))
          (-Complex.sin (lam * ((t - s : ℝ) : ℂ)) * (-lam)) s := by
        have hcomp := ((Complex.hasDerivAt_cos (lam * ((t : ℂ) - (s : ℂ)))).comp (s : ℂ) hlin).comp_ofReal
        simpa [Function.comp_def, Complex.ofReal_sub] using hcomp
      have hsin : HasDerivAt (fun x : ℝ => Complex.sin (lam * ((t - x : ℝ) : ℂ)) / lam)
          (Complex.cos (lam * ((t - s : ℝ) : ℂ)) * (-lam) / lam) s := by
        have hcomp := (((Complex.hasDerivAt_sin (lam * ((t : ℂ) - (s : ℂ)))).comp (s : ℂ) hlin).div_const lam).comp_ofReal
        simpa [Function.comp_def, Complex.ofReal_sub] using hcomp
      refine ((hcos.mul (hu s hs')).add (hsin.mul (hu' s hs'))).congr_deriv ?_
      field_simp [hlam]
      ring
    have hint : IntervalIntegrable (fun s : ℝ => Complex.sin (lam * ((t - s : ℝ) : ℂ)) / lam * (q s * u s)) volume t₀ t := by
      refine ContinuousOn.intervalIntegrable_of_Icc ht.1 ?_
      have hc1 : ContinuousOn (fun s : ℝ => Complex.sin (lam * ((t - s : ℝ) : ℂ)) / lam) (Icc t₀ t) :=
        ((Complex.continuous_sin.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).div_const lam).continuousOn
      exact hc1.mul ((hq_cont.mono (Icc_subset_Icc_right ht.2)).mul (hu_cont.mono (Icc_subset_Icc_right ht.2)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hhas hint
    simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.cos_zero, one_mul,
      Complex.sin_zero, zero_div, zero_mul, add_zero] at hftc
    linear_combination -hftc
  have hvop_u' : ∀ t ∈ Icc t₀ t₁,
      u' t = Complex.cos (lam * ((t - t₀ : ℝ) : ℂ)) * u' t₀ -
        lam * Complex.sin (lam * ((t - t₀ : ℝ) : ℂ)) * u t₀ +
        ∫ s in t₀..t, Complex.cos (lam * ((t - s : ℝ) : ℂ)) * (q s * u s) := by
    intro t ht
    have hhas : ∀ s ∈ Set.uIcc t₀ t,
        HasDerivAt (fun x : ℝ => Complex.cos (lam * ((t - x : ℝ) : ℂ)) * u' x -
            lam * Complex.sin (lam * ((t - x : ℝ) : ℂ)) * u x)
          (Complex.cos (lam * ((t - s : ℝ) : ℂ)) * (q s * u s)) s := by
      intro s hs
      rw [Set.uIcc_of_le ht.1] at hs
      have hs' : s ∈ Icc t₀ t₁ := ⟨hs.1, hs.2.trans ht.2⟩
      have hlin : HasDerivAt (fun z : ℂ => lam * ((t : ℂ) - z)) (lam * (-1)) (s : ℂ) := by
        simpa using ((hasDerivAt_const (s : ℂ) (t : ℂ)).sub (hasDerivAt_id (s : ℂ))).const_mul lam
      have hcos : HasDerivAt (fun x : ℝ => Complex.cos (lam * ((t - x : ℝ) : ℂ)))
          (-Complex.sin (lam * ((t - s : ℝ) : ℂ)) * (-lam)) s := by
        have hcomp := ((Complex.hasDerivAt_cos (lam * ((t : ℂ) - (s : ℂ)))).comp (s : ℂ) hlin).comp_ofReal
        simpa [Function.comp_def, Complex.ofReal_sub] using hcomp
      have hsin : HasDerivAt (fun x : ℝ => lam * Complex.sin (lam * ((t - x : ℝ) : ℂ)))
          (lam * (Complex.cos (lam * ((t - s : ℝ) : ℂ)) * (-lam))) s := by
        have hcomp := (((Complex.hasDerivAt_sin (lam * ((t : ℂ) - (s : ℂ)))).comp (s : ℂ) hlin).const_mul lam).comp_ofReal
        simpa [Function.comp_def, Complex.ofReal_sub] using hcomp
      refine ((hcos.mul (hu' s hs')).sub (hsin.mul (hu s hs'))).congr_deriv ?_
      ring
    have hint : IntervalIntegrable (fun s : ℝ => Complex.cos (lam * ((t - s : ℝ) : ℂ)) * (q s * u s)) volume t₀ t := by
      refine ContinuousOn.intervalIntegrable_of_Icc ht.1 ?_
      have hc1 : ContinuousOn (fun s : ℝ => Complex.cos (lam * ((t - s : ℝ) : ℂ))) (Icc t₀ t) :=
        (Complex.continuous_cos.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).continuousOn
      exact hc1.mul ((hq_cont.mono (Icc_subset_Icc_right ht.2)).mul (hu_cont.mono (Icc_subset_Icc_right ht.2)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hhas hint
    simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.cos_zero, one_mul,
      Complex.sin_zero, mul_zero, zero_mul, sub_zero] at hftc
    linear_combination -hftc
  -- Apply `gronwall_continuous` to `E(t) = (‖u t‖ + ‖u' t‖ / ‖lam‖) * exp(-|lam.im| * (t - t₀))`
  let E : ℝ → ℝ := fun t => (‖u t‖ + ‖u' t‖ / ‖lam‖) * Real.exp (-|lam.im| * (t - t₀))
  let g : ℝ → ℝ := fun s => (2 / ‖lam‖) * ‖q s‖
  have hE_cont : ContinuousOn E (Icc t₀ t₁) :=
    ((continuous_norm.comp_continuousOn hu_cont).add
      ((continuous_norm.comp_continuousOn hu'_cont).div_const _)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hg_cont : ContinuousOn g (Icc t₀ t₁) :=
    continuousOn_const.mul (continuous_norm.comp_continuousOn hq_cont)
  have hg_nn : ∀ t ∈ Icc t₀ t₁, 0 ≤ g t := fun t _ => by positivity
  have him_mul : ∀ x : ℝ, 0 ≤ x → |(lam * (x : ℂ)).im| = |lam.im| * x := fun x hx => by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      abs_mul, abs_of_nonneg hx]
  have hineq : ∀ t ∈ Icc t₀ t₁, E t ≤ 2 * (‖u t₀‖ + ‖u' t₀‖ / ‖lam‖) + ∫ s in t₀..t, g s * E s := by
    intro t ht
    have hdt : 0 ≤ t - t₀ := sub_nonneg.mpr ht.1
    -- Bound `‖u t‖`
    have hbd_u : ‖u t‖ ≤ (‖u t₀‖ + ‖u' t₀‖ / ‖lam‖) * Real.exp (|lam.im| * (t - t₀)) +
        ∫ s in t₀..t, (1 / ‖lam‖) * Real.exp (|lam.im| * (t - s)) * (‖q s‖ * ‖u s‖) := by
      rw [hvop_u t ht]
      have h1 : ‖Complex.cos (lam * ((t - t₀ : ℝ) : ℂ)) * u t₀ +
          Complex.sin (lam * ((t - t₀ : ℝ) : ℂ)) / lam * u' t₀‖ ≤
          (‖u t₀‖ + ‖u' t₀‖ / ‖lam‖) * Real.exp (|lam.im| * (t - t₀)) := by
        calc _ ≤ ‖Complex.cos (lam * ((t - t₀ : ℝ) : ℂ)) * u t₀‖ +
                ‖Complex.sin (lam * ((t - t₀ : ℝ) : ℂ)) / lam * u' t₀‖ := norm_add_le _ _
          _ = ‖Complex.cos (lam * ((t - t₀ : ℝ) : ℂ))‖ * ‖u t₀‖ +
              ‖Complex.sin (lam * ((t - t₀ : ℝ) : ℂ))‖ / ‖lam‖ * ‖u' t₀‖ := by
              rw [norm_mul, norm_mul, norm_div]
          _ ≤ Real.exp (|lam.im| * (t - t₀)) * ‖u t₀‖ +
              Real.exp (|lam.im| * (t - t₀)) / ‖lam‖ * ‖u' t₀‖ := by
              have hc := norm_cos_le_exp_abs_im (lam * ((t - t₀ : ℝ) : ℂ))
              have hs := norm_sin_le_exp_abs_im (lam * ((t - t₀ : ℝ) : ℂ))
              rw [him_mul (t - t₀) hdt] at hc hs
              gcongr
          _ = (‖u t₀‖ + ‖u' t₀‖ / ‖lam‖) * Real.exp (|lam.im| * (t - t₀)) := by ring
      have h2 : ‖∫ s in t₀..t, Complex.sin (lam * ((t - s : ℝ) : ℂ)) / lam * (q s * u s)‖ ≤
          ∫ s in t₀..t, (1 / ‖lam‖) * Real.exp (|lam.im| * (t - s)) * (‖q s‖ * ‖u s‖) := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ ?_
        · exact ae_of_all _ fun s hs => by
            rw [norm_mul, norm_div, norm_mul]
            have hsin := norm_sin_le_exp_abs_im (lam * ((t - s : ℝ) : ℂ))
            rw [him_mul (t - s) (sub_nonneg.mpr hs.2)] at hsin
            calc ‖Complex.sin (lam * ((t - s : ℝ) : ℂ))‖ / ‖lam‖ * (‖q s‖ * ‖u s‖)
                ≤ Real.exp (|lam.im| * (t - s)) / ‖lam‖ * (‖q s‖ * ‖u s‖) := by gcongr
              _ = (1 / ‖lam‖) * Real.exp (|lam.im| * (t - s)) * (‖q s‖ * ‖u s‖) := by ring
        · exact ContinuousOn.intervalIntegrable_of_Icc ht.1
            ((continuousOn_const.mul (Real.continuous_exp.comp
              (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul
              ((continuous_norm.comp_continuousOn (hq_cont.mono (Icc_subset_Icc_right ht.2))).mul
                (continuous_norm.comp_continuousOn (hu_cont.mono (Icc_subset_Icc_right ht.2)))))
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    -- Bound `‖u' t‖ / ‖lam‖`
    have hbd_u' : ‖u' t‖ / ‖lam‖ ≤ (‖u t₀‖ + ‖u' t₀‖ / ‖lam‖) * Real.exp (|lam.im| * (t - t₀)) +
        ∫ s in t₀..t, (1 / ‖lam‖) * Real.exp (|lam.im| * (t - s)) * (‖q s‖ * ‖u s‖) := by
      rw [hvop_u' t ht]
      have h1 : ‖Complex.cos (lam * ((t - t₀ : ℝ) : ℂ)) * u' t₀ -
          lam * Complex.sin (lam * ((t - t₀ : ℝ) : ℂ)) * u t₀‖ / ‖lam‖ ≤
          (‖u t₀‖ + ‖u' t₀‖ / ‖lam‖) * Real.exp (|lam.im| * (t - t₀)) := by
        calc _ ≤ (‖Complex.cos (lam * ((t - t₀ : ℝ) : ℂ)) * u' t₀‖ +
                ‖lam * Complex.sin (lam * ((t - t₀ : ℝ) : ℂ)) * u t₀‖) / ‖lam‖ := by
                gcongr; exact norm_sub_le _ _
          _ = (‖Complex.cos (lam * ((t - t₀ : ℝ) : ℂ))‖ * ‖u' t₀‖ +
              ‖lam‖ * ‖Complex.sin (lam * ((t - t₀ : ℝ) : ℂ))‖ * ‖u t₀‖) / ‖lam‖ := by
              rw [norm_mul, norm_mul, norm_mul]
          _ ≤ (Real.exp (|lam.im| * (t - t₀)) * ‖u' t₀‖ +
              ‖lam‖ * Real.exp (|lam.im| * (t - t₀)) * ‖u t₀‖) / ‖lam‖ := by
              have hc := norm_cos_le_exp_abs_im (lam * ((t - t₀ : ℝ) : ℂ))
              have hs := norm_sin_le_exp_abs_im (lam * ((t - t₀ : ℝ) : ℂ))
              rw [him_mul (t - t₀) hdt] at hc hs
              gcongr
          _ = (‖u t₀‖ + ‖u' t₀‖ / ‖lam‖) * Real.exp (|lam.im| * (t - t₀)) := by
              field_simp [ne_of_gt hlam_pos]; ring
      have h2 : ‖∫ s in t₀..t, Complex.cos (lam * ((t - s : ℝ) : ℂ)) * (q s * u s)‖ / ‖lam‖ ≤
          ∫ s in t₀..t, (1 / ‖lam‖) * Real.exp (|lam.im| * (t - s)) * (‖q s‖ * ‖u s‖) := by
        rw [div_eq_mul_inv, mul_comm]
        have hle : ‖∫ s in t₀..t, Complex.cos (lam * ((t - s : ℝ) : ℂ)) * (q s * u s)‖ ≤
            ∫ s in t₀..t, Real.exp (|lam.im| * (t - s)) * (‖q s‖ * ‖u s‖) := by
          refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ ?_
          · exact ae_of_all _ fun s hs => by
              rw [norm_mul, norm_mul]
              have hcos := norm_cos_le_exp_abs_im (lam * ((t - s : ℝ) : ℂ))
              rw [him_mul (t - s) (sub_nonneg.mpr hs.2)] at hcos
              gcongr
          · exact ContinuousOn.intervalIntegrable_of_Icc ht.1
              ((Real.continuous_exp.comp
                (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
                ((continuous_norm.comp_continuousOn (hq_cont.mono (Icc_subset_Icc_right ht.2))).mul
                  (continuous_norm.comp_continuousOn (hu_cont.mono (Icc_subset_Icc_right ht.2)))))
        have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hlam_pos))
        refine hmul.trans ?_
        rw [← intervalIntegral.integral_const_mul]
        apply le_of_eq
        refine intervalIntegral.integral_congr fun s _ => ?_
        ring
      calc ‖(Complex.cos (lam * ((t - t₀ : ℝ) : ℂ)) * u' t₀ -
            lam * Complex.sin (lam * ((t - t₀ : ℝ) : ℂ)) * u t₀) +
            ∫ s in t₀..t, Complex.cos (lam * ((t - s : ℝ) : ℂ)) * (q s * u s)‖ / ‖lam‖
          ≤ (‖Complex.cos (lam * ((t - t₀ : ℝ) : ℂ)) * u' t₀ -
              lam * Complex.sin (lam * ((t - t₀ : ℝ) : ℂ)) * u t₀‖ +
             ‖∫ s in t₀..t, Complex.cos (lam * ((t - s : ℝ) : ℂ)) * (q s * u s)‖) / ‖lam‖ := by
              gcongr; exact norm_add_le _ _
        _ = ‖Complex.cos (lam * ((t - t₀ : ℝ) : ℂ)) * u' t₀ -
              lam * Complex.sin (lam * ((t - t₀ : ℝ) : ℂ)) * u t₀‖ / ‖lam‖ +
            ‖∫ s in t₀..t, Complex.cos (lam * ((t - s : ℝ) : ℂ)) * (q s * u s)‖ / ‖lam‖ := add_div _ _ _
        _ ≤ _ := add_le_add h1 h2
    -- Combine `hbd_u` and `hbd_u'` and multiply by `exp(-|lam.im| * (t - t₀))`
    have hsum := add_le_add hbd_u hbd_u'
    have hmul := mul_le_mul_of_nonneg_right hsum (le_of_lt (Real.exp_pos (-|lam.im| * (t - t₀))))
    calc E t
        ≤ (2 * (‖u t₀‖ + ‖u' t₀‖ / ‖lam‖) * Real.exp (|lam.im| * (t - t₀)) +
            2 * ∫ s in t₀..t, (1 / ‖lam‖) * Real.exp (|lam.im| * (t - s)) * (‖q s‖ * ‖u s‖)) *
            Real.exp (-|lam.im| * (t - t₀)) := by
          exact hmul.trans (le_of_eq (by ring))
      _ = 2 * (‖u t₀‖ + ‖u' t₀‖ / ‖lam‖) +
          ∫ s in t₀..t, (2 / ‖lam‖) * ‖q s‖ * (‖u s‖ * Real.exp (-|lam.im| * (s - t₀))) := by
          rw [add_mul, mul_assoc (2 * (‖u t₀‖ + ‖u' t₀‖ / ‖lam‖)), ← Real.exp_add]
          have h0 : |lam.im| * (t - t₀) + -|lam.im| * (t - t₀) = 0 := by ring
          rw [h0, Real.exp_zero, mul_one, mul_assoc 2, ← intervalIntegral.integral_mul_const,
            ← intervalIntegral.integral_const_mul]
          congr 1
          refine intervalIntegral.integral_congr fun s _ => ?_
          have hexp : Real.exp (|lam.im| * (t - s)) * Real.exp (-|lam.im| * (t - t₀)) =
              Real.exp (-|lam.im| * (s - t₀)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc 2 * ((1 / ‖lam‖) * Real.exp (|lam.im| * (t - s)) * (‖q s‖ * ‖u s‖) *
                Real.exp (-|lam.im| * (t - t₀)))
              = (2 / ‖lam‖) * ‖q s‖ * (‖u s‖ * (Real.exp (|lam.im| * (t - s)) *
                Real.exp (-|lam.im| * (t - t₀)))) := by ring
            _ = (2 / ‖lam‖) * ‖q s‖ * (‖u s‖ * Real.exp (-|lam.im| * (s - t₀))) := by rw [hexp]
      _ ≤ 2 * (‖u t₀‖ + ‖u' t₀‖ / ‖lam‖) + ∫ s in t₀..t, g s * E s := by
          gcongr
          refine intervalIntegral.integral_mono_on ht.1 ?_ ?_ fun s _ => ?_
          · exact ContinuousOn.intervalIntegrable_of_Icc ht.1
              ((continuousOn_const.mul (continuous_norm.comp_continuousOn (hq_cont.mono (Icc_subset_Icc_right ht.2)))).mul
                ((continuous_norm.comp_continuousOn (hu_cont.mono (Icc_subset_Icc_right ht.2))).mul
                  (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn))
          · exact ((hg_cont.mono (Icc_subset_Icc_right ht.2)).mul
              (hE_cont.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
          · simp only [g, E]
            have hle : ‖u s‖ ≤ ‖u s‖ + ‖u' s‖ / ‖lam‖ := by linarith [div_nonneg (norm_nonneg (u' s)) (le_of_lt hlam_pos)]
            have hnn : 0 ≤ (2 / ‖lam‖) * ‖q s‖ := by positivity
            have hexp_nn : 0 ≤ Real.exp (-|lam.im| * (s - t₀)) := le_of_lt (Real.exp_pos _)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hexp_nn) hnn
  intro t ht
  have hgr := gronwall_continuous ht₀₁ (by positivity) hE_cont hg_cont hg_nn hineq t ht
  have hmul := mul_le_mul_of_nonneg_right hgr (le_of_lt (Real.exp_pos (|lam.im| * (t - t₀))))
  have h1 : E t * Real.exp (|lam.im| * (t - t₀)) = ‖u t‖ + ‖u' t‖ / ‖lam‖ := by
    simp only [E, mul_assoc, ← Real.exp_add]
    have : -|lam.im| * (t - t₀) + |lam.im| * (t - t₀) = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  rw [h1] at hmul
  refine hmul.trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add, intervalIntegral.integral_const_mul]
  congr 2; ring

/-- Helper relating `x^p` and `(bracket x)^p` on `(0, r]` (`0 < r ≤ 1`) for any real `p`. -/
lemma rpow_le_const_mul_bracket_rpow {r : ℝ} (_hr0 : 0 < r) (hr1 : r ≤ 1) (p : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → x ≤ r → x ^ p ≤ C * bracket x ^ p := by
  refine ⟨max (2 ^ p) 1, by positivity, fun x hx0 hxr => ?_⟩
  have hx1 : |x| ≤ 1 := by rw [abs_of_pos hx0]; exact hxr.trans hr1
  have hlo : x / 2 ≤ bracket x := by
    have := half_abs_le_bracket hx1
    rwa [abs_of_pos hx0] at this
  have hhi : bracket x ≤ x := by
    have := bracket_le_abs x
    rwa [abs_of_pos hx0] at this
  by_cases hp : 0 ≤ p
  · have h1 : (x / 2) ^ p ≤ bracket x ^ p := Real.rpow_le_rpow (by positivity) hlo hp
    rw [Real.div_rpow (le_of_lt hx0) (by norm_num : (0 : ℝ) ≤ 2), div_le_iff₀ (Real.rpow_pos_of_pos two_pos p)] at h1
    have hbp_nn : 0 ≤ bracket x ^ p := Real.rpow_nonneg (bracket_nonneg x) p
    calc x ^ p ≤ bracket x ^ p * 2 ^ p := h1
      _ = 2 ^ p * bracket x ^ p := mul_comm _ _
      _ ≤ max (2 ^ p) 1 * bracket x ^ p := mul_le_mul_of_nonneg_right (le_max_left (2 ^ p) 1) hbp_nn
  · push Not at hp
    have h1 : x ^ p ≤ bracket x ^ p :=
      Real.rpow_le_rpow_of_nonpos (bracket_pos (ne_of_gt hx0)) hhi (le_of_lt hp)
    have hbp_nn : 0 ≤ bracket x ^ p := Real.rpow_nonneg (bracket_nonneg x) p
    calc x ^ p ≤ 1 * bracket x ^ p := by linarith
      _ ≤ max (2 ^ p) 1 * bracket x ^ p := mul_le_mul_of_nonneg_right (le_max_right (2 ^ p) 1) hbp_nn

/-- Helper relating `1` and `(bracket x)^p` on `[r, ∞)` (`0 < r ≤ 1`) for any real `p`. -/
lemma one_le_const_mul_bracket_rpow {r : ℝ} (hr0 : 0 < r) (_hr1 : r ≤ 1) (p : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, r ≤ x → 1 ≤ C * bracket x ^ p := by
  have hbr_pos : 0 < bracket r := bracket_pos (ne_of_gt hr0)
  refine ⟨max ((bracket r) ^ (-p)) 1, by positivity, fun x hx => ?_⟩
  have hlo : bracket r ≤ bracket x := bracket_mono (le_of_lt hr0) hx
  have hhi : bracket x ≤ 1 := bracket_le_one x
  have hbx_pos : 0 < bracket x := lt_of_lt_of_le hbr_pos hlo
  by_cases hp : 0 ≤ p
  · have h1 : bracket r ^ p ≤ bracket x ^ p := Real.rpow_le_rpow (le_of_lt hbr_pos) hlo hp
    have h2 : 1 ≤ bracket r ^ (-p) * bracket x ^ p := by
      calc (1 : ℝ) = bracket r ^ (-p) * bracket r ^ p := by
            rw [← Real.rpow_add hbr_pos, neg_add_cancel, Real.rpow_zero]
        _ ≤ bracket r ^ (-p) * bracket x ^ p := by gcongr
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt (Real.rpow_pos_of_pos hbx_pos p)))
  · push Not at hp
    have h1 : (1 : ℝ) ≤ bracket x ^ p := by
      simpa using Real.rpow_le_rpow_of_nonpos hbx_pos hhi (le_of_lt hp)
    calc (1 : ℝ) ≤ 1 * bracket x ^ p := by linarith
      _ ≤ max ((bracket r) ^ (-p)) 1 * bracket x ^ p := by gcongr; exact le_max_right _ _

/-- Global uniform bounds on `eBessel ν lam t` and `deriv (eBessel ν lam) t` for all `ν > -1`,
`lam ≠ 0`, and `t > 0`, proved via power series on `‖lam‖ * t ≤ r` and 2nd-order ODE Grönwall
on `‖lam‖ * t ≥ r`. -/
lemma norm_eBessel_le {ν : ℝ} (hν : -1 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℂ), lam ≠ 0 → ∀ (t : ℝ), 0 < t →
      ‖eBessel ν lam t‖ ≤
        C * (bracket (‖lam‖ * t) ^ (ν + 1 / 2) / ‖lam‖ ^ (ν + 1 / 2)) * Real.exp (|lam.im| * t) ∧
      ‖deriv (eBessel ν lam) t‖ ≤
        C * (bracket (‖lam‖ * t) ^ (ν - 1 / 2) / ‖lam‖ ^ (ν - 1 / 2)) * Real.exp (|lam.im| * t) := by
  obtain ⟨r, c₁, c₂, hr0, hr1, _, hc₂, hser⟩ := exists_small_bessel_radius hν
  obtain ⟨Cs1, hCs1_pos, hCs1⟩ := rpow_le_const_mul_bracket_rpow hr0 hr1 (ν + 1 / 2)
  obtain ⟨Cs2, hCs2_pos, hCs2⟩ := rpow_le_const_mul_bracket_rpow hr0 hr1 (ν - 1 / 2)
  obtain ⟨Cl1, hCl1_pos, hCl1⟩ := one_le_const_mul_bracket_rpow hr0 hr1 (ν + 1 / 2)
  obtain ⟨Cl2, hCl2_pos, hCl2⟩ := one_le_const_mul_bracket_rpow hr0 hr1 (ν - 1 / 2)
  -- Small-argument constants
  set A0 := c₂ / 2 ^ ν
  set A1 := (|ν + 1 / 2| * c₂ + r ^ 2 * c₂ / 2) / 2 ^ ν
  have hsmall : ∀ (lam : ℂ), lam ≠ 0 → ∀ (t : ℝ), 0 < t → ‖lam‖ * t ≤ r →
      ‖eBessel ν lam t‖ ≤ A0 * t ^ (ν + 1 / 2) ∧
      ‖deriv (eBessel ν lam) t‖ ≤ A1 * t ^ (ν - 1 / 2) := by
    intro lam hlam t ht hlt
    have hw : ‖lam * (t : ℂ)‖ ≤ r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]; exact hlt
    have hs := hser (lam * (t : ℂ)) hw
    have h2ν_pos : 0 < (2 : ℝ) ^ ν := Real.rpow_pos_of_pos two_pos ν
    have hbd0 : ‖eBessel ν lam t‖ ≤ A0 * t ^ (ν + 1 / 2) := by
      unfold eBessel
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos (Real.rpow_pos_of_pos ht _) h2ν_pos)]
      calc t ^ (ν + 1 / 2) / 2 ^ ν * ‖besselSeries ν (lam * (t : ℂ))‖
          ≤ t ^ (ν + 1 / 2) / 2 ^ ν * c₂ := by gcongr; exact hs.2.1
        _ = A0 * t ^ (ν + 1 / 2) := by simp only [A0]; ring
    have hbd1 : ‖deriv (eBessel ν lam) t‖ ≤ A1 * t ^ (ν - 1 / 2) := by
      rw [(hasDerivAt_eBessel hν lam ht).deriv]
      have hbd_next : ‖eBessel (ν + 1) lam t‖ ≤ c₂ / (2 * 2 ^ ν) * (t * t ^ (ν + 1 / 2)) := by
        unfold eBessel
        have h2ν1 : (2 : ℝ) ^ (ν + 1) = 2 * 2 ^ ν := by rw [Real.rpow_add two_pos, Real.rpow_one]; ring
        have htp : t ^ ((ν + 1) + 1 / 2) = t * t ^ (ν + 1 / 2) := by
          have : (ν + 1) + 1 / 2 = (ν + 1 / 2) + 1 := by ring
          rw [this, Real.rpow_add ht, Real.rpow_one]; ring
        rw [h2ν1, htp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos (mul_pos ht (Real.rpow_pos_of_pos ht _)) (by positivity))]
        calc t * t ^ (ν + 1 / 2) / (2 * 2 ^ ν) * ‖besselSeries (ν + 1) (lam * (t : ℂ))‖
            ≤ t * t ^ (ν + 1 / 2) / (2 * 2 ^ ν) * c₂ := by gcongr; exact hs.2.2
          _ = c₂ / (2 * 2 ^ ν) * (t * t ^ (ν + 1 / 2)) := by ring
      have hpow_sub : t ^ (ν + 1 / 2) / t = t ^ (ν - 1 / 2) := by
        rw [← Real.rpow_sub_one (ne_of_gt ht)]; congr 1; ring
      have hpow_add : t * t ^ (ν + 1 / 2) = t ^ 2 * t ^ (ν - 1 / 2) := by
        rw [← hpow_sub]; field_simp [ne_of_gt ht]
      calc ‖((ν + 1 / 2 : ℝ) : ℂ) / (t : ℂ) * eBessel ν lam t - lam ^ 2 * eBessel (ν + 1) lam t‖
          ≤ ‖((ν + 1 / 2 : ℝ) : ℂ) / (t : ℂ) * eBessel ν lam t‖ +
            ‖lam ^ 2 * eBessel (ν + 1) lam t‖ := norm_sub_le _ _
        _ = |ν + 1 / 2| / t * ‖eBessel ν lam t‖ + ‖lam‖ ^ 2 * ‖eBessel (ν + 1) lam t‖ := by
            rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, norm_mul, norm_pow]
        _ ≤ |ν + 1 / 2| / t * (A0 * t ^ (ν + 1 / 2)) +
            ‖lam‖ ^ 2 * (c₂ / (2 * 2 ^ ν) * (t * t ^ (ν + 1 / 2))) := by gcongr
        _ = |ν + 1 / 2| * A0 * (t ^ (ν + 1 / 2) / t) +
            (‖lam‖ * t) ^ 2 * (c₂ / (2 * 2 ^ ν)) * (t ^ (ν - 1 / 2)) := by
            rw [hpow_add]; ring
        _ ≤ |ν + 1 / 2| * A0 * t ^ (ν - 1 / 2) +
            r ^ 2 * (c₂ / (2 * 2 ^ ν)) * t ^ (ν - 1 / 2) := by
            rw [hpow_sub]
            have hsq : (‖lam‖ * t) ^ 2 ≤ r ^ 2 :=
              pow_le_pow_left₀ (by positivity) hlt 2
            gcongr
        _ = A1 * t ^ (ν - 1 / 2) := by simp only [A0, A1]; ring
    exact ⟨hbd0, hbd1⟩
  -- Large-argument constant via Grönwall from `t₀ = r / ‖lam‖`
  set Gconst := 2 * (A0 * r ^ (ν + 1 / 2) + A1 * r ^ (ν - 1 / 2)) *
    Real.exp (2 * |ν ^ 2 - 1 / 4| / r)
  set C := max (max (A0 * Cs1) (A1 * Cs2)) (max (Gconst * Cl1) (Gconst * Cl2)) + 1
  refine ⟨C, by positivity, fun lam hlam t ht => ?_⟩
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  by_cases hlt : ‖lam‖ * t ≤ r
  · obtain ⟨h0, h1⟩ := hsmall lam hlam t ht hlt
    have hexp1 : 1 ≤ Real.exp (|lam.im| * t) := Real.one_le_exp (by positivity)
    have htp1 : t ^ (ν + 1 / 2) ≤ Cs1 * (bracket (‖lam‖ * t) ^ (ν + 1 / 2) / ‖lam‖ ^ (ν + 1 / 2)) := by
      have := hCs1 (‖lam‖ * t) (mul_pos hlam_pos ht) hlt
      rw [Real.mul_rpow (le_of_lt hlam_pos) (le_of_lt ht)] at this
      rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hlam_pos _)]
      linarith
    have htp2 : t ^ (ν - 1 / 2) ≤ Cs2 * (bracket (‖lam‖ * t) ^ (ν - 1 / 2) / ‖lam‖ ^ (ν - 1 / 2)) := by
      have := hCs2 (‖lam‖ * t) (mul_pos hlam_pos ht) hlt
      rw [Real.mul_rpow (le_of_lt hlam_pos) (le_of_lt ht)] at this
      rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hlam_pos _)]
      linarith
    have hbr_nn1 : 0 ≤ bracket (‖lam‖ * t) ^ (ν + 1 / 2) / ‖lam‖ ^ (ν + 1 / 2) :=
      div_nonneg (Real.rpow_nonneg (bracket_nonneg _) _) (Real.rpow_nonneg (le_of_lt hlam_pos) _)
    have hbr_nn2 : 0 ≤ bracket (‖lam‖ * t) ^ (ν - 1 / 2) / ‖lam‖ ^ (ν - 1 / 2) :=
      div_nonneg (Real.rpow_nonneg (bracket_nonneg _) _) (Real.rpow_nonneg (le_of_lt hlam_pos) _)
    constructor
    · calc ‖eBessel ν lam t‖ ≤ A0 * t ^ (ν + 1 / 2) := h0
        _ ≤ A0 * (Cs1 * (bracket (‖lam‖ * t) ^ (ν + 1 / 2) / ‖lam‖ ^ (ν + 1 / 2))) := by
            have hA0 : 0 ≤ A0 := by positivity
            gcongr
        _ = (A0 * Cs1) * (bracket (‖lam‖ * t) ^ (ν + 1 / 2) / ‖lam‖ ^ (ν + 1 / 2)) * 1 := by ring
        _ ≤ C * (bracket (‖lam‖ * t) ^ (ν + 1 / 2) / ‖lam‖ ^ (ν + 1 / 2)) * Real.exp (|lam.im| * t) := by
            have hleC : A0 * Cs1 ≤ C := by
              have : A0 * Cs1 ≤ max (max (A0 * Cs1) (A1 * Cs2)) (max (Gconst * Cl1) (Gconst * Cl2)) :=
                (le_max_left _ _).trans (le_max_left _ _)
              linarith
            exact mul_le_mul (mul_le_mul_of_nonneg_right hleC hbr_nn1) hexp1 zero_le_one
              (mul_nonneg (by positivity) hbr_nn1)
    · calc ‖deriv (eBessel ν lam) t‖ ≤ A1 * t ^ (ν - 1 / 2) := h1
        _ ≤ A1 * (Cs2 * (bracket (‖lam‖ * t) ^ (ν - 1 / 2) / ‖lam‖ ^ (ν - 1 / 2))) := by
            have hA1 : 0 ≤ A1 := by positivity
            gcongr
        _ = (A1 * Cs2) * (bracket (‖lam‖ * t) ^ (ν - 1 / 2) / ‖lam‖ ^ (ν - 1 / 2)) * 1 := by ring
        _ ≤ C * (bracket (‖lam‖ * t) ^ (ν - 1 / 2) / ‖lam‖ ^ (ν - 1 / 2)) * Real.exp (|lam.im| * t) := by
            have hleC : A1 * Cs2 ≤ C := by
              have : A1 * Cs2 ≤ max (max (A0 * Cs1) (A1 * Cs2)) (max (Gconst * Cl1) (Gconst * Cl2)) :=
                (le_max_right _ _).trans (le_max_left _ _)
              linarith
            exact mul_le_mul (mul_le_mul_of_nonneg_right hleC hbr_nn2) hexp1 zero_le_one
              (mul_nonneg (by positivity) hbr_nn2)
  · push Not at hlt
    set t₀ := r / ‖lam‖
    have ht₀_pos : 0 < t₀ := div_pos hr0 hlam_pos
    have ht₀_le : t₀ ≤ t := by
      rw [div_le_iff₀ hlam_pos]; linarith
    have hlt₀ : ‖lam‖ * t₀ ≤ r := by
      simp only [t₀, mul_div_cancel₀ _ (ne_of_gt hlam_pos)]; exact le_rfl
    obtain ⟨h0_t₀, h1_t₀⟩ := hsmall lam hlam t₀ ht₀_pos hlt₀
    -- Apply `ode2_gronwall_bound` on `[t₀, t]`
    let q : ℝ → ℂ := fun s => (((ν ^ 2 - 1 / 4 : ℝ) : ℂ) / (s : ℂ) ^ 2)
    have hq_cont : ContinuousOn q (Icc t₀ t) :=
      continuousOn_const.div (Complex.continuous_ofReal.pow 2).continuousOn fun s hs =>
        pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le ht₀_pos hs.1)))
    have hgr := ode2_gronwall_bound ht₀_le hlam
      (u := eBessel ν lam) (u' := deriv (eBessel ν lam)) (q := q)
      (fun s hs => (hasDerivAt_eBessel hν lam (lt_of_lt_of_le ht₀_pos hs.1)).differentiableAt.hasDerivAt)
      (fun s hs => by
        have := hasDerivAt_deriv_eBessel hν lam (lt_of_lt_of_le ht₀_pos hs.1)
        refine this.congr_deriv ?_; simp only [q]; ring)
      hq_cont t ⟨ht₀_le, le_rfl⟩
    -- Bound the integral `∫ s in t₀..t, ‖q s‖ ≤ |ν^2 - 1/4| / t₀`
    have hint_q : ∫ s in t₀..t, ‖q s‖ ≤ |ν ^ 2 - 1 / 4| / t₀ := by
      have heq_q : ∀ s ∈ Set.uIcc t₀ t, ‖q s‖ = |ν ^ 2 - 1 / 4| / s ^ 2 := by
        intro s hs
        rw [Set.uIcc_of_le ht₀_le] at hs
        have hs0 : 0 < s := lt_of_lt_of_le ht₀_pos hs.1
        simp only [q, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow, abs_of_pos hs0]
      rw [intervalIntegral.integral_congr heq_q]
      have hhas : ∀ s ∈ Set.uIcc t₀ t,
          HasDerivAt (fun x : ℝ => -(|ν ^ 2 - 1 / 4| * x⁻¹)) (|ν ^ 2 - 1 / 4| / s ^ 2) s := by
        intro s hs
        rw [Set.uIcc_of_le ht₀_le] at hs
        have hs0 : s ≠ 0 := ne_of_gt (lt_of_lt_of_le ht₀_pos hs.1)
        simpa [div_eq_mul_inv, Pi.neg_def] using ((hasDerivAt_inv hs0).const_mul |ν ^ 2 - 1 / 4|).neg
      have hint : IntervalIntegrable (fun s : ℝ => |ν ^ 2 - 1 / 4| / s ^ 2) volume t₀ t :=
        ContinuousOn.intervalIntegrable_of_Icc ht₀_le
          (continuousOn_const.div (continuousOn_id.pow 2) fun s hs =>
            pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ht₀_pos hs.1)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhas hint]
      have hinv_nn : 0 ≤ |ν ^ 2 - 1 / 4| * t⁻¹ := by positivity
      linarith [div_eq_mul_inv |ν ^ 2 - 1 / 4| t₀]
    -- Bound initial energy at `t₀`: `‖u t₀‖ + ‖u' t₀‖ / ‖lam‖ ≤ (A0 r^(ν+1/2) + A1 r^(ν-1/2)) / ‖lam‖^(ν+1/2)`
    have hinit : ‖eBessel ν lam t₀‖ + ‖deriv (eBessel ν lam) t₀‖ / ‖lam‖ ≤
        (A0 * r ^ (ν + 1 / 2) + A1 * r ^ (ν - 1 / 2)) / ‖lam‖ ^ (ν + 1 / 2) := by
      have h0' : ‖eBessel ν lam t₀‖ ≤ A0 * r ^ (ν + 1 / 2) / ‖lam‖ ^ (ν + 1 / 2) := by
        calc ‖eBessel ν lam t₀‖ ≤ A0 * (r / ‖lam‖) ^ (ν + 1 / 2) := h0_t₀
          _ = A0 * r ^ (ν + 1 / 2) / ‖lam‖ ^ (ν + 1 / 2) := by
              rw [Real.div_rpow (le_of_lt hr0) (le_of_lt hlam_pos)]; ring
      have h1' : ‖deriv (eBessel ν lam) t₀‖ / ‖lam‖ ≤ A1 * r ^ (ν - 1 / 2) / ‖lam‖ ^ (ν + 1 / 2) := by
        have hlam_pow : ‖lam‖ ^ (ν - 1 / 2) * ‖lam‖ = ‖lam‖ ^ (ν + 1 / 2) := by
          rw [← Real.rpow_add_one (ne_of_gt hlam_pos)]; congr 1; ring
        calc ‖deriv (eBessel ν lam) t₀‖ / ‖lam‖
            ≤ A1 * (r / ‖lam‖) ^ (ν - 1 / 2) / ‖lam‖ := by gcongr
          _ = A1 * r ^ (ν - 1 / 2) / (‖lam‖ ^ (ν - 1 / 2) * ‖lam‖) := by
              rw [Real.div_rpow (le_of_lt hr0) (le_of_lt hlam_pos)]; ring
          _ = A1 * r ^ (ν - 1 / 2) / ‖lam‖ ^ (ν + 1 / 2) := by rw [hlam_pow]
      rw [add_div]; linarith
    have hexp_le : Real.exp (|lam.im| * (t - t₀) + 2 / ‖lam‖ * ∫ s in t₀..t, ‖q s‖) ≤
        Real.exp (2 * |ν ^ 2 - 1 / 4| / r) * Real.exp (|lam.im| * t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hq_bd : 2 / ‖lam‖ * ∫ s in t₀..t, ‖q s‖ ≤ 2 * |ν ^ 2 - 1 / 4| / r := by
        calc 2 / ‖lam‖ * ∫ s in t₀..t, ‖q s‖
            ≤ 2 / ‖lam‖ * (|ν ^ 2 - 1 / 4| / t₀) := by gcongr
          _ = 2 * |ν ^ 2 - 1 / 4| / r := by
              simp only [t₀]; field_simp [ne_of_gt hlam_pos, ne_of_gt hr0]
      have hsub : |lam.im| * (t - t₀) ≤ |lam.im| * t := by nlinarith [abs_nonneg lam.im]
      linarith
    have hcomb : ‖eBessel ν lam t‖ + ‖deriv (eBessel ν lam) t‖ / ‖lam‖ ≤
        Gconst / ‖lam‖ ^ (ν + 1 / 2) * Real.exp (|lam.im| * t) := by
      calc ‖eBessel ν lam t‖ + ‖deriv (eBessel ν lam) t‖ / ‖lam‖
          ≤ 2 * (‖eBessel ν lam t₀‖ + ‖deriv (eBessel ν lam) t₀‖ / ‖lam‖) *
              Real.exp (|lam.im| * (t - t₀) + 2 / ‖lam‖ * ∫ s in t₀..t, ‖q s‖) := hgr
        _ ≤ 2 * ((A0 * r ^ (ν + 1 / 2) + A1 * r ^ (ν - 1 / 2)) / ‖lam‖ ^ (ν + 1 / 2)) *
              (Real.exp (2 * |ν ^ 2 - 1 / 4| / r) * Real.exp (|lam.im| * t)) := by
            have hnn1 : 0 ≤ 2 * (‖eBessel ν lam t₀‖ + ‖deriv (eBessel ν lam) t₀‖ / ‖lam‖) := by positivity
            have hnn2 : 0 ≤ Real.exp (|lam.im| * (t - t₀) + 2 / ‖lam‖ * ∫ s in t₀..t, ‖q s‖) :=
              le_of_lt (Real.exp_pos _)
            exact mul_le_mul (by linarith) hexp_le hnn2 (by positivity)
        _ = Gconst / ‖lam‖ ^ (ν + 1 / 2) * Real.exp (|lam.im| * t) := by simp only [Gconst]; ring
    have hb1 := hCl1 (‖lam‖ * t) (le_of_lt hlt)
    have hb2 := hCl2 (‖lam‖ * t) (le_of_lt hlt)
    have hG_nn : 0 ≤ Gconst := by positivity
    have hbr_nn1 : 0 ≤ bracket (‖lam‖ * t) ^ (ν + 1 / 2) / ‖lam‖ ^ (ν + 1 / 2) :=
      div_nonneg (Real.rpow_nonneg (bracket_nonneg _) _) (Real.rpow_nonneg (le_of_lt hlam_pos) _)
    have hbr_nn2 : 0 ≤ bracket (‖lam‖ * t) ^ (ν - 1 / 2) / ‖lam‖ ^ (ν - 1 / 2) :=
      div_nonneg (Real.rpow_nonneg (bracket_nonneg _) _) (Real.rpow_nonneg (le_of_lt hlam_pos) _)
    constructor
    · have h0 : ‖eBessel ν lam t‖ ≤ Gconst / ‖lam‖ ^ (ν + 1 / 2) * Real.exp (|lam.im| * t) :=
        (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (le_of_lt hlam_pos))).trans hcomb
      calc ‖eBessel ν lam t‖
          ≤ Gconst * 1 / ‖lam‖ ^ (ν + 1 / 2) * Real.exp (|lam.im| * t) := by simpa using h0
        _ ≤ Gconst * (Cl1 * bracket (‖lam‖ * t) ^ (ν + 1 / 2)) / ‖lam‖ ^ (ν + 1 / 2) * Real.exp (|lam.im| * t) := by
            gcongr
        _ = (Gconst * Cl1) * (bracket (‖lam‖ * t) ^ (ν + 1 / 2) / ‖lam‖ ^ (ν + 1 / 2)) * Real.exp (|lam.im| * t) := by
            ring
        _ ≤ C * (bracket (‖lam‖ * t) ^ (ν + 1 / 2) / ‖lam‖ ^ (ν + 1 / 2)) * Real.exp (|lam.im| * t) := by
            have hleC : Gconst * Cl1 ≤ C := by
              have : Gconst * Cl1 ≤ max (max (A0 * Cs1) (A1 * Cs2)) (max (Gconst * Cl1) (Gconst * Cl2)) :=
                (le_max_left _ _).trans (le_max_right _ _)
              linarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hleC hbr_nn1) (le_of_lt (Real.exp_pos _))
    · have h1 : ‖deriv (eBessel ν lam) t‖ / ‖lam‖ ≤ Gconst / ‖lam‖ ^ (ν + 1 / 2) * Real.exp (|lam.im| * t) :=
        (le_add_of_nonneg_left (norm_nonneg _)).trans hcomb
      have h1' : ‖deriv (eBessel ν lam) t‖ ≤ Gconst / ‖lam‖ ^ (ν - 1 / 2) * Real.exp (|lam.im| * t) := by
        rw [div_le_iff₀ hlam_pos] at h1
        have hlam_pow : ‖lam‖ ^ (ν + 1 / 2) = ‖lam‖ ^ (ν - 1 / 2) * ‖lam‖ := by
          rw [← Real.rpow_add_one (ne_of_gt hlam_pos)]; congr 1; ring
        rw [hlam_pow] at h1
        calc ‖deriv (eBessel ν lam) t‖
            ≤ Gconst / (‖lam‖ ^ (ν - 1 / 2) * ‖lam‖) * Real.exp (|lam.im| * t) * ‖lam‖ := h1
          _ = Gconst / ‖lam‖ ^ (ν - 1 / 2) * Real.exp (|lam.im| * t) := by
              field_simp [ne_of_gt hlam_pos, ne_of_gt (Real.rpow_pos_of_pos hlam_pos (ν - 1 / 2))]
      calc ‖deriv (eBessel ν lam) t‖
          ≤ Gconst * 1 / ‖lam‖ ^ (ν - 1 / 2) * Real.exp (|lam.im| * t) := by simpa using h1'
        _ ≤ Gconst * (Cl2 * bracket (‖lam‖ * t) ^ (ν - 1 / 2)) / ‖lam‖ ^ (ν - 1 / 2) * Real.exp (|lam.im| * t) := by
            gcongr
        _ = (Gconst * Cl2) * (bracket (‖lam‖ * t) ^ (ν - 1 / 2) / ‖lam‖ ^ (ν - 1 / 2)) * Real.exp (|lam.im| * t) := by
            ring
        _ ≤ C * (bracket (‖lam‖ * t) ^ (ν - 1 / 2) / ‖lam‖ ^ (ν - 1 / 2)) * Real.exp (|lam.im| * t) := by
            have hleC : Gconst * Cl2 ≤ C := by
              have : Gconst * Cl2 ≤ max (max (A0 * Cs1) (A1 * Cs2)) (max (Gconst * Cl1) (Gconst * Cl2)) :=
                (le_max_right _ _).trans (le_max_right _ _)
              linarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hleC hbr_nn2) (le_of_lt (Real.exp_pos _))

/-! ## Section 5c: Global 2nd-order linear ODE existence on `[t₀, ∞)` and Bessel Green's function -/

/-- Differentiating `t ↦ ∫ s in t₀..t, (sin(λ(t-s))/λ) f(s)` twice via angle-subtraction + FTC. -/
lemma hasDerivAt_sin_conv {t₀ : ℝ} {lam : ℂ} (hlam : lam ≠ 0) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ici t₀)) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (fun x : ℝ => ∫ s in t₀..x, Complex.sin (lam * ((x - s : ℝ) : ℂ)) / lam * f s)
      (∫ s in t₀..t, Complex.cos (lam * ((t - s : ℝ) : ℂ)) * f s) t := by
  let Fc : ℝ → ℂ := fun x => ∫ s in t₀..x, Complex.cos (lam * (s : ℂ)) * f s
  let Fs : ℝ → ℂ := fun x => ∫ s in t₀..x, Complex.sin (lam * (s : ℂ)) * f s
  have hc_cont : ContinuousOn (fun s : ℝ => Complex.cos (lam * (s : ℂ)) * f s) (Ici t₀) :=
    (Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul hf
  have hs_cont : ContinuousOn (fun s : ℝ => Complex.sin (lam * (s : ℂ)) * f s) (Ici t₀) :=
    (Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul hf
  have heq : ∀ x : ℝ, t₀ ≤ x →
      (∫ s in t₀..x, Complex.sin (lam * ((x - s : ℝ) : ℂ)) / lam * f s) =
        Complex.sin (lam * (x : ℂ)) / lam * Fc x - Complex.cos (lam * (x : ℂ)) / lam * Fs x := by
    intro x hx
    have hsplit : ∀ s : ℝ, Complex.sin (lam * ((x - s : ℝ) : ℂ)) / lam * f s =
        Complex.sin (lam * (x : ℂ)) / lam * (Complex.cos (lam * (s : ℂ)) * f s) -
        Complex.cos (lam * (x : ℂ)) / lam * (Complex.sin (lam * (s : ℂ)) * f s) := by
      intro s
      have harg : lam * ((x - s : ℝ) : ℂ) = lam * (x : ℂ) - lam * (s : ℂ) := by push_cast; ring
      rw [harg, Complex.sin_sub]; ring
    simp_rw [hsplit]
    have hint1 : IntervalIntegrable (fun s => Complex.sin (lam * (x : ℂ)) / lam * (Complex.cos (lam * (s : ℂ)) * f s)) volume t₀ x :=
      ((hc_cont.mono (Icc_subset_Ici_self)).intervalIntegrable_of_Icc hx).const_mul _
    have hint2 : IntervalIntegrable (fun s => Complex.cos (lam * (x : ℂ)) / lam * (Complex.sin (lam * (s : ℂ)) * f s)) volume t₀ x :=
      ((hs_cont.mono (Icc_subset_Ici_self)).intervalIntegrable_of_Icc hx).const_mul _
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hFc : HasDerivAt Fc (Complex.cos (lam * (t : ℂ)) * f t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hc_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_of_lt ht))
      ((hc_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
      (hc_cont.continuousAt (Ici_mem_nhds ht))
  have hFs : HasDerivAt Fs (Complex.sin (lam * (t : ℂ)) * f t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hs_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_of_lt ht))
      ((hs_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
      (hs_cont.continuousAt (Ici_mem_nhds ht))
  have hsin : HasDerivAt (fun x : ℝ => Complex.sin (lam * (x : ℂ)) / lam)
      (Complex.cos (lam * (t : ℂ))) t := by
    have := (hasDerivAt_comp_mul_ofReal (Complex.hasDerivAt_sin (lam * (t : ℂ)))).div_const lam
    exact this.congr_deriv (by field_simp [hlam])
  have hcos : HasDerivAt (fun x : ℝ => Complex.cos (lam * (x : ℂ)) / lam)
      (-Complex.sin (lam * (t : ℂ))) t := by
    have := (hasDerivAt_comp_mul_ofReal (Complex.hasDerivAt_cos (lam * (t : ℂ)))).div_const lam
    exact this.congr_deriv (by field_simp [hlam])
  have hcomb := (hsin.mul hFc).sub (hcos.mul hFs)
  have hev : (fun x : ℝ => ∫ s in t₀..x, Complex.sin (lam * ((x - s : ℝ) : ℂ)) / lam * f s) =ᶠ[𝓝 t]
      fun x : ℝ => Complex.sin (lam * (x : ℂ)) / lam * Fc x - Complex.cos (lam * (x : ℂ)) / lam * Fs x := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact heq x (le_of_lt hx)
  refine (hcomb.congr_of_eventuallyEq hev).congr_deriv ?_
  have hcos_eq : (∫ s in t₀..t, Complex.cos (lam * ((t - s : ℝ) : ℂ)) * f s) =
      Complex.cos (lam * (t : ℂ)) * Fc t + Complex.sin (lam * (t : ℂ)) * Fs t := by
    have hsplit : ∀ s : ℝ, Complex.cos (lam * ((t - s : ℝ) : ℂ)) * f s =
        Complex.cos (lam * (t : ℂ)) * (Complex.cos (lam * (s : ℂ)) * f s) +
        Complex.sin (lam * (t : ℂ)) * (Complex.sin (lam * (s : ℂ)) * f s) := by
      intro s
      have harg : lam * ((t - s : ℝ) : ℂ) = lam * (t : ℂ) - lam * (s : ℂ) := by push_cast; ring
      rw [harg, Complex.cos_sub]; ring
    simp_rw [hsplit]
    have hint1 : IntervalIntegrable (fun s => Complex.cos (lam * (t : ℂ)) * (Complex.cos (lam * (s : ℂ)) * f s)) volume t₀ t :=
      ((hc_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_of_lt ht)).const_mul _
    have hint2 : IntervalIntegrable (fun s => Complex.sin (lam * (t : ℂ)) * (Complex.sin (lam * (s : ℂ)) * f s)) volume t₀ t :=
      ((hs_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_of_lt ht)).const_mul _
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hcos_eq]
  ring

lemma hasDerivAt_cos_conv {t₀ : ℝ} {lam : ℂ} (hlam : lam ≠ 0) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ici t₀)) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (fun x : ℝ => ∫ s in t₀..x, Complex.cos (lam * ((x - s : ℝ) : ℂ)) * f s)
      (f t - lam ^ 2 * ∫ s in t₀..t, Complex.sin (lam * ((t - s : ℝ) : ℂ)) / lam * f s) t := by
  let Fc : ℝ → ℂ := fun x => ∫ s in t₀..x, Complex.cos (lam * (s : ℂ)) * f s
  let Fs : ℝ → ℂ := fun x => ∫ s in t₀..x, Complex.sin (lam * (s : ℂ)) * f s
  have hc_cont : ContinuousOn (fun s : ℝ => Complex.cos (lam * (s : ℂ)) * f s) (Ici t₀) :=
    (Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul hf
  have hs_cont : ContinuousOn (fun s : ℝ => Complex.sin (lam * (s : ℂ)) * f s) (Ici t₀) :=
    (Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul hf
  have heq : ∀ x : ℝ, t₀ ≤ x →
      (∫ s in t₀..x, Complex.cos (lam * ((x - s : ℝ) : ℂ)) * f s) =
        Complex.cos (lam * (x : ℂ)) * Fc x + Complex.sin (lam * (x : ℂ)) * Fs x := by
    intro x hx
    have hsplit : ∀ s : ℝ, Complex.cos (lam * ((x - s : ℝ) : ℂ)) * f s =
        Complex.cos (lam * (x : ℂ)) * (Complex.cos (lam * (s : ℂ)) * f s) +
        Complex.sin (lam * (x : ℂ)) * (Complex.sin (lam * (s : ℂ)) * f s) := by
      intro s
      have harg : lam * ((x - s : ℝ) : ℂ) = lam * (x : ℂ) - lam * (s : ℂ) := by push_cast; ring
      rw [harg, Complex.cos_sub]; ring
    simp_rw [hsplit]
    have hint1 : IntervalIntegrable (fun s => Complex.cos (lam * (x : ℂ)) * (Complex.cos (lam * (s : ℂ)) * f s)) volume t₀ x :=
      ((hc_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx).const_mul _
    have hint2 : IntervalIntegrable (fun s => Complex.sin (lam * (x : ℂ)) * (Complex.sin (lam * (s : ℂ)) * f s)) volume t₀ x :=
      ((hs_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx).const_mul _
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hFc : HasDerivAt Fc (Complex.cos (lam * (t : ℂ)) * f t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hc_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_of_lt ht))
      ((hc_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
      (hc_cont.continuousAt (Ici_mem_nhds ht))
  have hFs : HasDerivAt Fs (Complex.sin (lam * (t : ℂ)) * f t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hs_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_of_lt ht))
      ((hs_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
      (hs_cont.continuousAt (Ici_mem_nhds ht))
  have hcos : HasDerivAt (fun x : ℝ => Complex.cos (lam * (x : ℂ)))
      (-Complex.sin (lam * (t : ℂ)) * lam) t :=
    hasDerivAt_comp_mul_ofReal (Complex.hasDerivAt_cos (lam * (t : ℂ)))
  have hsin : HasDerivAt (fun x : ℝ => Complex.sin (lam * (x : ℂ)))
      (Complex.cos (lam * (t : ℂ)) * lam) t :=
    hasDerivAt_comp_mul_ofReal (Complex.hasDerivAt_sin (lam * (t : ℂ)))
  have hcomb := (hcos.mul hFc).add (hsin.mul hFs)
  have hev : (fun x : ℝ => ∫ s in t₀..x, Complex.cos (lam * ((x - s : ℝ) : ℂ)) * f s) =ᶠ[𝓝 t]
      fun x : ℝ => Complex.cos (lam * (x : ℂ)) * Fc x + Complex.sin (lam * (x : ℂ)) * Fs x := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact heq x (le_of_lt hx)
  refine (hcomb.congr_of_eventuallyEq hev).congr_deriv ?_
  have hsin_eq : (∫ s in t₀..t, Complex.sin (lam * ((t - s : ℝ) : ℂ)) / lam * f s) =
      Complex.sin (lam * (t : ℂ)) / lam * Fc t - Complex.cos (lam * (t : ℂ)) / lam * Fs t := by
    have hsplit : ∀ s : ℝ, Complex.sin (lam * ((t - s : ℝ) : ℂ)) / lam * f s =
        Complex.sin (lam * (t : ℂ)) / lam * (Complex.cos (lam * (s : ℂ)) * f s) -
        Complex.cos (lam * (t : ℂ)) / lam * (Complex.sin (lam * (s : ℂ)) * f s) := by
      intro s
      have harg : lam * ((t - s : ℝ) : ℂ) = lam * (t : ℂ) - lam * (s : ℂ) := by push_cast; ring
      rw [harg, Complex.sin_sub]; ring
    simp_rw [hsplit]
    have hint1 : IntervalIntegrable (fun s => Complex.sin (lam * (t : ℂ)) / lam * (Complex.cos (lam * (s : ℂ)) * f s)) volume t₀ t :=
      ((hc_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_of_lt ht)).const_mul _
    have hint2 : IntervalIntegrable (fun s => Complex.cos (lam * (t : ℂ)) / lam * (Complex.sin (lam * (s : ℂ)) * f s)) volume t₀ t :=
      ((hs_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_of_lt ht)).const_mul _
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hsin_eq]
  have hpyth := Complex.sin_sq_add_cos_sq (lam * (t : ℂ))
  field_simp [hlam]
  linear_combination f t * hpyth

lemma continuousOn_primitive_Ici {t₀ : ℝ} {f : ℝ → ℂ} (hf : ContinuousOn f (Ici t₀)) :
    ContinuousOn (fun x => ∫ s in t₀..x, f s) (Ici t₀) := by
  intro x hx
  have hx' : t₀ ≤ x := mem_Ici.mp hx
  have hsub : ContinuousOn (fun y => ∫ s in t₀..y, f s) (Icc t₀ (x + 1)) := by
    have hle : t₀ ≤ x + 1 := by linarith
    have hint : IntegrableOn f (Set.uIcc t₀ (x + 1)) volume := by
      rw [Set.uIcc_of_le hle]
      exact (hf.mono Icc_subset_Ici_self).integrableOn_Icc
    simpa [Set.uIcc_of_le hle] using
      intervalIntegral.continuousOn_primitive_interval (a := t₀) (b := x + 1) hint
  refine (hsub x ⟨hx', by linarith⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : x < x + 1))]
    with y hy1 hy2
  exact ⟨hy1, le_of_lt hy2⟩

/-- Global existence of a `C²` solution to `u'' + λ² u = q(t) u` on `[t₀, ∞)` with prescribed
initial values `(y₀, y₁)` at `t₀`, constructed via Picard iteration. -/
lemma exists_ode2_sol_on_Ici {t₀ : ℝ} {lam : ℂ} (hlam : lam ≠ 0) {q : ℝ → ℂ}
    (hq : ContinuousOn q (Ici t₀)) (y₀ y₁ : ℂ) :
    ∃ u u' : ℝ → ℂ,
      ContinuousOn u (Ici t₀) ∧ ContinuousOn u' (Ici t₀) ∧
      u t₀ = y₀ ∧ u' t₀ = y₁ ∧
      (∀ t : ℝ, t₀ < t → HasDerivAt u (u' t) t) ∧
      (∀ t : ℝ, t₀ < t → HasDerivAt u' (q t * u t - lam ^ 2 * u t) t) := by
  let u0 : ℝ → ℂ := fun t =>
    y₀ * Complex.cos (lam * ((t - t₀ : ℝ) : ℂ)) + y₁ / lam * Complex.sin (lam * ((t - t₀ : ℝ) : ℂ))
  let picard : ℕ → ℝ → ℂ := Nat.rec u0 (fun _ prev t =>
    u0 t + ∫ s in t₀..t, Complex.sin (lam * ((t - s : ℝ) : ℂ)) / lam * (q s * prev s))
  let diff : ℕ → ℝ → ℂ := fun n t =>
    match n with
    | 0 => u0 t
    | k + 1 => picard (k + 1) t - picard k t
  have hu0_cont : Continuous u0 :=
    (continuous_const.mul (Complex.continuous_cos.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))))).add
      (continuous_const.mul (Complex.continuous_sin.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))))
  have hpic_cont : ∀ n, ContinuousOn (picard n) (Ici t₀) := by
    intro n
    induction n with
    | zero => exact hu0_cont.continuousOn
    | succ n ih =>
      refine hu0_cont.continuousOn.add ?_
      -- Write the integral via angle subtraction so continuity on `Ici t₀` is immediate!
      have hc_cont : ContinuousOn (fun s : ℝ => Complex.cos (lam * (s : ℂ)) * (q s * picard n s)) (Ici t₀) :=
        (Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul (hq.mul ih)
      have hs_cont : ContinuousOn (fun s : ℝ => Complex.sin (lam * (s : ℂ)) * (q s * picard n s)) (Ici t₀) :=
        (Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul (hq.mul ih)
      have hFc := continuousOn_primitive_Ici hc_cont
      have hFs := continuousOn_primitive_Ici hs_cont
      have hcomb : ContinuousOn (fun x : ℝ =>
          Complex.sin (lam * (x : ℂ)) / lam * (∫ s in t₀..x, Complex.cos (lam * (s : ℂ)) * (q s * picard n s)) -
          Complex.cos (lam * (x : ℂ)) / lam * (∫ s in t₀..x, Complex.sin (lam * (s : ℂ)) * (q s * picard n s))) (Ici t₀) :=
        (((Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal)).div_const lam).continuousOn.mul hFc).sub
          (((Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)).div_const lam).continuousOn.mul hFs)
      refine hcomb.congr fun x hx => ?_
      have hx' : t₀ ≤ x := mem_Ici.mp hx
      change (∫ s in t₀..x, Complex.sin (lam * ((x - s : ℝ) : ℂ)) / lam * (q s * picard n s)) = _
      have hsplit : ∀ s : ℝ, Complex.sin (lam * ((x - s : ℝ) : ℂ)) / lam * (q s * picard n s) =
          Complex.sin (lam * (x : ℂ)) / lam * (Complex.cos (lam * (s : ℂ)) * (q s * picard n s)) -
          Complex.cos (lam * (x : ℂ)) / lam * (Complex.sin (lam * (s : ℂ)) * (q s * picard n s)) := by
        intro s
        have harg : lam * ((x - s : ℝ) : ℂ) = lam * (x : ℂ) - lam * (s : ℂ) := by push_cast; ring
        rw [harg, Complex.sin_sub]; ring
      simp_rw [hsplit]
      have hint1 : IntervalIntegrable (fun s => Complex.sin (lam * (x : ℂ)) / lam * (Complex.cos (lam * (s : ℂ)) * (q s * picard n s))) volume t₀ x :=
        ((hc_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx').const_mul _
      have hint2 : IntervalIntegrable (fun s => Complex.cos (lam * (x : ℂ)) / lam * (Complex.sin (lam * (s : ℂ)) * (q s * picard n s))) volume t₀ x :=
        ((hs_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx').const_mul _
      rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
  -- On any compact `[t₀, T]` (`t₀ ≤ T`), establish the factorial Picard bound
  have hpic_bd : ∀ T : ℝ, t₀ ≤ T → ∃ A K : ℝ, 0 ≤ A ∧ 0 ≤ K ∧
      ∀ (n : ℕ) (t : ℝ), t ∈ Icc t₀ T →
        ‖diff n t‖ ≤ A * (K * (t - t₀)) ^ n / (n.factorial : ℝ) := by
    intro T hT
    obtain ⟨A₀, hA₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu0_cont.continuousOn (s := Icc t₀ T))
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hq.mono (Icc_subset_Ici_self : Icc t₀ T ⊆ Ici t₀))
    set A := max A₀ 0
    set M := max M₀ 0
    set K := Real.exp (|lam.im| * (T - t₀)) / ‖lam‖ * M
    have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
    refine ⟨A, K, le_max_right _ _, by positivity, fun n => ?_⟩
    induction n with
    | zero =>
      intro t ht
      simp only [diff, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact (hA₀ t ht).trans (le_max_left _ _)
    | succ n ih =>
      intro t ht
      have hstep : diff (n + 1) t =
          ∫ s in t₀..t, Complex.sin (lam * ((t - s : ℝ) : ℂ)) / lam * (q s * diff n s) := by
        rcases n with _ | k
        · simp [diff, picard]
        · simp only [diff, picard]
          have hsub : u0 t + (∫ s in t₀..t, Complex.sin (lam * ((t - s : ℝ) : ℂ)) / lam * (q s * picard (k + 1) s)) -
              (u0 t + ∫ s in t₀..t, Complex.sin (lam * ((t - s : ℝ) : ℂ)) / lam * (q s * picard k s)) =
              (∫ s in t₀..t, Complex.sin (lam * ((t - s : ℝ) : ℂ)) / lam * (q s * picard (k + 1) s)) -
              (∫ s in t₀..t, Complex.sin (lam * ((t - s : ℝ) : ℂ)) / lam * (q s * picard k s)) := by ring
          rw [hsub, ← intervalIntegral.integral_sub]
          · refine intervalIntegral.integral_congr fun s _ => by ring
          · exact (((Complex.continuous_sin.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).div_const lam).continuousOn.mul
              ((hq.mono Icc_subset_Ici_self).mul ((hpic_cont (k + 1)).mono Icc_subset_Ici_self))).intervalIntegrable_of_Icc ht.1
          · exact (((Complex.continuous_sin.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).div_const lam).continuousOn.mul
              ((hq.mono Icc_subset_Ici_self).mul ((hpic_cont k).mono Icc_subset_Ici_self))).intervalIntegrable_of_Icc ht.1
      rw [hstep]
      have hle : ‖∫ s in t₀..t, Complex.sin (lam * ((t - s : ℝ) : ℂ)) / lam * (q s * diff n s)‖ ≤
          ∫ s in t₀..t, K * (A * (K * (s - t₀)) ^ n / (n.factorial : ℝ)) := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ ?_
        · exact ae_of_all _ fun s hs => by
            have hs_icc : s ∈ Icc t₀ T := ⟨le_of_lt hs.1, hs.2.trans ht.2⟩
            rw [norm_mul, norm_div, norm_mul]
            have hsin : ‖Complex.sin (lam * ((t - s : ℝ) : ℂ))‖ ≤ Real.exp (|lam.im| * (T - t₀)) := by
              have h1 := norm_sin_le_exp_abs_im (lam * ((t - s : ℝ) : ℂ))
              have h2 : |(lam * ((t - s : ℝ) : ℂ)).im| = |lam.im| * (t - s) := by
                rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
                  abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
              rw [h2] at h1
              exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) (abs_nonneg _)))
            have hqs : ‖q s‖ ≤ M := (hM₀ s hs_icc).trans (le_max_left _ _)
            have hds : ‖diff n s‖ ≤ A * (K * (s - t₀)) ^ n / (n.factorial : ℝ) := ih s hs_icc
            calc ‖Complex.sin (lam * ((t - s : ℝ) : ℂ))‖ / ‖lam‖ * (‖q s‖ * ‖diff n s‖)
                ≤ Real.exp (|lam.im| * (T - t₀)) / ‖lam‖ * (M * (A * (K * (s - t₀)) ^ n / (n.factorial : ℝ))) := by
                  gcongr
              _ = K * (A * (K * (s - t₀)) ^ n / (n.factorial : ℝ)) := by simp only [K]; ring
        · exact ContinuousOn.intervalIntegrable_of_Icc ht.1
            (continuousOn_const.mul ((continuousOn_const.mul ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).pow n)).div_const _))
      have hint_val : ∫ s in t₀..t, K * (A * (K * (s - t₀)) ^ n / (n.factorial : ℝ)) =
          A * (K * (t - t₀)) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        have hhas : ∀ s ∈ Set.uIcc t₀ t,
            HasDerivAt (fun x : ℝ => A * (K * (x - t₀)) ^ (n + 1) / ((n + 1).factorial : ℝ))
              (K * (A * (K * (s - t₀)) ^ n / (n.factorial : ℝ))) s := by
          intro s _
          have hlin : HasDerivAt (fun x : ℝ => K * (x - t₀)) (K * 1) s :=
            ((hasDerivAt_id s).sub_const t₀).const_mul K
          have hpow := (hasDerivAt_pow (n + 1) (K * (s - t₀))).comp s hlin
          refine ((hpow.const_mul A).div_const ((n + 1).factorial : ℝ)).congr_deriv ?_
          rw [Nat.factorial_succ]
          push_cast
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          field_simp [hn1, hfac]
        have hint : IntervalIntegrable (fun s => K * (A * (K * (s - t₀)) ^ n / (n.factorial : ℝ))) volume t₀ t :=
          ContinuousOn.intervalIntegrable_of_Icc ht.1
            (continuousOn_const.mul ((continuousOn_const.mul ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).pow n)).div_const _))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhas hint]
        simp [zero_pow (Nat.succ_ne_zero n)]
      rwa [hint_val] at hle
  -- Define `u t = ∑' n, diff n t` and show it is continuous on `Ici t₀` and satisfies the Volterra equation
  let u : ℝ → ℂ := fun t => ∑' n : ℕ, diff n t
  have hdiff_cont : ∀ n, ContinuousOn (diff n) (Ici t₀) := by
    intro n
    rcases n with _ | k
    · exact hu0_cont.continuousOn
    · exact (hpic_cont (k + 1)).sub (hpic_cont k)
  have hu_cont : ContinuousOn u (Ici t₀) := by
    intro x hx
    set T := x + 1
    have hx' : t₀ ≤ x := mem_Ici.mp hx
    have hT : t₀ ≤ T := by linarith
    obtain ⟨A, K, hA, hK, hbd⟩ := hpic_bd T hT
    have hsum : Summable (fun n : ℕ => A * (K * (T - t₀)) ^ n / (n.factorial : ℝ)) := by
      simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (K * (T - t₀))).mul_left A
    have hcu : ContinuousOn u (Icc t₀ T) := by
      refine continuousOn_tsum (fun n => (hdiff_cont n).mono Icc_subset_Ici_self) hsum ?_
      intro n t ht
      exact (hbd n t ht).trans (by
        have hle : K * (t - t₀) ≤ K * (T - t₀) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK
        have hnn : 0 ≤ K * (t - t₀) := mul_nonneg hK (sub_nonneg.mpr ht.1)
        gcongr)
    refine (hcu x ⟨hx', by linarith⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : x < T))]
      with y hy1 hy2
    exact ⟨hy1, le_of_lt hy2⟩
  -- `u` satisfies the Volterra integral equation on `Ici t₀`
  have hu_volterra : ∀ t : ℝ, t₀ ≤ t →
      u t = u0 t + ∫ s in t₀..t, Complex.sin (lam * ((t - s : ℝ) : ℂ)) / lam * (q s * u s) := by
    intro t ht
    obtain ⟨A, K, hA, hK, hbd⟩ := hpic_bd t ht
    have hsum_t : Summable (fun n : ℕ => A * (K * (t - t₀)) ^ n / (n.factorial : ℝ)) := by
      simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (K * (t - t₀))).mul_left A
    have hsum_diff : ∀ s ∈ Icc t₀ t, Summable (fun n : ℕ => diff n s) := fun s hs =>
      Summable.of_norm_bounded hsum_t fun n => (hbd n s hs).trans (by
        have hle : K * (s - t₀) ≤ K * (t - t₀) := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hK
        have hnn : 0 ≤ K * (s - t₀) := mul_nonneg hK (sub_nonneg.mpr hs.1)
        gcongr)
    -- Partial sum `∑ k ∈ range (N + 1), diff k s = picard N s`
    have hpsum : ∀ N s, (∑ k ∈ Finset.range (N + 1), diff k s) = picard N s := by
      intro N s
      induction N with
      | zero => simp [diff, picard]
      | succ N ih => rw [Finset.sum_range_succ, ih]; simp [diff]
    -- `picard N t → u t` and `picard N → u` uniformly on `[t₀, t]`
    have htend_lhs : Tendsto (fun N => picard (N + 1) t) atTop (𝓝 (u t)) := by
      have h1 := (hsum_diff t ⟨ht, le_rfl⟩).hasSum.tendsto_sum_nat
      have h2 : (fun N => picard (N + 1) t) = fun N => ∑ k ∈ Finset.range (N + 2), diff k t := by
        ext N; exact (hpsum (N + 1) t).symm
      rw [h2]
      exact h1.comp (tendsto_add_atTop_nat 2)
    have htend_rhs : Tendsto (fun N => u0 t + ∫ s in t₀..t, Complex.sin (lam * ((t - s : ℝ) : ℂ)) / lam * (q s * picard N s))
        atTop (𝓝 (u0 t + ∫ s in t₀..t, Complex.sin (lam * ((t - s : ℝ) : ℂ)) / lam * (q s * u s))) := by
      refine tendsto_const_nhds.add ?_
      -- Dominated convergence on `[t₀, t]`
      obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hq.mono (Icc_subset_Ici_self : Icc t₀ t ⊆ Ici t₀))
      set B : ℝ := Real.exp (|lam.im| * (t - t₀)) / ‖lam‖ * max M₀ 0 * (A * Real.exp (K * (t - t₀)))
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
        intervalIntegrable_const ?_
      · exact Eventually.of_forall fun N =>
          (((Complex.continuous_sin.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).div_const lam).continuousOn.mul
            ((hq.mono Icc_subset_Ici_self).mul ((hpic_cont N).mono Icc_subset_Ici_self))).mono
            (by rw [Set.uIoc_of_le ht]; exact Ioc_subset_Icc_self) |>.aestronglyMeasurable measurableSet_uIoc
      · refine Eventually.of_forall fun N => ae_of_all _ fun s hs => ?_
        rw [Set.uIoc_of_le ht] at hs
        have hs_icc : s ∈ Icc t₀ t := Ioc_subset_Icc_self hs
        rw [norm_mul, norm_div, norm_mul]
        have hsin : ‖Complex.sin (lam * ((t - s : ℝ) : ℂ))‖ ≤ Real.exp (|lam.im| * (t - t₀)) := by
          have h1 := norm_sin_le_exp_abs_im (lam * ((t - s : ℝ) : ℂ))
          have h2 : |(lam * ((t - s : ℝ) : ℂ)).im| = |lam.im| * (t - s) := by
            rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
              abs_mul, abs_of_nonneg (sub_nonneg.mpr hs_icc.2)]
          rw [h2] at h1
          exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs_icc.1]) (abs_nonneg _)))
        have hqs : ‖q s‖ ≤ max M₀ 0 := (hM₀ s hs_icc).trans (le_max_left _ _)
        have hps : ‖picard N s‖ ≤ A * Real.exp (K * (t - t₀)) := by
          rw [← hpsum N s]
          calc ‖∑ k ∈ Finset.range (N + 1), diff k s‖
              ≤ ∑ k ∈ Finset.range (N + 1), ‖diff k s‖ := norm_sum_le _ _
            _ ≤ ∑ k ∈ Finset.range (N + 1), A * (K * (t - t₀)) ^ k / (k.factorial : ℝ) := by
                refine Finset.sum_le_sum fun k _ => (hbd k s hs_icc).trans ?_
                have hle : K * (s - t₀) ≤ K * (t - t₀) := mul_le_mul_of_nonneg_left (by linarith [hs_icc.2]) hK
                have hnn : 0 ≤ K * (s - t₀) := mul_nonneg hK (sub_nonneg.mpr hs_icc.1)
                gcongr
            _ ≤ ∑' k : ℕ, A * (K * (t - t₀)) ^ k / (k.factorial : ℝ) :=
                hsum_t.sum_le_tsum (Finset.range (N + 1)) (fun k _ => by positivity)
            _ = A * Real.exp (K * (t - t₀)) := by
                simp_rw [mul_div_assoc, tsum_mul_left]
                rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
        calc ‖Complex.sin (lam * ((t - s : ℝ) : ℂ))‖ / ‖lam‖ * (‖q s‖ * ‖picard N s‖)
            ≤ Real.exp (|lam.im| * (t - t₀)) / ‖lam‖ * (max M₀ 0 * (A * Real.exp (K * (t - t₀)))) := by
              gcongr
          _ = B := by simp only [B]; ring
      · refine ae_of_all _ fun s hs => ?_
        rw [Set.uIoc_of_le ht] at hs
        have hs_icc : s ∈ Icc t₀ t := Ioc_subset_Icc_self hs
        have hlim : Tendsto (fun N => picard N s) atTop (𝓝 (u s)) := by
          have h1 := (hsum_diff s hs_icc).hasSum.tendsto_sum_nat
          have h2 : (fun N => picard N s) = fun N => ∑ k ∈ Finset.range (N + 1), diff k s := by
            ext N; exact (hpsum N s).symm
          rw [h2]
          exact h1.comp (tendsto_add_atTop_nat 1)
        exact tendsto_const_nhds.mul (tendsto_const_nhds.mul hlim)
    exact tendsto_nhds_unique htend_lhs htend_rhs
  -- Define `u' t` directly from the differentiated Volterra equation!
  let u' : ℝ → ℂ := fun t =>
    -y₀ * lam * Complex.sin (lam * ((t - t₀ : ℝ) : ℂ)) + y₁ * Complex.cos (lam * ((t - t₀ : ℝ) : ℂ)) +
      ∫ s in t₀..t, Complex.cos (lam * ((t - s : ℝ) : ℂ)) * (q s * u s)
  have hu'_cont : ContinuousOn u' (Ici t₀) := by
    have h0 : Continuous (fun t : ℝ => -y₀ * lam * Complex.sin (lam * ((t - t₀ : ℝ) : ℂ)) +
        y₁ * Complex.cos (lam * ((t - t₀ : ℝ) : ℂ))) :=
      (continuous_const.mul (Complex.continuous_sin.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))))).add
        (continuous_const.mul (Complex.continuous_cos.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))))
    refine h0.continuousOn.add ?_
    have hc_cont : ContinuousOn (fun s : ℝ => Complex.cos (lam * (s : ℂ)) * (q s * u s)) (Ici t₀) :=
      (Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul (hq.mul hu_cont)
    have hs_cont : ContinuousOn (fun s : ℝ => Complex.sin (lam * (s : ℂ)) * (q s * u s)) (Ici t₀) :=
      (Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul (hq.mul hu_cont)
    have hFc := continuousOn_primitive_Ici hc_cont
    have hFs := continuousOn_primitive_Ici hs_cont
    have hcomb : ContinuousOn (fun x : ℝ =>
        Complex.cos (lam * (x : ℂ)) * (∫ s in t₀..x, Complex.cos (lam * (s : ℂ)) * (q s * u s)) +
        Complex.sin (lam * (x : ℂ)) * (∫ s in t₀..x, Complex.sin (lam * (s : ℂ)) * (q s * u s))) (Ici t₀) :=
      ((Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul hFc).add
        ((Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul hFs)
    refine hcomb.congr fun x hx => ?_
    have hx' : t₀ ≤ x := mem_Ici.mp hx
    have hsplit : ∀ s : ℝ, Complex.cos (lam * ((x - s : ℝ) : ℂ)) * (q s * u s) =
        Complex.cos (lam * (x : ℂ)) * (Complex.cos (lam * (s : ℂ)) * (q s * u s)) +
        Complex.sin (lam * (x : ℂ)) * (Complex.sin (lam * (s : ℂ)) * (q s * u s)) := by
      intro s
      have harg : lam * ((x - s : ℝ) : ℂ) = lam * (x : ℂ) - lam * (s : ℂ) := by push_cast; ring
      rw [harg, Complex.cos_sub]; ring
    simp_rw [hsplit]
    have hint1 : IntervalIntegrable (fun s => Complex.cos (lam * (x : ℂ)) * (Complex.cos (lam * (s : ℂ)) * (q s * u s))) volume t₀ x :=
      ((hc_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx').const_mul _
    have hint2 : IntervalIntegrable (fun s => Complex.sin (lam * (x : ℂ)) * (Complex.sin (lam * (s : ℂ)) * (q s * u s))) volume t₀ x :=
      ((hs_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx').const_mul _
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  refine ⟨u, u', hu_cont, hu'_cont, ?_, ?_, ?_, ?_⟩
  · have := hu_volterra t₀ le_rfl
    simpa [u0] using this
  · simp [u']
  · intro t ht
    have hlin : HasDerivAt (fun z : ℂ => lam * (z - (t₀ : ℂ))) lam (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).sub_const (t₀ : ℂ)).const_mul lam
    have hcos : HasDerivAt (fun x : ℝ => Complex.cos (lam * ((x - t₀ : ℝ) : ℂ)))
        (-Complex.sin (lam * ((t - t₀ : ℝ) : ℂ)) * lam) t := by
      have h1 := ((Complex.hasDerivAt_cos (lam * ((t : ℂ) - (t₀ : ℂ)))).comp (t : ℂ) hlin).comp_ofReal
      simpa [Function.comp_def, Complex.ofReal_sub] using h1
    have hsin : HasDerivAt (fun x : ℝ => Complex.sin (lam * ((x - t₀ : ℝ) : ℂ)))
        (Complex.cos (lam * ((t - t₀ : ℝ) : ℂ)) * lam) t := by
      have h1 := ((Complex.hasDerivAt_sin (lam * ((t : ℂ) - (t₀ : ℂ)))).comp (t : ℂ) hlin).comp_ofReal
      simpa [Function.comp_def, Complex.ofReal_sub] using h1
    have hu0_d : HasDerivAt u0
        (-y₀ * lam * Complex.sin (lam * ((t - t₀ : ℝ) : ℂ)) + y₁ * Complex.cos (lam * ((t - t₀ : ℝ) : ℂ))) t := by
      refine ((hcos.const_mul y₀).add (hsin.const_mul (y₁ / lam))).congr_deriv ?_
      field_simp [hlam]
    have hconv := hasDerivAt_sin_conv hlam (hq.mul hu_cont) ht
    have hev : u =ᶠ[𝓝 t] fun x => u0 x + ∫ s in t₀..x, Complex.sin (lam * ((x - s : ℝ) : ℂ)) / lam * (q s * u s) := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      exact hu_volterra x (le_of_lt hx)
    exact (hu0_d.add hconv).congr_of_eventuallyEq hev
  · intro t ht
    have hlin : HasDerivAt (fun z : ℂ => lam * (z - (t₀ : ℂ))) lam (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).sub_const (t₀ : ℂ)).const_mul lam
    have hcos : HasDerivAt (fun x : ℝ => Complex.cos (lam * ((x - t₀ : ℝ) : ℂ)))
        (-Complex.sin (lam * ((t - t₀ : ℝ) : ℂ)) * lam) t := by
      have h1 := ((Complex.hasDerivAt_cos (lam * ((t : ℂ) - (t₀ : ℂ)))).comp (t : ℂ) hlin).comp_ofReal
      simpa [Function.comp_def, Complex.ofReal_sub] using h1
    have hsin : HasDerivAt (fun x : ℝ => Complex.sin (lam * ((x - t₀ : ℝ) : ℂ)))
        (Complex.cos (lam * ((t - t₀ : ℝ) : ℂ)) * lam) t := by
      have h1 := ((Complex.hasDerivAt_sin (lam * ((t : ℂ) - (t₀ : ℂ)))).comp (t : ℂ) hlin).comp_ofReal
      simpa [Function.comp_def, Complex.ofReal_sub] using h1
    have h0_d : HasDerivAt (fun x : ℝ => -y₀ * lam * Complex.sin (lam * ((x - t₀ : ℝ) : ℂ)) +
        y₁ * Complex.cos (lam * ((x - t₀ : ℝ) : ℂ))) (-lam ^ 2 * u0 t) t := by
      refine ((hsin.const_mul (-y₀ * lam)).add (hcos.const_mul y₁)).congr_deriv ?_
      simp only [u0]; field_simp [hlam]; ring
    have hconv := hasDerivAt_cos_conv hlam (hq.mul hu_cont) ht
    refine (h0_d.add hconv).congr_deriv ?_
    change -lam ^ 2 * u0 t + (q t * u t - lam ^ 2 * ∫ s in t₀..t, Complex.sin (lam * ((t - s : ℝ) : ℂ)) / lam * (q s * u s)) =
      q t * u t - lam ^ 2 * u t
    rw [hu_volterra t (le_of_lt ht)]
    ring

/-- Brandolini–Gigante kernel weight `Q(α, lam, s)`. -/
noncomputable def bgQ (α : ℝ) (lam : ℂ) (s : ℝ) : ℝ :=
  if α ≠ 0 then
    bracket (‖lam‖ * s) ^ (-|α| + 1 / 2) * Real.exp (-|lam.im| * s)
  else
    bracket (‖lam‖ * s) ^ (1 / 2 : ℝ) * Real.log (2 / bracket (‖lam‖ * s)) * Real.exp (-|lam.im| * s)

lemma bgQ_pos {α : ℝ} {lam : ℂ} (hlam : lam ≠ 0) {s : ℝ} (hs : 0 < s) :
    0 < bgQ α lam s := by
  have hlt_pos : 0 < ‖lam‖ * s := mul_pos (norm_pos_iff.mpr hlam) hs
  have hbr_pos : 0 < bracket (‖lam‖ * s) := bracket_pos (ne_of_gt hlt_pos)
  unfold bgQ
  split_ifs
  · exact mul_pos (Real.rpow_pos_of_pos hbr_pos _) (Real.exp_pos _)
  · exact mul_pos (mul_pos (Real.rpow_pos_of_pos hbr_pos _) (log_two_div_bracket_pos (ne_of_gt hlt_pos)))
      (Real.exp_pos _)

/-- Helper: gluing two functions agreeing at `t₀` preserves `HasDerivAt` at `t₀`. -/
lemma hasDerivAt_piecewise_le {t₀ : ℝ} {f g : ℝ → ℂ} {d : ℂ}
    (hfg : f t₀ = g t₀)
    (hf : HasDerivWithinAt f d (Iic t₀) t₀)
    (hg : HasDerivWithinAt g d (Ici t₀) t₀) :
    HasDerivAt (fun t => if t ≤ t₀ then f t else g t) d t₀ := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := t₀)]
  refine HasDerivWithinAt.union ?_ ?_
  · refine hf.congr (fun t ht => by simp [mem_Iic.mp ht]) (by simp)
  · refine hg.congr (fun t ht => ?_) (by simp [hfg])
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hlt
    · simp [hfg]
    · simp [not_le.mpr hlt]

/-- Right derivative at `t₀` of a function continuous on `[t₀, ∞)` whose derivative on `(t₀, ∞)`
extends continuously to `t₀`. -/
lemma hasDerivWithinAt_Ici_of_continuousOn {t₀ : ℝ} {f f' : ℝ → ℂ}
    (hf : ContinuousOn f (Ici t₀)) (hf' : ContinuousOn f' (Ici t₀))
    (hfd : ∀ t, t₀ < t → HasDerivAt f (f' t) t) :
    HasDerivWithinAt f (f' t₀) (Ici t₀) t₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hdiff : Ici t₀ \ {t₀} = Ioi t₀ := by
    ext x; simp [lt_iff_le_and_ne, eq_comm]
  rw [hdiff]
  have hslope : ∀ x : ℝ, t₀ < x → f x - f t₀ = ∫ s in t₀..x, f' s := by
    intro x hx
    have h1 : ∀ s ∈ Ioo t₀ x, HasDerivAt f (f' s) s := fun s hs => hfd s hs.1
    have h2 : ContinuousOn f (Icc t₀ x) := hf.mono Icc_subset_Ici_self
    have h3 : IntervalIntegrable f' volume t₀ x :=
      (hf'.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_of_lt hx)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hx) h2 h1 h3).symm
  have hlim : Tendsto (fun x : ℝ => (x - t₀)⁻¹ • (∫ s in t₀..x, f' s)) (𝓝[>] t₀) (𝓝 (f' t₀)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf' t₀ self_mem_Ici) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun x hx hdist => ?_⟩
    have htx : t₀ < x := mem_Ioi.mp hx
    have hdx : 0 < x - t₀ := sub_pos.mpr htx
    rw [dist_eq_norm]
    have hsub : (x - t₀)⁻¹ • (∫ s in t₀..x, f' s) - f' t₀ =
        (x - t₀)⁻¹ • ∫ s in t₀..x, (f' s - f' t₀) := by
      rw [intervalIntegral.integral_sub
        ((hf'.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_of_lt htx))
        intervalIntegrable_const, intervalIntegral.integral_const, smul_sub, smul_smul,
        inv_mul_cancel₀ (ne_of_gt hdx), one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdx)]
    have hdx_lt : x - t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos hdx] at hdist; exact hdist
    have hint_bd : ‖∫ s in t₀..x, (f' s - f' t₀)‖ ≤ (x - t₀) * (ε / 2) := by
      have h1 : ‖∫ s in t₀..x, (f' s - f' t₀)‖ ≤ ∫ s in t₀..x, (ε / 2) := by
        refine intervalIntegral.norm_integral_le_of_norm_le (le_of_lt htx) ?_ intervalIntegrable_const
        exact ae_of_all _ fun s hs => by
          have hs_mem : s ∈ Ici t₀ := le_of_lt hs.1
          have hs_dist : dist s t₀ < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2]
          exact le_of_lt (by simpa [dist_eq_norm] using hδ hs_mem hs_dist)
      exact h1.trans (le_of_eq (by simp [intervalIntegral.integral_const, smul_eq_mul]; ring))
    calc (x - t₀)⁻¹ * ‖∫ s in t₀..x, (f' s - f' t₀)‖
        ≤ (x - t₀)⁻¹ * ((x - t₀) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr (le_of_lt hdx))
      _ = ε / 2 := inv_mul_cancel_left₀ (ne_of_gt hdx) (ε / 2)
      _ < ε := half_lt_self hε
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [slope_def_module, vsub_eq_sub, hslope x (mem_Ioi.mp hx)]

/-- Step 1 of Bessel Green's function: construct the second solution `u₂, u₂'` on `(0, ∞)`
with `W(eBessel α lam, u₂) = 1` and reduction-of-order representation on `(0, t₀]`. -/
lemma besselGreen_exists_u2 {α r : ℝ} (hα : -1 < α) (hr0 : 0 < r)
    {lam : ℂ} (hlam : lam ≠ 0)
    (hu₁_ne : ∀ t : ℝ, 0 < t → t ≤ r / ‖lam‖ → eBessel α lam t ≠ 0) :
    let t₀ := r / ‖lam‖
    let u₁ := eBessel α lam
    ∃ u₂ u₂' : ℝ → ℂ,
      (∀ t : ℝ, 0 < t → HasDerivAt u₂ (u₂' t) t) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt u₂' ((((α ^ 2 - 1 / 4 : ℝ) : ℂ) / (t : ℂ) ^ 2 - lam ^ 2) * u₂ t) t) ∧
      (∀ t : ℝ, 0 < t → u₁ t * u₂' t - deriv u₁ t * u₂ t = 1) ∧
      (∀ t : ℝ, 0 < t → t ≤ t₀ → u₂ t = u₁ t * ∫ τ in t₀..t, ((u₁ τ) ^ 2)⁻¹) ∧
      (∀ t : ℝ, 0 < t → t ≤ t₀ → u₂' t = deriv u₁ t * (∫ τ in t₀..t, ((u₁ τ) ^ 2)⁻¹) + (u₁ t)⁻¹) := by
  intro t₀ u₁
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  have ht₀_pos : 0 < t₀ := div_pos hr0 hlam_pos
  let q : ℝ → ℂ := fun t => (((α ^ 2 - 1 / 4 : ℝ) : ℂ) / (t : ℂ) ^ 2)
  have hq_cont : ContinuousOn q (Ici t₀) :=
    continuousOn_const.div (Complex.continuous_ofReal.pow 2).continuousOn fun s hs =>
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le ht₀_pos (mem_Ici.mp hs))))
  obtain ⟨u₂_big, u₂'_big, hu₂b_cont, hu₂'b_cont, hu₂b_0, hu₂'b_0, hu₂b_d1, hu₂b_d2⟩ :=
    exists_ode2_sol_on_Ici hlam hq_cont 0 (u₁ t₀)⁻¹
  let invSq : ℝ → ℂ := fun τ => ((u₁ τ) ^ 2)⁻¹
  have hinvSq_cont : ContinuousOn invSq (Ioc 0 t₀) := by
    have hu₁_cont : ContinuousOn u₁ (Ioc 0 t₀) := fun t ht =>
      (hasDerivAt_eBessel hα lam ht.1).continuousAt.continuousWithinAt
    exact (hu₁_cont.pow 2).inv₀ fun t ht => pow_ne_zero 2 (hu₁_ne t ht.1 ht.2)
  let u₂_sm : ℝ → ℂ := fun t => u₁ t * ∫ τ in t₀..t, invSq τ
  let u₂'_sm : ℝ → ℂ := fun t => deriv u₁ t * (∫ τ in t₀..t, invSq τ) + (u₁ t)⁻¹
  let u₂ : ℝ → ℂ := fun t => if t ≤ t₀ then u₂_sm t else u₂_big t
  let u₂' : ℝ → ℂ := fun t => if t ≤ t₀ then u₂'_sm t else u₂'_big t
  have hI_d_open : ∀ t : ℝ, 0 < t → t < t₀ →
      HasDerivAt (fun x => ∫ τ in t₀..x, invSq τ) (invSq t) t := by
    intro t ht htt₀
    have hint : IntervalIntegrable invSq volume t₀ t :=
      (hinvSq_cont.mono (Icc_subset_Ioc_left ht)).intervalIntegrable_of_Icc (le_of_lt htt₀) |>.symm
    have hsm : StronglyMeasurableAtFilter invSq (𝓝 t) volume :=
      (hinvSq_cont.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo t ⟨ht, htt₀⟩
    have hca : ContinuousAt invSq t := hinvSq_cont.continuousAt (Ioc_mem_nhds ht htt₀)
    exact intervalIntegral.integral_hasDerivAt_right hint hsm hca
  have hI_d_t₀ : HasDerivWithinAt (fun x => ∫ τ in t₀..x, invSq τ) (invSq t₀) (Iic t₀) t₀ := by
    have hint : IntervalIntegrable invSq volume t₀ t₀ := IntervalIntegrable.refl
    have hsm : StronglyMeasurableAtFilter invSq (𝓝[Iic t₀] t₀) volume := by
      refine ⟨Ioc 0 t₀, ?_, hinvSq_cont.aestronglyMeasurable measurableSet_Ioc⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht₀_pos)]
        with y hy1 hy2
      exact ⟨hy2, hy1⟩
    have hca : ContinuousWithinAt invSq (Iic t₀) t₀ :=
      (hinvSq_cont t₀ ⟨ht₀_pos, le_rfl⟩).mono_of_mem_nhdsWithin
        (by filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht₀_pos)]
              with y hy1 hy2; exact ⟨hy2, hy1⟩)
    exact intervalIntegral.integral_hasDerivWithinAt_right hint hsm hca
  have hu₂_sm_d1 : ∀ t : ℝ, 0 < t → t < t₀ → HasDerivAt u₂_sm (u₂'_sm t) t := by
    intro t ht htt₀
    have h1 := (hasDerivAt_eBessel hα lam ht).differentiableAt.hasDerivAt
    refine (h1.mul (hI_d_open t ht htt₀)).congr_deriv ?_
    simp only [u₂'_sm, invSq, u₁]
    have hne := hu₁_ne t ht (le_of_lt htt₀)
    field_simp [hne]
  have hu₂_sm_d1_t₀ : HasDerivWithinAt u₂_sm (u₂'_sm t₀) (Iic t₀) t₀ := by
    have h1 := ((hasDerivAt_eBessel hα lam ht₀_pos).differentiableAt.hasDerivAt).hasDerivWithinAt (s := Iic t₀)
    refine (h1.mul hI_d_t₀).congr_deriv ?_
    simp only [u₂'_sm, invSq, u₁]
    have hne := hu₁_ne t₀ ht₀_pos le_rfl
    field_simp [hne]
  have hu₂_sm_d2 : ∀ t : ℝ, 0 < t → t < t₀ →
      HasDerivAt u₂'_sm ((((α ^ 2 - 1 / 4 : ℝ) : ℂ) / (t : ℂ) ^ 2 - lam ^ 2) * u₂_sm t) t := by
    intro t ht htt₀
    have h1 := hasDerivAt_deriv_eBessel hα lam ht
    have h3 : HasDerivAt (fun x => (u₁ x)⁻¹) (-(deriv u₁ t / (u₁ t) ^ 2)) t :=
      (((hasDerivAt_eBessel hα lam ht).differentiableAt.hasDerivAt).inv
        (hu₁_ne t ht (le_of_lt htt₀))).congr_deriv (by ring)
    refine ((h1.mul (hI_d_open t ht htt₀)).add h3).congr_deriv ?_
    simp only [u₂_sm, invSq, u₁]
    have hne := hu₁_ne t ht (le_of_lt htt₀)
    field_simp [hne]; ring
  have hu₂_sm_d2_t₀ : HasDerivWithinAt u₂'_sm
      ((((α ^ 2 - 1 / 4 : ℝ) : ℂ) / (t₀ : ℂ) ^ 2 - lam ^ 2) * u₂_sm t₀) (Iic t₀) t₀ := by
    have h1 := (hasDerivAt_deriv_eBessel hα lam ht₀_pos).hasDerivWithinAt (s := Iic t₀)
    have h3 : HasDerivWithinAt (fun x => (u₁ x)⁻¹) (-(deriv u₁ t₀ / (u₁ t₀) ^ 2)) (Iic t₀) t₀ :=
      ((((hasDerivAt_eBessel hα lam ht₀_pos).differentiableAt.hasDerivAt).inv
        (hu₁_ne t₀ ht₀_pos le_rfl)).congr_deriv (by ring)).hasDerivWithinAt
    refine ((h1.mul hI_d_t₀).add h3).congr_deriv ?_
    simp only [u₂_sm, invSq, u₁]
    have hne := hu₁_ne t₀ ht₀_pos le_rfl
    field_simp [hne]; ring
  have hu₂_d1 : ∀ t : ℝ, 0 < t → HasDerivAt u₂ (u₂' t) t := by
    intro t ht
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · have hev : u₂ =ᶠ[𝓝 t] u₂_sm := by
        filter_upwards [Iio_mem_nhds hlt] with x hx
        simp [u₂, le_of_lt (mem_Iio.mp hx)]
      simpa [u₂', le_of_lt hlt] using (hu₂_sm_d1 t ht hlt).congr_of_eventuallyEq hev
    · have hfg : u₂_sm t₀ = u₂_big t₀ := by simp [u₂_sm, hu₂b_0]
      have hrg : HasDerivWithinAt u₂_big (u₂'_sm t₀) (Ici t₀) t₀ := by
        have h := hasDerivWithinAt_Ici_of_continuousOn hu₂b_cont hu₂'b_cont hu₂b_d1
        simpa [u₂'_sm, hu₂'b_0] using h
      simpa [u₂', le_rfl] using hasDerivAt_piecewise_le hfg hu₂_sm_d1_t₀ hrg
    · have hev : u₂ =ᶠ[𝓝 t] u₂_big := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx
        simp [u₂, not_le.mpr (mem_Ioi.mp hx)]
      simpa [u₂', not_le.mpr hgt] using (hu₂b_d1 t hgt).congr_of_eventuallyEq hev
  have hu₂_d2 : ∀ t : ℝ, 0 < t → HasDerivAt u₂' ((((α ^ 2 - 1 / 4 : ℝ) : ℂ) / (t : ℂ) ^ 2 - lam ^ 2) * u₂ t) t := by
    intro t ht
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · have hev : u₂' =ᶠ[𝓝 t] u₂'_sm := by
        filter_upwards [Iio_mem_nhds hlt] with x hx
        simp [u₂', le_of_lt (mem_Iio.mp hx)]
      simpa [u₂, le_of_lt hlt] using (hu₂_sm_d2 t ht hlt).congr_of_eventuallyEq hev
    · have hfg : u₂'_sm t₀ = u₂'_big t₀ := by simp [u₂'_sm, hu₂'b_0]
      have hrg : HasDerivWithinAt u₂'_big
          ((((α ^ 2 - 1 / 4 : ℝ) : ℂ) / (t₀ : ℂ) ^ 2 - lam ^ 2) * u₂_sm t₀) (Ici t₀) t₀ := by
        have h := hasDerivWithinAt_Ici_of_continuousOn hu₂'b_cont
          ((hq_cont.mul hu₂b_cont).sub (continuousOn_const.mul hu₂b_cont)) hu₂b_d2
        simpa [u₂_sm, hu₂b_0] using h
      simpa [u₂, le_rfl] using hasDerivAt_piecewise_le hfg hu₂_sm_d2_t₀ hrg
    · have hev : u₂' =ᶠ[𝓝 t] u₂'_big := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx
        simp [u₂', not_le.mpr (mem_Ioi.mp hx)]
      refine ((hu₂b_d2 t hgt).congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [u₂, not_le.mpr hgt, if_false, q]; ring
  have hW : ∀ t : ℝ, 0 < t → u₁ t * u₂' t - deriv u₁ t * u₂ t = 1 := by
    let W : ℝ → ℂ := fun t => u₁ t * u₂' t - deriv u₁ t * u₂ t
    have hW_d : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt W 0 t := by
      intro t ht
      have h1 := ((hasDerivAt_eBessel hα lam ht).differentiableAt.hasDerivAt).mul (hu₂_d2 t ht)
      have h2 := (hasDerivAt_deriv_eBessel hα lam ht).mul (hu₂_d1 t ht)
      refine (h1.sub h2).congr_deriv ?_
      ring
    have hW_const : ∀ t ∈ Ioi (0 : ℝ), W t = W t₀ := fun t ht =>
      (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
        (fun x hx => (hW_d x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [fderivWithin_of_isOpen isOpen_Ioi hx, (hW_d x hx).hasFDerivAt.fderiv]
          ext; simp)
        ht ht₀_pos
    intro t ht
    change W t = 1
    rw [hW_const t ht]
    simp only [W, u₂, u₂', le_rfl, if_true, u₂_sm, u₂'_sm, intervalIntegral.integral_same, mul_zero,
      zero_add, sub_zero]
    exact mul_inv_cancel₀ (hu₁_ne t₀ ht₀_pos le_rfl)
  exact ⟨u₂, u₂', hu₂_d1, hu₂_d2, hW,
    fun t _ htt₀ => by simp [u₂, htt₀, u₂_sm, invSq],
    fun t _ htt₀ => by simp [u₂', htt₀, u₂'_sm, invSq]⟩

/-- Step 2 of Bessel Green's function: small-argument bound for `0 < s ≤ t ≤ r / ‖lam‖`. -/
lemma besselGreen_small_bound {α r A_lo A_hi A1 : ℝ} (hα : -1 < α) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hAlo_pos : 0 < A_lo) (hAhi_pos : 0 < A_hi) (hA1_pos : 0 < A1) :
    ∃ B_sm : ℝ, 0 < B_sm ∧ ∀ (lam : ℂ) (u₂ u₂' : ℝ → ℂ), lam ≠ 0 →
      (∀ t : ℝ, 0 < t → t ≤ r / ‖lam‖ →
        A_lo * t ^ (α + 1 / 2) ≤ ‖eBessel α lam t‖ ∧
        ‖eBessel α lam t‖ ≤ A_hi * t ^ (α + 1 / 2) ∧
        ‖deriv (eBessel α lam) t‖ ≤ A1 * t ^ (α - 1 / 2)) →
      (∀ t : ℝ, 0 < t → t ≤ r / ‖lam‖ →
        u₂ t = eBessel α lam t * ∫ τ in (r / ‖lam‖)..t, ((eBessel α lam τ) ^ 2)⁻¹) →
      (∀ t : ℝ, 0 < t → t ≤ r / ‖lam‖ →
        u₂' t = deriv (eBessel α lam) t * (∫ τ in (r / ‖lam‖)..t, ((eBessel α lam τ) ^ 2)⁻¹) +
          (eBessel α lam t)⁻¹) →
      ∀ s t : ℝ, 0 < s → s ≤ t → t ≤ r / ‖lam‖ →
        ‖eBessel α lam s * u₂ t - u₂ s * eBessel α lam t‖ ≤
          (B_sm / ‖lam‖) * bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s ∧
        ‖eBessel α lam s * u₂' t - u₂ s * deriv (eBessel α lam) t‖ ≤
          B_sm * bracket (‖lam‖ * t) ^ (|α| - 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s := by
  obtain ⟨Cs_t0, hCs_t0_pos, hCs_t0⟩ := rpow_le_const_mul_bracket_rpow hr0 hr1 (|α| + 1 / 2)
  obtain ⟨Cs_t1, hCs_t1_pos, hCs_t1⟩ := rpow_le_const_mul_bracket_rpow hr0 hr1 (|α| - 1 / 2)
  obtain ⟨Cs_s, hCs_s_pos, hCs_s⟩ := rpow_le_const_mul_bracket_rpow hr0 hr1 (-|α| + 1 / 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set inv2a : ℝ := if α ≠ 0 then (2 * |α|)⁻¹ else 1
  have hinv2a_pos : 0 < inv2a := by
    simp only [inv2a]; split_ifs with h
    · exact inv_pos.mpr (mul_pos two_pos (abs_pos.mpr h))
    · exact zero_lt_one
  set logFac : ℝ := max (Real.log 2)⁻¹ 1
  set B_sm0 := (A_hi ^ 2 / A_lo ^ 2 * inv2a) * Cs_t0 * Cs_s * Real.exp r
  set B_sm1 := ((A_hi * A1 / A_lo ^ 2 * inv2a + A_hi / A_lo * logFac) * Cs_t1 * Cs_s) * Real.exp r
  set B_sm := max B_sm0 B_sm1 + 1
  refine ⟨B_sm, by positivity, fun lam u₂ u₂' hlam hu₁_small hu₂_eq hu₂'_eq s t hs hst htt₀ => ?_⟩
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  set t₀ := r / ‖lam‖
  set u₁ := eBessel α lam
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hst₀ : s ≤ t₀ := hst.trans htt₀
  have hls : ‖lam‖ * s ≤ r := by
    have := mul_le_mul_of_nonneg_left hst₀ (le_of_lt hlam_pos)
    simpa [t₀, mul_div_cancel₀ _ (ne_of_gt hlam_pos)] using this
  have hlt : ‖lam‖ * t ≤ r := by
    have := mul_le_mul_of_nonneg_left htt₀ (le_of_lt hlam_pos)
    simpa [t₀, mul_div_cancel₀ _ (ne_of_gt hlam_pos)] using this
  have hu₁_ne : ∀ τ : ℝ, 0 < τ → τ ≤ t₀ → u₁ τ ≠ 0 := fun τ hτ hτt₀ =>
    norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hAlo_pos (Real.rpow_pos_of_pos hτ _)) (hu₁_small τ hτ hτt₀).1)
  let invSq : ℝ → ℂ := fun τ => ((u₁ τ) ^ 2)⁻¹
  have hinvSq_cont : ContinuousOn invSq (Ioc 0 t₀) := by
    have hu₁_cont : ContinuousOn u₁ (Ioc 0 t₀) := fun τ hτ =>
      (hasDerivAt_eBessel hα lam hτ.1).continuousAt.continuousWithinAt
    exact (hu₁_cont.pow 2).inv₀ fun τ hτ => pow_ne_zero 2 (hu₁_ne τ hτ.1 hτ.2)
  have hint_st : IntervalIntegrable invSq volume s t :=
    (hinvSq_cont.mono (fun τ hτ => ⟨lt_of_lt_of_le hs hτ.1, hτ.2.trans htt₀⟩)).intervalIntegrable_of_Icc hst
  have hint_t₀s : IntervalIntegrable invSq volume t₀ s :=
    ((hinvSq_cont.mono (fun τ hτ => ⟨lt_of_lt_of_le hs hτ.1, hτ.2⟩)).intervalIntegrable_of_Icc hst₀).symm
  have hint_split : (∫ τ in t₀..t, invSq τ) - (∫ τ in t₀..s, invSq τ) = ∫ τ in s..t, invSq τ := by
    have := intervalIntegral.integral_add_adjacent_intervals hint_t₀s hint_st
    linear_combination -this
  have hk_eq : u₁ s * u₂ t - u₂ s * u₁ t = u₁ s * u₁ t * ∫ τ in s..t, invSq τ := by
    rw [hu₂_eq t ht htt₀, hu₂_eq s hs hst₀]
    simp only [invSq, u₁, t₀] at hint_split ⊢
    linear_combination eBessel α lam s * eBessel α lam t * hint_split
  have hk'_eq : u₁ s * u₂' t - u₂ s * deriv u₁ t =
      u₁ s * deriv u₁ t * (∫ τ in s..t, invSq τ) + u₁ s * (u₁ t)⁻¹ := by
    rw [hu₂'_eq t ht htt₀, hu₂_eq s hs hst₀]
    simp only [invSq, u₁, t₀] at hint_split ⊢
    linear_combination eBessel α lam s * deriv (eBessel α lam) t * hint_split
  have hint_bd : ‖∫ τ in s..t, invSq τ‖ ≤ A_lo⁻¹ ^ 2 * ∫ τ in s..t, τ ^ (-(2 * α + 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hst ?_ ?_
    · exact ae_of_all _ fun τ hτ => by
        have hτ0 : 0 < τ := lt_of_lt_of_le hs (le_of_lt hτ.1)
        have hτt₀ : τ ≤ t₀ := hτ.2.trans htt₀
        have hlo := (hu₁_small τ hτ0 hτt₀).1
        simp only [invSq, norm_inv, norm_pow]
        have hsq : (A_lo * τ ^ (α + 1 / 2)) ^ 2 ≤ ‖u₁ τ‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlo 2
        have hpow : (τ ^ (α + 1 / 2)) ^ 2 = τ ^ (2 * α + 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hτ0)]; congr 1; push_cast; ring
        rw [mul_pow, hpow] at hsq
        calc (‖u₁ τ‖ ^ 2)⁻¹ ≤ (A_lo ^ 2 * τ ^ (2 * α + 1))⁻¹ := inv_anti₀ (by positivity) hsq
          _ = A_lo⁻¹ ^ 2 * τ ^ (-(2 * α + 1)) := by
              rw [mul_inv, inv_pow, Real.rpow_neg (le_of_lt hτ0)]
    · exact ContinuousOn.intervalIntegrable_of_Icc hst
        (continuousOn_const.mul (fun τ hτ =>
          (Real.continuousAt_rpow_const τ _ (Or.inl (ne_of_gt (lt_of_lt_of_le hs hτ.1)))).continuousWithinAt))
  have hpow_int : ∫ τ in s..t, τ ^ (-(2 * α + 1)) ≤
      if α ≠ 0 then
        inv2a * (if 0 < α then s ^ (-2 * α) else t ^ (-2 * α))
      else
        Real.log (2 / bracket (‖lam‖ * s)) := by
    split_ifs with hα0 hα_pos
    · have hne : -(2 * α + 1) ≠ -1 := by linarith
      rw [integral_rpow (Or.inr ⟨hne, fun h0 => by rw [Set.uIcc_of_le hst] at h0; linarith [h0.1]⟩)]
      have hexp : -(2 * α + 1) + 1 = -2 * α := by ring
      rw [hexp]
      have hpos : 0 < 2 * α := by linarith
      have hinv : inv2a = (2 * α)⁻¹ := by simp [inv2a, hα0, abs_of_pos hα_pos]
      rw [hinv, div_eq_mul_inv]
      have : (t ^ (-2 * α) - s ^ (-2 * α)) * (-2 * α)⁻¹ = (s ^ (-2 * α) - t ^ (-2 * α)) * (2 * α)⁻¹ := by
        field_simp [ne_of_gt hpos]; ring
      rw [this]
      nlinarith [inv_pos.mpr hpos, Real.rpow_pos_of_pos ht (-2 * α)]
    · have hα_neg : α < 0 := lt_of_le_of_ne (not_lt.mp hα_pos) hα0
      have hne : -(2 * α + 1) ≠ -1 := by linarith
      rw [integral_rpow (Or.inr ⟨hne, fun h0 => by rw [Set.uIcc_of_le hst] at h0; linarith [h0.1]⟩)]
      have hexp : -(2 * α + 1) + 1 = -2 * α := by ring
      rw [hexp]
      have hpos : 0 < -2 * α := by linarith
      have hinv : inv2a = (-2 * α)⁻¹ := by simp [inv2a, hα0, abs_of_neg hα_neg]
      rw [hinv, div_eq_mul_inv]
      nlinarith [inv_pos.mpr hpos, Real.rpow_pos_of_pos hs (-2 * α)]
    · push Not at hα0
      subst hα0
      have heq : ∫ τ in s..t, τ ^ (-(2 * (0 : ℝ) + 1)) = Real.log (t / s) := by
        have : (fun τ : ℝ => τ ^ (-(2 * (0 : ℝ) + 1))) = fun τ => τ⁻¹ := by
          ext τ; simp [Real.rpow_neg_one]
        rw [this, integral_inv_of_pos hs ht]
      rw [heq]
      apply Real.log_le_log (div_pos ht hs)
      have h1 : t / s ≤ r / (‖lam‖ * s) := by
        rw [div_le_div_iff₀ hs (mul_pos hlam_pos hs)]; nlinarith
      have h2 : r / (‖lam‖ * s) ≤ 2 / bracket (‖lam‖ * s) := by
        have hbr_le : bracket (‖lam‖ * s) ≤ ‖lam‖ * s := by
          simpa [abs_of_pos (mul_pos hlam_pos hs)] using bracket_le_abs (‖lam‖ * s)
        rw [div_le_div_iff₀ (mul_pos hlam_pos hs) (bracket_pos (ne_of_gt (mul_pos hlam_pos hs)))]
        nlinarith [bracket_pos (ne_of_gt (mul_pos hlam_pos hs))]
      exact h1.trans h2
  have hexp_sm : 1 ≤ Real.exp r * Real.exp (|lam.im| * t) * Real.exp (-|lam.im| * s) := by
    have h1 : -|lam.im| * s ≥ -r := by
      have him : |lam.im| ≤ ‖lam‖ := Complex.abs_im_le_norm lam
      have : |lam.im| * s ≤ r := (mul_le_mul_of_nonneg_right him (le_of_lt hs)).trans hls
      linarith
    have h2 : 0 ≤ r + |lam.im| * t + -|lam.im| * s := by linarith [mul_nonneg (abs_nonneg lam.im) (le_of_lt ht)]
    calc (1 : ℝ) ≤ Real.exp (r + |lam.im| * t + -|lam.im| * s) := Real.one_le_exp h2
      _ = Real.exp r * Real.exp (|lam.im| * t) * Real.exp (-|lam.im| * s) := by
          rw [Real.exp_add, Real.exp_add]
  have hbr_t0 : t ^ (|α| + 1 / 2) ≤ Cs_t0 * (bracket (‖lam‖ * t) ^ (|α| + 1 / 2) / ‖lam‖ ^ (|α| + 1 / 2)) := by
    have := hCs_t0 (‖lam‖ * t) (mul_pos hlam_pos ht) hlt
    rw [Real.mul_rpow (le_of_lt hlam_pos) (le_of_lt ht)] at this
    rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hlam_pos _)]; linarith
  have hbr_t1 : t ^ (|α| - 1 / 2) ≤ Cs_t1 * (bracket (‖lam‖ * t) ^ (|α| - 1 / 2) / ‖lam‖ ^ (|α| - 1 / 2)) := by
    have := hCs_t1 (‖lam‖ * t) (mul_pos hlam_pos ht) hlt
    rw [Real.mul_rpow (le_of_lt hlam_pos) (le_of_lt ht)] at this
    rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hlam_pos _)]; linarith
  have hbr_s : s ^ (-|α| + 1 / 2) ≤ Cs_s * (bracket (‖lam‖ * s) ^ (-|α| + 1 / 2) / ‖lam‖ ^ (-|α| + 1 / 2)) := by
    have := hCs_s (‖lam‖ * s) (mul_pos hlam_pos hs) hls
    rw [Real.mul_rpow (le_of_lt hlam_pos) (le_of_lt hs)] at this
    rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hlam_pos _)]; linarith
  have hlam_sum0 : ‖lam‖ ^ (|α| + 1 / 2) * ‖lam‖ ^ (-|α| + 1 / 2) = ‖lam‖ := by
    rw [← Real.rpow_add hlam_pos]
    have : |α| + 1 / 2 + (-|α| + 1 / 2) = 1 := by ring
    rw [this, Real.rpow_one]
  have hlam_sum1 : ‖lam‖ ^ (|α| - 1 / 2) * ‖lam‖ ^ (-|α| + 1 / 2) = 1 := by
    rw [← Real.rpow_add hlam_pos]
    have : |α| - 1 / 2 + (-|α| + 1 / 2) = 0 := by ring
    rw [this, Real.rpow_zero]
  have hts0_br : t ^ (|α| + 1 / 2) * s ^ (-|α| + 1 / 2) ≤
      (Cs_t0 * Cs_s / ‖lam‖) * bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * bracket (‖lam‖ * s) ^ (-|α| + 1 / 2) := by
    calc t ^ (|α| + 1 / 2) * s ^ (-|α| + 1 / 2)
        ≤ (Cs_t0 * (bracket (‖lam‖ * t) ^ (|α| + 1 / 2) / ‖lam‖ ^ (|α| + 1 / 2))) *
          (Cs_s * (bracket (‖lam‖ * s) ^ (-|α| + 1 / 2) / ‖lam‖ ^ (-|α| + 1 / 2))) :=
            mul_le_mul hbr_t0 hbr_s (Real.rpow_nonneg (le_of_lt hs) _)
              (mul_nonneg (le_of_lt hCs_t0_pos) (div_nonneg (Real.rpow_nonneg (bracket_nonneg _) _) (Real.rpow_nonneg (le_of_lt hlam_pos) _)))
      _ = (Cs_t0 * Cs_s / (‖lam‖ ^ (|α| + 1 / 2) * ‖lam‖ ^ (-|α| + 1 / 2))) *
          bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * bracket (‖lam‖ * s) ^ (-|α| + 1 / 2) := by ring
      _ = (Cs_t0 * Cs_s / ‖lam‖) * bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * bracket (‖lam‖ * s) ^ (-|α| + 1 / 2) := by
          rw [hlam_sum0]
  have hts1_br : t ^ (|α| - 1 / 2) * s ^ (-|α| + 1 / 2) ≤
      (Cs_t1 * Cs_s) * bracket (‖lam‖ * t) ^ (|α| - 1 / 2) * bracket (‖lam‖ * s) ^ (-|α| + 1 / 2) := by
    calc t ^ (|α| - 1 / 2) * s ^ (-|α| + 1 / 2)
        ≤ (Cs_t1 * (bracket (‖lam‖ * t) ^ (|α| - 1 / 2) / ‖lam‖ ^ (|α| - 1 / 2))) *
          (Cs_s * (bracket (‖lam‖ * s) ^ (-|α| + 1 / 2) / ‖lam‖ ^ (-|α| + 1 / 2))) :=
            mul_le_mul hbr_t1 hbr_s (Real.rpow_nonneg (le_of_lt hs) _)
              (mul_nonneg (le_of_lt hCs_t1_pos) (div_nonneg (Real.rpow_nonneg (bracket_nonneg _) _) (Real.rpow_nonneg (le_of_lt hlam_pos) _)))
      _ = (Cs_t1 * Cs_s / (‖lam‖ ^ (|α| - 1 / 2) * ‖lam‖ ^ (-|α| + 1 / 2))) *
          bracket (‖lam‖ * t) ^ (|α| - 1 / 2) * bracket (‖lam‖ * s) ^ (-|α| + 1 / 2) := by ring
      _ = (Cs_t1 * Cs_s) * bracket (‖lam‖ * t) ^ (|α| - 1 / 2) * bracket (‖lam‖ * s) ^ (-|α| + 1 / 2) := by
          rw [hlam_sum1, div_one]
  -- Core factor `F(s, t) := t^(|α|+1/2) s^(-|α|+1/2)` (times `log` if `α = 0`) bounded by `bgQ`
  have hbr0_nn : 0 ≤ bracket (‖lam‖ * t) ^ (|α| + 1 / 2) := Real.rpow_nonneg (bracket_nonneg _) _
  have hbr1_nn : 0 ≤ bracket (‖lam‖ * t) ^ (|α| - 1 / 2) := Real.rpow_nonneg (bracket_nonneg _) _
  have hbrs_nn : 0 ≤ bracket (‖lam‖ * s) ^ (-|α| + 1 / 2) := Real.rpow_nonneg (bracket_nonneg _) _
  have hQ_nn : 0 ≤ bgQ α lam s := le_of_lt (bgQ_pos hlam hs)
  have hmain0 : t ^ (|α| + 1 / 2) * s ^ (-|α| + 1 / 2) *
      (if α ≠ 0 then 1 else Real.log (2 / bracket (‖lam‖ * s))) ≤
      (Cs_t0 * Cs_s * Real.exp r / ‖lam‖) * bracket (‖lam‖ * t) ^ (|α| + 1 / 2) *
        Real.exp (|lam.im| * t) * bgQ α lam s := by
    by_cases hα0 : α ≠ 0
    · rw [if_pos hα0, mul_one]; simp only [bgQ, if_pos hα0]
      have h1 := mul_le_mul hts0_br hexp_sm zero_le_one
        (mul_nonneg (mul_nonneg (by positivity) hbr0_nn) hbrs_nn)
      rw [mul_one] at h1
      exact h1.trans (le_of_eq (by ring))
    · push Not at hα0; subst hα0
      simp only [ne_eq, not_true_eq_false, if_false, abs_zero, zero_add, neg_zero, bgQ] at hts0_br hbr0_nn hbrs_nn ⊢
      have hlog_nn : 0 ≤ Real.log (2 / bracket (‖lam‖ * s)) :=
        le_of_lt (log_two_div_bracket_pos (ne_of_gt (mul_pos hlam_pos hs)))
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hts0_br hlog_nn) hexp_sm zero_le_one
        (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hbr0_nn) hbrs_nn) hlog_nn)
      rw [mul_one] at h1
      exact h1.trans (le_of_eq (by ring))
  have hmain1 : t ^ (|α| - 1 / 2) * s ^ (-|α| + 1 / 2) *
      (if α ≠ 0 then 1 else Real.log (2 / bracket (‖lam‖ * s))) ≤
      (Cs_t1 * Cs_s * Real.exp r) * bracket (‖lam‖ * t) ^ (|α| - 1 / 2) *
        Real.exp (|lam.im| * t) * bgQ α lam s := by
    by_cases hα0 : α ≠ 0
    · rw [if_pos hα0, mul_one]; simp only [bgQ, if_pos hα0]
      have h1 := mul_le_mul hts1_br hexp_sm zero_le_one
        (mul_nonneg (mul_nonneg (by positivity) hbr1_nn) hbrs_nn)
      rw [mul_one] at h1
      exact h1.trans (le_of_eq (by ring))
    · push Not at hα0; subst hα0
      simp only [ne_eq, not_true_eq_false, if_false, abs_zero, zero_sub, zero_add, neg_zero, bgQ] at hts1_br hbr1_nn hbrs_nn ⊢
      have hlog_nn : 0 ≤ Real.log (2 / bracket (‖lam‖ * s)) :=
        le_of_lt (log_two_div_bracket_pos (ne_of_gt (mul_pos hlam_pos hs)))
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hts1_br hlog_nn) hexp_sm zero_le_one
        (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hbr1_nn) hbrs_nn) hlog_nn)
      rw [mul_one] at h1
      exact h1.trans (le_of_eq (by ring))
  constructor
  · -- Bound `‖k‖`
    rw [hk_eq, norm_mul, norm_mul]
    have hu1s := (hu₁_small s hs hst₀).2.1
    have hu1t := (hu₁_small t ht htt₀).2.1
    have hstep : ‖u₁ s‖ * ‖u₁ t‖ * ‖∫ τ in s..t, invSq τ‖ ≤
        (A_hi ^ 2 / A_lo ^ 2 * inv2a) * (t ^ (|α| + 1 / 2) * s ^ (-|α| + 1 / 2) *
          if α ≠ 0 then 1 else Real.log (2 / bracket (‖lam‖ * s))) := by
      have h1 : ‖u₁ s‖ * ‖u₁ t‖ * ‖∫ τ in s..t, invSq τ‖ ≤
          (A_hi ^ 2 / A_lo ^ 2) * (t ^ (α + 1 / 2) * s ^ (α + 1 / 2) *
            (if α ≠ 0 then inv2a * (if 0 < α then s ^ (-2 * α) else t ^ (-2 * α))
             else Real.log (2 / bracket (‖lam‖ * s)))) := by
        calc ‖u₁ s‖ * ‖u₁ t‖ * ‖∫ τ in s..t, invSq τ‖
            ≤ (A_hi * s ^ (α + 1 / 2)) * (A_hi * t ^ (α + 1 / 2)) *
              (A_lo⁻¹ ^ 2 * ∫ τ in s..t, τ ^ (-(2 * α + 1))) := by gcongr
          _ ≤ (A_hi * s ^ (α + 1 / 2)) * (A_hi * t ^ (α + 1 / 2)) *
              (A_lo⁻¹ ^ 2 * (if α ≠ 0 then inv2a * (if 0 < α then s ^ (-2 * α) else t ^ (-2 * α))
               else Real.log (2 / bracket (‖lam‖ * s)))) := by gcongr
          _ = _ := by rw [inv_pow]; ring
      refine h1.trans (le_of_eq ?_)
      split_ifs with hα0 hα_pos
      · rw [abs_of_pos hα_pos]
        have hs_eq : s ^ (α + 1 / 2) * s ^ (-2 * α) = s ^ (-α + 1 / 2) := by
          rw [← Real.rpow_add hs]; congr 1; ring
        calc A_hi ^ 2 / A_lo ^ 2 * (t ^ (α + 1 / 2) * s ^ (α + 1 / 2) * (inv2a * s ^ (-2 * α)))
            = A_hi ^ 2 / A_lo ^ 2 * inv2a * (t ^ (α + 1 / 2) * (s ^ (α + 1 / 2) * s ^ (-2 * α)) * 1) := by ring
          _ = _ := by rw [hs_eq]
      · have hα_neg : α < 0 := lt_of_le_of_ne (not_lt.mp hα_pos) hα0
        rw [abs_of_neg hα_neg]
        have ht_eq : t ^ (α + 1 / 2) * t ^ (-2 * α) = t ^ (-α + 1 / 2) := by
          rw [← Real.rpow_add ht]; congr 1; ring
        have hneg : - -α + 1 / 2 = α + 1 / 2 := by ring
        rw [hneg]
        calc A_hi ^ 2 / A_lo ^ 2 * (t ^ (α + 1 / 2) * s ^ (α + 1 / 2) * (inv2a * t ^ (-2 * α)))
            = A_hi ^ 2 / A_lo ^ 2 * inv2a * ((t ^ (α + 1 / 2) * t ^ (-2 * α)) * s ^ (α + 1 / 2) * 1) := by ring
          _ = _ := by rw [ht_eq]
      · push Not at hα0; subst hα0; simp [inv2a]
    have hB_le : B_sm0 ≤ B_sm := by simp only [B_sm]; linarith [le_max_left B_sm0 B_sm1]
    have hnn_rhs : 0 ≤ bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s :=
      mul_nonneg (mul_nonneg hbr0_nn (le_of_lt (Real.exp_pos _))) hQ_nn
    calc ‖u₁ s‖ * ‖u₁ t‖ * ‖∫ τ in s..t, invSq τ‖
        ≤ (A_hi ^ 2 / A_lo ^ 2 * inv2a) * ((Cs_t0 * Cs_s * Real.exp r / ‖lam‖) *
            bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s) :=
          hstep.trans (mul_le_mul_of_nonneg_left hmain0 (by positivity))
      _ = (B_sm0 / ‖lam‖) * (bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s) := by
          simp only [B_sm0]; ring
      _ ≤ (B_sm / ‖lam‖) * (bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s) := by
          gcongr
      _ = _ := by ring
  · -- Bound `‖k'‖`
    rw [hk'_eq]
    have hu1s := (hu₁_small s hs hst₀).2.1
    have hu1t_lo := (hu₁_small t ht htt₀).1
    have hd1t := (hu₁_small t ht htt₀).2.2
    have hterm1 : ‖u₁ s * deriv u₁ t * ∫ τ in s..t, invSq τ‖ ≤
        (A_hi * A1 / A_lo ^ 2 * inv2a) * (t ^ (|α| - 1 / 2) * s ^ (-|α| + 1 / 2) *
          if α ≠ 0 then 1 else Real.log (2 / bracket (‖lam‖ * s))) := by
      rw [norm_mul, norm_mul]
      have h1 : ‖u₁ s‖ * ‖deriv u₁ t‖ * ‖∫ τ in s..t, invSq τ‖ ≤
          (A_hi * A1 / A_lo ^ 2) * (t ^ (α - 1 / 2) * s ^ (α + 1 / 2) *
            (if α ≠ 0 then inv2a * (if 0 < α then s ^ (-2 * α) else t ^ (-2 * α))
             else Real.log (2 / bracket (‖lam‖ * s)))) := by
        calc ‖u₁ s‖ * ‖deriv u₁ t‖ * ‖∫ τ in s..t, invSq τ‖
            ≤ (A_hi * s ^ (α + 1 / 2)) * (A1 * t ^ (α - 1 / 2)) *
              (A_lo⁻¹ ^ 2 * ∫ τ in s..t, τ ^ (-(2 * α + 1))) := by gcongr
          _ ≤ (A_hi * s ^ (α + 1 / 2)) * (A1 * t ^ (α - 1 / 2)) *
              (A_lo⁻¹ ^ 2 * (if α ≠ 0 then inv2a * (if 0 < α then s ^ (-2 * α) else t ^ (-2 * α))
               else Real.log (2 / bracket (‖lam‖ * s)))) := by gcongr
          _ = _ := by rw [inv_pow]; ring
      refine h1.trans (le_of_eq ?_)
      split_ifs with hα0 hα_pos
      · rw [abs_of_pos hα_pos]
        have hs_eq : s ^ (α + 1 / 2) * s ^ (-2 * α) = s ^ (-α + 1 / 2) := by
          rw [← Real.rpow_add hs]; congr 1; ring
        calc A_hi * A1 / A_lo ^ 2 * (t ^ (α - 1 / 2) * s ^ (α + 1 / 2) * (inv2a * s ^ (-2 * α)))
            = A_hi * A1 / A_lo ^ 2 * inv2a * (t ^ (α - 1 / 2) * (s ^ (α + 1 / 2) * s ^ (-2 * α)) * 1) := by ring
          _ = _ := by rw [hs_eq]
      · have hα_neg : α < 0 := lt_of_le_of_ne (not_lt.mp hα_pos) hα0
        rw [abs_of_neg hα_neg]
        have ht_eq : t ^ (α - 1 / 2) * t ^ (-2 * α) = t ^ (-α - 1 / 2) := by
          rw [← Real.rpow_add ht]; congr 1; ring
        have hneg : - -α + 1 / 2 = α + 1 / 2 := by ring
        rw [hneg]
        calc A_hi * A1 / A_lo ^ 2 * (t ^ (α - 1 / 2) * s ^ (α + 1 / 2) * (inv2a * t ^ (-2 * α)))
            = A_hi * A1 / A_lo ^ 2 * inv2a * ((t ^ (α - 1 / 2) * t ^ (-2 * α)) * s ^ (α + 1 / 2) * 1) := by ring
          _ = _ := by rw [ht_eq]
      · push Not at hα0; subst hα0; simp [inv2a]
    have hterm2 : ‖u₁ s * (u₁ t)⁻¹‖ ≤ (A_hi / A_lo * logFac) * (t ^ (|α| - 1 / 2) * s ^ (-|α| + 1 / 2) *
        if α ≠ 0 then 1 else Real.log (2 / bracket (‖lam‖ * s))) := by
      rw [norm_mul, norm_inv]
      have h1 : ‖u₁ s‖ * ‖u₁ t‖⁻¹ ≤ (A_hi / A_lo) * (s ^ (α + 1 / 2) * t ^ (-(α + 1 / 2))) := by
        have hinv : ‖u₁ t‖⁻¹ ≤ (A_lo * t ^ (α + 1 / 2))⁻¹ :=
          inv_anti₀ (mul_pos hAlo_pos (Real.rpow_pos_of_pos ht _)) hu1t_lo
        calc ‖u₁ s‖ * ‖u₁ t‖⁻¹ ≤ (A_hi * s ^ (α + 1 / 2)) * (A_lo * t ^ (α + 1 / 2))⁻¹ :=
              mul_le_mul hu1s hinv (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
          _ = (A_hi / A_lo) * (s ^ (α + 1 / 2) * t ^ (-(α + 1 / 2))) := by
              rw [mul_inv, Real.rpow_neg (le_of_lt ht)]; ring
      have hratio : s ^ (α + 1 / 2) * t ^ (-(α + 1 / 2)) ≤ t ^ (|α| - 1 / 2) * s ^ (-|α| + 1 / 2) := by
        have hdiv1 : s ^ (α + 1 / 2) * t ^ (-(α + 1 / 2)) = (s / t) ^ (α + 1 / 2) := by
          rw [Real.rpow_neg (le_of_lt ht), ← div_eq_mul_inv, Real.div_rpow (le_of_lt hs) (le_of_lt ht)]
        have hdiv2 : t ^ (|α| - 1 / 2) * s ^ (-|α| + 1 / 2) = (s / t) ^ (-|α| + 1 / 2) := by
          have hexp : |α| - 1 / 2 = -(-|α| + 1 / 2) := by ring
          rw [hexp, Real.rpow_neg (le_of_lt ht), mul_comm, ← div_eq_mul_inv,
            Real.div_rpow (le_of_lt hs) (le_of_lt ht)]
        rw [hdiv1, hdiv2]
        exact Real.rpow_le_rpow_of_exponent_ge (div_pos hs ht) ((div_le_one ht).mpr hst)
          (by linarith [neg_abs_le α])
      have h1le : 1 ≤ logFac * (if α ≠ 0 then 1 else Real.log (2 / bracket (‖lam‖ * s))) := by
        split_ifs
        · simpa [logFac] using le_max_right (Real.log 2)⁻¹ 1
        · have hlog_ge : Real.log 2 ≤ Real.log (2 / bracket (‖lam‖ * s)) :=
            Real.log_le_log two_pos (by
              rw [le_div_iff₀ (bracket_pos (ne_of_gt (mul_pos hlam_pos hs)))]
              linarith [bracket_le_one (‖lam‖ * s)])
          calc (1 : ℝ) = (Real.log 2)⁻¹ * Real.log 2 := (inv_mul_cancel₀ (ne_of_gt hlog2_pos)).symm
            _ ≤ logFac * Real.log (2 / bracket (‖lam‖ * s)) :=
              mul_le_mul (le_max_left _ _) hlog_ge (le_of_lt hlog2_pos) (by positivity)
      calc ‖u₁ s‖ * ‖u₁ t‖⁻¹
          ≤ (A_hi / A_lo) * (t ^ (|α| - 1 / 2) * s ^ (-|α| + 1 / 2)) * 1 := by
            simpa [mul_one] using h1.trans (mul_le_mul_of_nonneg_left hratio (by positivity))
        _ ≤ (A_hi / A_lo) * (t ^ (|α| - 1 / 2) * s ^ (-|α| + 1 / 2)) *
            (logFac * if α ≠ 0 then 1 else Real.log (2 / bracket (‖lam‖ * s))) :=
            mul_le_mul_of_nonneg_left h1le
              (mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.rpow_nonneg (le_of_lt hs) _)))
        _ = _ := by ring
    have hB_le : B_sm1 ≤ B_sm := by simp only [B_sm]; linarith [le_max_right B_sm0 B_sm1]
    have hnn_rhs : 0 ≤ bracket (‖lam‖ * t) ^ (|α| - 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s :=
      mul_nonneg (mul_nonneg hbr1_nn (le_of_lt (Real.exp_pos _))) hQ_nn
    calc ‖u₁ s * deriv u₁ t * (∫ τ in s..t, invSq τ) + u₁ s * (u₁ t)⁻¹‖
        ≤ (A_hi * A1 / A_lo ^ 2 * inv2a + A_hi / A_lo * logFac) *
          (t ^ (|α| - 1 / 2) * s ^ (-|α| + 1 / 2) * if α ≠ 0 then 1 else Real.log (2 / bracket (‖lam‖ * s))) := by
          have := (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
          linarith
      _ ≤ (A_hi * A1 / A_lo ^ 2 * inv2a + A_hi / A_lo * logFac) *
          ((Cs_t1 * Cs_s * Real.exp r) * bracket (‖lam‖ * t) ^ (|α| - 1 / 2) *
            Real.exp (|lam.im| * t) * bgQ α lam s) :=
          mul_le_mul_of_nonneg_left hmain1 (by positivity)
      _ = B_sm1 * (bracket (‖lam‖ * t) ^ (|α| - 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s) := by
          simp only [B_sm1]; ring
      _ ≤ B_sm * (bracket (‖lam‖ * t) ^ (|α| - 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s) :=
          mul_le_mul_of_nonneg_right hB_le hnn_rhs
      _ = _ := by ring

/-- Existence and Brandolini–Gigante uniform bounds for the Bessel Green's function
`k(t, s) = u₁(s) u₂(t) - u₂(s) u₁(t)` for all `α > -1`, `lam ≠ 0`, and `0 < s ≤ t`. -/
lemma exists_besselGreen {α : ℝ} (hα : -1 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℂ), lam ≠ 0 →
      ∃ u₂ u₂' : ℝ → ℂ,
        (∀ t : ℝ, 0 < t → HasDerivAt u₂ (u₂' t) t) ∧
        (∀ t : ℝ, 0 < t → HasDerivAt u₂' ((((α ^ 2 - 1 / 4 : ℝ) : ℂ) / (t : ℂ) ^ 2 - lam ^ 2) * u₂ t) t) ∧
        (∀ t : ℝ, 0 < t → eBessel α lam t * u₂' t - deriv (eBessel α lam) t * u₂ t = 1) ∧
        (∀ s t : ℝ, 0 < s → s ≤ t →
          let k := eBessel α lam s * u₂ t - u₂ s * eBessel α lam t
          let k' := eBessel α lam s * u₂' t - u₂ s * deriv (eBessel α lam) t
          ‖k‖ ≤ (C / ‖lam‖) * bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s ∧
          ‖k'‖ ≤ C * bracket (‖lam‖ * t) ^ (|α| - 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s) := by
  obtain ⟨r, c₁, c₂, hr0, hr1, hc₁, hc₂, hser⟩ := exists_small_bessel_radius hα
  set A_lo := c₁ / 2 ^ α
  set A_hi := c₂ / 2 ^ α
  set A1 := (|α + 1 / 2| * c₂ + r ^ 2 * c₂ / 2) / 2 ^ α
  have h2α_pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
  have hAlo_pos : 0 < A_lo := div_pos hc₁ h2α_pos
  have hAhi_pos : 0 < A_hi := div_pos hc₂ h2α_pos
  have hA1_pos : 0 < A1 := by positivity
  obtain ⟨B_sm, hBsm_pos, hBsm⟩ := besselGreen_small_bound hα hr0 hr1 hAlo_pos hAhi_pos hA1_pos
  obtain ⟨Cl_t0, hCl_t0_pos, hCl_t0⟩ := one_le_const_mul_bracket_rpow hr0 hr1 (|α| + 1 / 2)
  obtain ⟨Cl_t1, hCl_t1_pos, hCl_t1⟩ := one_le_const_mul_bracket_rpow hr0 hr1 (|α| - 1 / 2)
  obtain ⟨Cl_s, hCl_s_pos, hCl_s⟩ := one_le_const_mul_bracket_rpow hr0 hr1 (-|α| + 1 / 2)
  set E_gr := 2 * Real.exp (2 * |α ^ 2 - 1 / 4| / r)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set B_ll := E_gr * max Cl_t0 Cl_t1 * (Cl_s * max (Real.log 2)⁻¹ 1) + 1
  set B_cr := E_gr * B_sm * (bracket r ^ (|α| + 1 / 2) + bracket r ^ (|α| - 1 / 2)) * max Cl_t0 Cl_t1 + 1
  set C := max (max B_sm B_ll) B_cr
  refine ⟨C, by positivity, fun lam hlam => ?_⟩
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  set t₀ := r / ‖lam‖
  have ht₀_pos : 0 < t₀ := div_pos hr0 hlam_pos
  set u₁ := eBessel α lam
  have hu₁_small : ∀ t : ℝ, 0 < t → t ≤ t₀ →
      A_lo * t ^ (α + 1 / 2) ≤ ‖u₁ t‖ ∧ ‖u₁ t‖ ≤ A_hi * t ^ (α + 1 / 2) ∧
      ‖deriv u₁ t‖ ≤ A1 * t ^ (α - 1 / 2) := by
    intro t ht htt₀
    have hlt : ‖lam‖ * t ≤ r := by
      have := mul_le_mul_of_nonneg_left htt₀ (le_of_lt hlam_pos)
      simpa [t₀, mul_div_cancel₀ _ (ne_of_gt hlam_pos)] using this
    have hw : ‖lam * (t : ℂ)‖ ≤ r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]; exact hlt
    have hs := hser (lam * (t : ℂ)) hw
    refine ⟨?_, ?_, ?_⟩
    · unfold u₁ eBessel
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos (Real.rpow_pos_of_pos ht _) h2α_pos)]
      calc A_lo * t ^ (α + 1 / 2) = t ^ (α + 1 / 2) / 2 ^ α * c₁ := by simp only [A_lo]; ring
        _ ≤ t ^ (α + 1 / 2) / 2 ^ α * ‖besselSeries α (lam * (t : ℂ))‖ := by gcongr; exact hs.1
    · unfold u₁ eBessel
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos (Real.rpow_pos_of_pos ht _) h2α_pos)]
      calc t ^ (α + 1 / 2) / 2 ^ α * ‖besselSeries α (lam * (t : ℂ))‖
          ≤ t ^ (α + 1 / 2) / 2 ^ α * c₂ := by gcongr; exact hs.2.1
        _ = A_hi * t ^ (α + 1 / 2) := by simp only [A_hi]; ring
    · rw [(hasDerivAt_eBessel hα lam ht).deriv]
      have hbd_next : ‖eBessel (α + 1) lam t‖ ≤ c₂ / (2 * 2 ^ α) * (t * t ^ (α + 1 / 2)) := by
        unfold eBessel
        have h2α1 : (2 : ℝ) ^ (α + 1) = 2 * 2 ^ α := by rw [Real.rpow_add two_pos, Real.rpow_one]; ring
        have htp : t ^ ((α + 1) + 1 / 2) = t * t ^ (α + 1 / 2) := by
          have : (α + 1) + 1 / 2 = (α + 1 / 2) + 1 := by ring
          rw [this, Real.rpow_add ht, Real.rpow_one]; ring
        rw [h2α1, htp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos (mul_pos ht (Real.rpow_pos_of_pos ht _)) (by positivity))]
        calc t * t ^ (α + 1 / 2) / (2 * 2 ^ α) * ‖besselSeries (α + 1) (lam * (t : ℂ))‖
            ≤ t * t ^ (α + 1 / 2) / (2 * 2 ^ α) * c₂ := by gcongr; exact hs.2.2
          _ = c₂ / (2 * 2 ^ α) * (t * t ^ (α + 1 / 2)) := by ring
      have hpow_sub : t ^ (α + 1 / 2) / t = t ^ (α - 1 / 2) := by
        rw [← Real.rpow_sub_one (ne_of_gt ht)]; congr 1; ring
      have hpow_add : t * t ^ (α + 1 / 2) = t ^ 2 * t ^ (α - 1 / 2) := by
        rw [← hpow_sub]; field_simp [ne_of_gt ht]
      have hhi : ‖u₁ t‖ ≤ A_hi * t ^ (α + 1 / 2) := by
        unfold u₁ eBessel
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos (Real.rpow_pos_of_pos ht _) h2α_pos)]
        calc t ^ (α + 1 / 2) / 2 ^ α * ‖besselSeries α (lam * (t : ℂ))‖
            ≤ t ^ (α + 1 / 2) / 2 ^ α * c₂ := by gcongr; exact hs.2.1
          _ = A_hi * t ^ (α + 1 / 2) := by simp only [A_hi]; ring
      calc ‖((α + 1 / 2 : ℝ) : ℂ) / (t : ℂ) * u₁ t - lam ^ 2 * eBessel (α + 1) lam t‖
          ≤ ‖((α + 1 / 2 : ℝ) : ℂ) / (t : ℂ) * u₁ t‖ + ‖lam ^ 2 * eBessel (α + 1) lam t‖ := norm_sub_le _ _
        _ = |α + 1 / 2| / t * ‖u₁ t‖ + ‖lam‖ ^ 2 * ‖eBessel (α + 1) lam t‖ := by
            rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, norm_mul, norm_pow]
        _ ≤ |α + 1 / 2| / t * (A_hi * t ^ (α + 1 / 2)) +
            ‖lam‖ ^ 2 * (c₂ / (2 * 2 ^ α) * (t * t ^ (α + 1 / 2))) := by gcongr
        _ = |α + 1 / 2| * A_hi * (t ^ (α + 1 / 2) / t) +
            (‖lam‖ * t) ^ 2 * (c₂ / (2 * 2 ^ α)) * t ^ (α - 1 / 2) := by rw [hpow_add]; ring
        _ ≤ |α + 1 / 2| * A_hi * t ^ (α - 1 / 2) + r ^ 2 * (c₂ / (2 * 2 ^ α)) * t ^ (α - 1 / 2) := by
            rw [hpow_sub]
            have hsq : (‖lam‖ * t) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hlt 2
            gcongr
        _ = A1 * t ^ (α - 1 / 2) := by simp only [A_hi, A1]; ring
  have hu₁_ne : ∀ t : ℝ, 0 < t → t ≤ t₀ → u₁ t ≠ 0 := fun t ht htt₀ =>
    norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hAlo_pos (Real.rpow_pos_of_pos ht _)) (hu₁_small t ht htt₀).1)
  obtain ⟨u₂, u₂', hu₂_d1, hu₂_d2, hW, hu₂_sm, hu₂'_sm⟩ :=
    besselGreen_exists_u2 hα hr0 hlam hu₁_ne
  refine ⟨u₂, u₂', hu₂_d1, hu₂_d2, hW, ?_⟩
  have hcase_sm := hBsm lam u₂ u₂' hlam hu₁_small hu₂_sm hu₂'_sm
  -- Grönwall propagation on `[a, t]` for `t₀ ≤ a ≤ t`
  let q : ℝ → ℂ := fun t => (((α ^ 2 - 1 / 4 : ℝ) : ℂ) / (t : ℂ) ^ 2)
  have hq_cont : ContinuousOn q (Ici t₀) :=
    continuousOn_const.div (Complex.continuous_ofReal.pow 2).continuousOn fun s hs =>
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le ht₀_pos (mem_Ici.mp hs))))
  have hgr_prop : ∀ s a t : ℝ, 0 < s → t₀ ≤ a → a ≤ t →
      ‖u₁ s * u₂ t - u₂ s * u₁ t‖ + ‖u₁ s * u₂' t - u₂ s * deriv u₁ t‖ / ‖lam‖ ≤
        E_gr * (‖u₁ s * u₂ a - u₂ s * u₁ a‖ + ‖u₁ s * u₂' a - u₂ s * deriv u₁ a‖ / ‖lam‖) *
          Real.exp (|lam.im| * (t - a)) := by
    intro s a t _ ha hat
    have ha_pos : 0 < a := lt_of_lt_of_le ht₀_pos ha
    have hgr := ode2_gronwall_bound hat hlam
      (u := fun x => u₁ s * u₂ x - u₂ s * u₁ x)
      (u' := fun x => u₁ s * u₂' x - u₂ s * deriv u₁ x)
      (q := q)
      (fun x hx => ((hu₂_d1 x (lt_of_lt_of_le ha_pos hx.1)).const_mul (u₁ s)).sub
        (((hasDerivAt_eBessel hα lam (lt_of_lt_of_le ha_pos hx.1)).differentiableAt.hasDerivAt).const_mul (u₂ s)))
      (fun x hx => by
        have h1 := (hu₂_d2 x (lt_of_lt_of_le ha_pos hx.1)).const_mul (u₁ s)
        have h2 := (hasDerivAt_deriv_eBessel hα lam (lt_of_lt_of_le ha_pos hx.1)).const_mul (u₂ s)
        refine (h1.sub h2).congr_deriv ?_; simp only [q]; ring)
      (hq_cont.mono (fun x hx => ha.trans hx.1))
      t ⟨hat, le_rfl⟩
    have hint_q : ∫ x in a..t, ‖q x‖ ≤ |α ^ 2 - 1 / 4| / a := by
      have heq_q : ∀ x ∈ Set.uIcc a t, ‖q x‖ = |α ^ 2 - 1 / 4| / x ^ 2 := by
        intro x hx; rw [Set.uIcc_of_le hat] at hx
        simp only [q, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow,
          abs_of_pos (lt_of_lt_of_le ha_pos hx.1)]
      rw [intervalIntegral.integral_congr heq_q]
      have hhas : ∀ x ∈ Set.uIcc a t,
          HasDerivAt (fun y : ℝ => -(|α ^ 2 - 1 / 4| * y⁻¹)) (|α ^ 2 - 1 / 4| / x ^ 2) x := by
        intro x hx; rw [Set.uIcc_of_le hat] at hx
        simpa [div_eq_mul_inv, Pi.neg_def] using
          ((hasDerivAt_inv (ne_of_gt (lt_of_lt_of_le ha_pos hx.1))).const_mul |α ^ 2 - 1 / 4|).neg
      have hint : IntervalIntegrable (fun x : ℝ => |α ^ 2 - 1 / 4| / x ^ 2) volume a t :=
        ContinuousOn.intervalIntegrable_of_Icc hat
          (continuousOn_const.div (continuousOn_id.pow 2) fun x hx =>
            pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha_pos hx.1)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhas hint]
      have ht_pos : 0 < t := lt_of_lt_of_le ha_pos hat
      linarith [show 0 ≤ |α ^ 2 - 1 / 4| * t⁻¹ by positivity, div_eq_mul_inv |α ^ 2 - 1 / 4| a]
    have hq_bd : 2 / ‖lam‖ * ∫ x in a..t, ‖q x‖ ≤ 2 * |α ^ 2 - 1 / 4| / r := by
      calc 2 / ‖lam‖ * ∫ x in a..t, ‖q x‖
          ≤ 2 / ‖lam‖ * (|α ^ 2 - 1 / 4| / a) := by gcongr
        _ ≤ 2 / ‖lam‖ * (|α ^ 2 - 1 / 4| / t₀) := by gcongr
        _ = 2 * |α ^ 2 - 1 / 4| / r := by simp only [t₀]; field_simp [ne_of_gt hlam_pos, ne_of_gt hr0]
    calc _ ≤ 2 * (‖u₁ s * u₂ a - u₂ s * u₁ a‖ + ‖u₁ s * u₂' a - u₂ s * deriv u₁ a‖ / ‖lam‖) *
            Real.exp (|lam.im| * (t - a) + 2 / ‖lam‖ * ∫ x in a..t, ‖q x‖) := hgr
      _ ≤ 2 * (‖u₁ s * u₂ a - u₂ s * u₁ a‖ + ‖u₁ s * u₂' a - u₂ s * deriv u₁ a‖ / ‖lam‖) *
            Real.exp (|lam.im| * (t - a) + 2 * |α ^ 2 - 1 / 4| / r) := by gcongr
      _ = E_gr * (‖u₁ s * u₂ a - u₂ s * u₁ a‖ + ‖u₁ s * u₂' a - u₂ s * deriv u₁ a‖ / ‖lam‖) *
            Real.exp (|lam.im| * (t - a)) := by rw [Real.exp_add]; simp only [E_gr]; ring
  intro s t hs hst
  have hQ_nn : 0 ≤ bgQ α lam s := le_of_lt (bgQ_pos hlam hs)
  have hbr0_nn : 0 ≤ bracket (‖lam‖ * t) ^ (|α| + 1 / 2) := Real.rpow_nonneg (bracket_nonneg _) _
  have hbr1_nn : 0 ≤ bracket (‖lam‖ * t) ^ (|α| - 1 / 2) := Real.rpow_nonneg (bracket_nonneg _) _
  have hnn0 : 0 ≤ bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s :=
    mul_nonneg (mul_nonneg hbr0_nn (le_of_lt (Real.exp_pos _))) hQ_nn
  have hnn1 : 0 ≤ bracket (‖lam‖ * t) ^ (|α| - 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s :=
    mul_nonneg (mul_nonneg hbr1_nn (le_of_lt (Real.exp_pos _))) hQ_nn
  by_cases htt₀ : t ≤ t₀
  · obtain ⟨h0, h1⟩ := hcase_sm s t hs hst htt₀
    have hBC : B_sm ≤ C := (le_max_left B_sm B_ll).trans (le_max_left _ B_cr)
    exact ⟨h0.trans (by
      calc (B_sm / ‖lam‖) * bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s
          = (B_sm / ‖lam‖) * (bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s) := by ring
        _ ≤ (C / ‖lam‖) * (bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s) := by gcongr
        _ = _ := by ring),
      h1.trans (by nlinarith)⟩
  · push Not at htt₀
    have hlt_ge : r ≤ ‖lam‖ * t := by
      have := mul_le_mul_of_nonneg_left (le_of_lt htt₀) (le_of_lt hlam_pos)
      simpa [t₀, mul_div_cancel₀ _ (ne_of_gt hlam_pos)] using this
    have hbt0 := hCl_t0 (‖lam‖ * t) hlt_ge
    have hbt1 := hCl_t1 (‖lam‖ * t) hlt_ge
    by_cases hst₀ : t₀ ≤ s
    · have hls_ge : r ≤ ‖lam‖ * s := by
        have := mul_le_mul_of_nonneg_left hst₀ (le_of_lt hlam_pos)
        simpa [t₀, mul_div_cancel₀ _ (ne_of_gt hlam_pos)] using this
      have hbs := hCl_s (‖lam‖ * s) hls_ge
      have hgr := hgr_prop s s t hs hst₀ hst
      have hks : u₁ s * u₂ s - u₂ s * u₁ s = 0 := by ring
      have hk's : u₁ s * u₂' s - u₂ s * deriv u₁ s = 1 := by linear_combination hW s hs
      rw [hks, hk's, norm_zero, norm_one, zero_add] at hgr
      have h1_le_Q : 1 ≤ Cl_s * max (Real.log 2)⁻¹ 1 * (Real.exp (|lam.im| * s) * bgQ α lam s) := by
        have hexp0 : Real.exp (|lam.im| * s) * Real.exp (-|lam.im| * s) = 1 := by
          rw [← Real.exp_add]; simp
        unfold bgQ
        split_ifs with hα0
        · have heq : Cl_s * max (Real.log 2)⁻¹ 1 *
              (Real.exp (|lam.im| * s) * (bracket (‖lam‖ * s) ^ (-|α| + 1 / 2) * Real.exp (-|lam.im| * s))) =
              Cl_s * bracket (‖lam‖ * s) ^ (-|α| + 1 / 2) * max (Real.log 2)⁻¹ 1 := by
            calc _ = Cl_s * bracket (‖lam‖ * s) ^ (-|α| + 1 / 2) * max (Real.log 2)⁻¹ 1 *
                  (Real.exp (|lam.im| * s) * Real.exp (-|lam.im| * s)) := by ring
              _ = _ := by rw [hexp0, mul_one]
          rw [heq]
          have hnn : 0 ≤ Cl_s * bracket (‖lam‖ * s) ^ (-|α| + 1 / 2) :=
            mul_nonneg (le_of_lt hCl_s_pos) (Real.rpow_nonneg (bracket_nonneg _) _)
          calc (1 : ℝ) ≤ Cl_s * bracket (‖lam‖ * s) ^ (-|α| + 1 / 2) * 1 := by simpa using hbs
            _ ≤ Cl_s * bracket (‖lam‖ * s) ^ (-|α| + 1 / 2) * max (Real.log 2)⁻¹ 1 :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) hnn
        · push Not at hα0; subst hα0
          simp only [abs_zero, neg_zero, zero_add] at hbs ⊢
          have hexp0 : Real.exp (|lam.im| * s) * (bracket (‖lam‖ * s) ^ (1 / 2 : ℝ) *
              Real.log (2 / bracket (‖lam‖ * s)) * Real.exp (-|lam.im| * s)) =
              bracket (‖lam‖ * s) ^ (1 / 2 : ℝ) * Real.log (2 / bracket (‖lam‖ * s)) := by
            rw [mul_comm (Real.exp (|lam.im| * s)), mul_assoc, ← Real.exp_add]
            have : -|lam.im| * s + |lam.im| * s = 0 := by ring
            rw [this, Real.exp_zero, mul_one]
          rw [hexp0]
          have hlog_ge : Real.log 2 ≤ Real.log (2 / bracket (‖lam‖ * s)) :=
            Real.log_le_log two_pos (by
              rw [le_div_iff₀ (bracket_pos (ne_of_gt (mul_pos hlam_pos hs)))]
              linarith [bracket_le_one (‖lam‖ * s)])
          have hlog1 : 1 ≤ max (Real.log 2)⁻¹ 1 * Real.log (2 / bracket (‖lam‖ * s)) := by
            calc (1 : ℝ) = (Real.log 2)⁻¹ * Real.log 2 := (inv_mul_cancel₀ (ne_of_gt hlog2_pos)).symm
              _ ≤ max (Real.log 2)⁻¹ 1 * Real.log (2 / bracket (‖lam‖ * s)) :=
                mul_le_mul (le_max_left _ _) hlog_ge (le_of_lt hlog2_pos) (by positivity)
          calc (1 : ℝ) = 1 * 1 := by ring
            _ ≤ (Cl_s * bracket (‖lam‖ * s) ^ (1 / 2 : ℝ)) *
                (max (Real.log 2)⁻¹ 1 * Real.log (2 / bracket (‖lam‖ * s))) :=
                mul_le_mul hbs hlog1 zero_le_one (by positivity)
            _ = _ := by ring
      have hBC : B_ll ≤ C := (le_max_right B_sm B_ll).trans (le_max_left _ B_cr)
      have hexp_split : Real.exp (|lam.im| * (t - s)) * Real.exp (|lam.im| * s) = Real.exp (|lam.im| * t) := by
        rw [← Real.exp_add]; congr 1; ring
      constructor
      · have h0 : ‖u₁ s * u₂ t - u₂ s * u₁ t‖ ≤ (E_gr / ‖lam‖) * Real.exp (|lam.im| * (t - s)) := by
          have := (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (le_of_lt hlam_pos))).trans hgr
          simpa [div_eq_mul_inv, mul_assoc] using this
        have hle : E_gr * Cl_t0 * (Cl_s * max (Real.log 2)⁻¹ 1) ≤ C := by
          have : E_gr * Cl_t0 ≤ E_gr * max Cl_t0 Cl_t1 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
          have h1 : E_gr * Cl_t0 * (Cl_s * max (Real.log 2)⁻¹ 1) ≤ B_ll := by
            simp only [B_ll]
            linarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ Cl_s * max (Real.log 2)⁻¹ 1)]
          exact h1.trans hBC
        calc ‖u₁ s * u₂ t - u₂ s * u₁ t‖
            ≤ (E_gr / ‖lam‖) * Real.exp (|lam.im| * (t - s)) * (Cl_t0 * bracket (‖lam‖ * t) ^ (|α| + 1 / 2)) *
              (Cl_s * max (Real.log 2)⁻¹ 1 * (Real.exp (|lam.im| * s) * bgQ α lam s)) := by
                have hstep := mul_le_mul_of_nonneg_left hbt0 (by positivity : 0 ≤ (E_gr / ‖lam‖) * Real.exp (|lam.im| * (t - s)))
                have hstep2 := mul_le_mul hstep h1_le_Q zero_le_one
                  (mul_nonneg (by positivity) (mul_nonneg (le_of_lt hCl_t0_pos) hbr0_nn))
                exact h0.trans (by simpa [mul_one] using hstep2)
          _ = (E_gr * Cl_t0 * (Cl_s * max (Real.log 2)⁻¹ 1) / ‖lam‖) *
              (bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * (Real.exp (|lam.im| * (t - s)) * Real.exp (|lam.im| * s)) * bgQ α lam s) := by ring
          _ ≤ (C / ‖lam‖) * (bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s) := by
              rw [hexp_split]; gcongr
          _ = _ := by ring
      · have h1 : ‖u₁ s * u₂' t - u₂ s * deriv u₁ t‖ ≤ E_gr * Real.exp (|lam.im| * (t - s)) := by
          have := (le_add_of_nonneg_left (norm_nonneg _)).trans hgr
          rw [div_le_iff₀ hlam_pos] at this
          exact this.trans (le_of_eq (by field_simp [ne_of_gt hlam_pos]))
        have hle : E_gr * Cl_t1 * (Cl_s * max (Real.log 2)⁻¹ 1) ≤ C := by
          have : E_gr * Cl_t1 ≤ E_gr * max Cl_t0 Cl_t1 :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
          have h1' : E_gr * Cl_t1 * (Cl_s * max (Real.log 2)⁻¹ 1) ≤ B_ll := by
            simp only [B_ll]
            linarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ Cl_s * max (Real.log 2)⁻¹ 1)]
          exact h1'.trans hBC
        calc ‖u₁ s * u₂' t - u₂ s * deriv u₁ t‖
            ≤ E_gr * Real.exp (|lam.im| * (t - s)) * (Cl_t1 * bracket (‖lam‖ * t) ^ (|α| - 1 / 2)) *
              (Cl_s * max (Real.log 2)⁻¹ 1 * (Real.exp (|lam.im| * s) * bgQ α lam s)) := by
                have hstep := mul_le_mul_of_nonneg_left hbt1 (by positivity : 0 ≤ E_gr * Real.exp (|lam.im| * (t - s)))
                have hstep2 := mul_le_mul hstep h1_le_Q zero_le_one
                  (mul_nonneg (by positivity) (mul_nonneg (le_of_lt hCl_t1_pos) hbr1_nn))
                exact h1.trans (by simpa [mul_one] using hstep2)
          _ = (E_gr * Cl_t1 * (Cl_s * max (Real.log 2)⁻¹ 1)) *
              (bracket (‖lam‖ * t) ^ (|α| - 1 / 2) * (Real.exp (|lam.im| * (t - s)) * Real.exp (|lam.im| * s)) * bgQ α lam s) := by ring
          _ ≤ C * (bracket (‖lam‖ * t) ^ (|α| - 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s) := by
              rw [hexp_split]; exact mul_le_mul_of_nonneg_right hle hnn1
          _ = _ := by ring
    · push Not at hst₀
      obtain ⟨h0_t₀, h1_t₀⟩ := hcase_sm s t₀ hs (le_of_lt hst₀) le_rfl
      have hlam_t₀ : ‖lam‖ * t₀ = r := mul_div_cancel₀ r (ne_of_gt hlam_pos)
      rw [hlam_t₀] at h0_t₀ h1_t₀
      have hgr := hgr_prop s t₀ t hs le_rfl (le_of_lt htt₀)
      have hinit : ‖u₁ s * u₂ t₀ - u₂ s * u₁ t₀‖ + ‖u₁ s * u₂' t₀ - u₂ s * deriv u₁ t₀‖ / ‖lam‖ ≤
          (B_sm * (bracket r ^ (|α| + 1 / 2) + bracket r ^ (|α| - 1 / 2)) / ‖lam‖) *
            Real.exp (|lam.im| * t₀) * bgQ α lam s := by
        have h1' : ‖u₁ s * u₂' t₀ - u₂ s * deriv u₁ t₀‖ / ‖lam‖ ≤
            (B_sm / ‖lam‖) * bracket r ^ (|α| - 1 / 2) * Real.exp (|lam.im| * t₀) * bgQ α lam s := by
          rw [div_le_iff₀ hlam_pos]
          calc ‖u₁ s * u₂' t₀ - u₂ s * deriv u₁ t₀‖
              ≤ B_sm * bracket r ^ (|α| - 1 / 2) * Real.exp (|lam.im| * t₀) * bgQ α lam s := h1_t₀
            _ = _ := by field_simp [ne_of_gt hlam_pos]
        linarith [show (B_sm / ‖lam‖) * bracket r ^ (|α| + 1 / 2) * Real.exp (|lam.im| * t₀) * bgQ α lam s +
            (B_sm / ‖lam‖) * bracket r ^ (|α| - 1 / 2) * Real.exp (|lam.im| * t₀) * bgQ α lam s =
            (B_sm * (bracket r ^ (|α| + 1 / 2) + bracket r ^ (|α| - 1 / 2)) / ‖lam‖) *
              Real.exp (|lam.im| * t₀) * bgQ α lam s by ring]
      have hexp_split : Real.exp (|lam.im| * t₀) * Real.exp (|lam.im| * (t - t₀)) = Real.exp (|lam.im| * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hcomb : ‖u₁ s * u₂ t - u₂ s * u₁ t‖ + ‖u₁ s * u₂' t - u₂ s * deriv u₁ t‖ / ‖lam‖ ≤
          (E_gr * B_sm * (bracket r ^ (|α| + 1 / 2) + bracket r ^ (|α| - 1 / 2)) / ‖lam‖) *
            Real.exp (|lam.im| * t) * bgQ α lam s := by
        calc _ ≤ E_gr * ((B_sm * (bracket r ^ (|α| + 1 / 2) + bracket r ^ (|α| - 1 / 2)) / ‖lam‖) *
                Real.exp (|lam.im| * t₀) * bgQ α lam s) * Real.exp (|lam.im| * (t - t₀)) :=
              hgr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinit (by positivity))
                (le_of_lt (Real.exp_pos _)))
          _ = (E_gr * B_sm * (bracket r ^ (|α| + 1 / 2) + bracket r ^ (|α| - 1 / 2)) / ‖lam‖) *
              (Real.exp (|lam.im| * t₀) * Real.exp (|lam.im| * (t - t₀))) * bgQ α lam s := by ring
          _ = _ := by rw [hexp_split]
      have hBC : B_cr ≤ C := le_max_right _ _
      have hcoeff_nn : 0 ≤ E_gr * B_sm * (bracket r ^ (|α| + 1 / 2) + bracket r ^ (|α| - 1 / 2)) :=
        mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (add_nonneg (Real.rpow_nonneg (bracket_nonneg _) _) (Real.rpow_nonneg (bracket_nonneg _) _))
      constructor
      · have h0 := (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (le_of_lt hlam_pos))).trans hcomb
        have hle : E_gr * B_sm * (bracket r ^ (|α| + 1 / 2) + bracket r ^ (|α| - 1 / 2)) * Cl_t0 ≤ C := by
          have h1 : E_gr * B_sm * (bracket r ^ (|α| + 1 / 2) + bracket r ^ (|α| - 1 / 2)) * Cl_t0 ≤ B_cr := by
            simp only [B_cr]; linarith [mul_le_mul_of_nonneg_left (le_max_left Cl_t0 Cl_t1) hcoeff_nn]
          exact h1.trans hBC
        calc ‖u₁ s * u₂ t - u₂ s * u₁ t‖
            ≤ (E_gr * B_sm * (bracket r ^ (|α| + 1 / 2) + bracket r ^ (|α| - 1 / 2)) / ‖lam‖) *
              Real.exp (|lam.im| * t) * bgQ α lam s * (Cl_t0 * bracket (‖lam‖ * t) ^ (|α| + 1 / 2)) := by
                have hnn_lhs : 0 ≤ (E_gr * B_sm * (bracket r ^ (|α| + 1 / 2) + bracket r ^ (|α| - 1 / 2)) / ‖lam‖) *
                    Real.exp (|lam.im| * t) * bgQ α lam s :=
                  mul_nonneg (mul_nonneg (div_nonneg hcoeff_nn (le_of_lt hlam_pos)) (le_of_lt (Real.exp_pos _))) hQ_nn
                have hstep := mul_le_mul_of_nonneg_left hbt0 hnn_lhs
                rw [mul_one] at hstep
                exact h0.trans hstep
          _ = (E_gr * B_sm * (bracket r ^ (|α| + 1 / 2) + bracket r ^ (|α| - 1 / 2)) * Cl_t0 / ‖lam‖) *
              (bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s) := by ring
          _ ≤ (C / ‖lam‖) * (bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s) := by
              gcongr
          _ = _ := by ring
      · have h1 := (le_add_of_nonneg_left (norm_nonneg _)).trans hcomb
        rw [div_le_iff₀ hlam_pos] at h1
        have h1' : ‖u₁ s * u₂' t - u₂ s * deriv u₁ t‖ ≤
            E_gr * B_sm * (bracket r ^ (|α| + 1 / 2) + bracket r ^ (|α| - 1 / 2)) *
              Real.exp (|lam.im| * t) * bgQ α lam s := by
          calc ‖u₁ s * u₂' t - u₂ s * deriv u₁ t‖
              ≤ (E_gr * B_sm * (bracket r ^ (|α| + 1 / 2) + bracket r ^ (|α| - 1 / 2)) / ‖lam‖) *
                Real.exp (|lam.im| * t) * bgQ α lam s * ‖lam‖ := h1
            _ = _ := by field_simp [ne_of_gt hlam_pos]
        have hle : E_gr * B_sm * (bracket r ^ (|α| + 1 / 2) + bracket r ^ (|α| - 1 / 2)) * Cl_t1 ≤ C := by
          have h1'' : E_gr * B_sm * (bracket r ^ (|α| + 1 / 2) + bracket r ^ (|α| - 1 / 2)) * Cl_t1 ≤ B_cr := by
            simp only [B_cr]; linarith [mul_le_mul_of_nonneg_left (le_max_right Cl_t0 Cl_t1) hcoeff_nn]
          exact h1''.trans hBC
        calc ‖u₁ s * u₂' t - u₂ s * deriv u₁ t‖
            ≤ E_gr * B_sm * (bracket r ^ (|α| + 1 / 2) + bracket r ^ (|α| - 1 / 2)) *
              Real.exp (|lam.im| * t) * bgQ α lam s * (Cl_t1 * bracket (‖lam‖ * t) ^ (|α| - 1 / 2)) := by
                have hnn_lhs : 0 ≤ E_gr * B_sm * (bracket r ^ (|α| + 1 / 2) + bracket r ^ (|α| - 1 / 2)) *
                    Real.exp (|lam.im| * t) * bgQ α lam s :=
                  mul_nonneg (mul_nonneg hcoeff_nn (le_of_lt (Real.exp_pos _))) hQ_nn
                have hstep := mul_le_mul_of_nonneg_left hbt1 hnn_lhs
                rw [mul_one] at hstep
                exact h1'.trans hstep
          _ = (E_gr * B_sm * (bracket r ^ (|α| + 1 / 2) + bracket r ^ (|α| - 1 / 2)) * Cl_t1) *
              (bracket (‖lam‖ * t) ^ (|α| - 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s) := by ring
          _ ≤ C * (bracket (‖lam‖ * t) ^ (|α| - 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s) :=
              mul_le_mul_of_nonneg_right hle hnn1
          _ = _ := by ring

/-! ## Section 6: Volterra integral equation (Brandolini–Gigante Theorem A.2) and forcing bounds -/

lemma intervalIntegrable_of_Ioc {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hf : IntegrableOn f (Ioc a b) volume) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hf

lemma continuousOn_bgQ {α : ℝ} {lam : ℂ} (hlam : lam ≠ 0) : ContinuousOn (bgQ α lam) (Ioi 0) := by
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  have hbr_cont : ContinuousOn (fun s : ℝ => bracket (‖lam‖ * s)) (Ioi 0) :=
    ((continuous_abs.comp (continuous_const.mul continuous_id)).div
      (continuous_const.add (continuous_abs.comp (continuous_const.mul continuous_id)))
      fun _ => by dsimp; positivity).continuousOn
  have hbr_ne : ∀ s ∈ Ioi (0 : ℝ), bracket (‖lam‖ * s) ≠ 0 := fun s hs =>
    ne_of_gt (bracket_pos (ne_of_gt (mul_pos hlam_pos (mem_Ioi.mp hs))))
  have hexp : ContinuousOn (fun s : ℝ => Real.exp (-|lam.im| * s)) (Ioi 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  unfold bgQ
  split_ifs
  · exact (hbr_cont.rpow_const fun s hs => Or.inl (hbr_ne s hs)).mul hexp
  · exact ((hbr_cont.rpow_const fun s hs => Or.inl (hbr_ne s hs)).mul
      ((continuousOn_const.div hbr_cont hbr_ne).log fun s hs =>
        ne_of_gt (div_pos two_pos (bracket_pos (ne_of_gt (mul_pos hlam_pos (mem_Ioi.mp hs))))))).mul hexp

/-- Uniform bound on `P₀(s) * bgQ α lam s ≤ (2 * C_k) / ‖lam‖` for all `s > 0`. -/
lemma bgP0_mul_bgQ_le {α C_k : ℝ} (hCk : 0 ≤ C_k) {lam : ℂ} (hlam : lam ≠ 0) {s : ℝ} (hs : 0 < s) :
    (C_k / ‖lam‖) * bracket (‖lam‖ * s) ^ (|α| + 1 / 2) * Real.exp (|lam.im| * s) * bgQ α lam s ≤
      (2 * C_k) / ‖lam‖ := by
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  have hlt_pos : 0 < ‖lam‖ * s := mul_pos hlam_pos hs
  have hbr_pos : 0 < bracket (‖lam‖ * s) := bracket_pos (ne_of_gt hlt_pos)
  have hexp0 : Real.exp (|lam.im| * s) * Real.exp (-|lam.im| * s) = 1 := by
    rw [← Real.exp_add]; simp
  unfold bgQ
  split_ifs with hα0
  · have hpow : bracket (‖lam‖ * s) ^ (|α| + 1 / 2) * bracket (‖lam‖ * s) ^ (-|α| + 1 / 2) =
        bracket (‖lam‖ * s) := by
      rw [← Real.rpow_add hbr_pos]
      have : |α| + 1 / 2 + (-|α| + 1 / 2) = 1 := by ring
      rw [this, Real.rpow_one]
    calc (C_k / ‖lam‖) * bracket (‖lam‖ * s) ^ (|α| + 1 / 2) * Real.exp (|lam.im| * s) *
          (bracket (‖lam‖ * s) ^ (-|α| + 1 / 2) * Real.exp (-|lam.im| * s))
        = (C_k / ‖lam‖) * (bracket (‖lam‖ * s) ^ (|α| + 1 / 2) * bracket (‖lam‖ * s) ^ (-|α| + 1 / 2)) *
          (Real.exp (|lam.im| * s) * Real.exp (-|lam.im| * s)) := by ring
      _ = (C_k / ‖lam‖) * bracket (‖lam‖ * s) := by rw [hpow, hexp0, mul_one]
      _ ≤ (C_k / ‖lam‖) * 2 := by
          gcongr; linarith [bracket_le_one (‖lam‖ * s)]
      _ = (2 * C_k) / ‖lam‖ := by ring
  · push Not at hα0; subst hα0
    simp only [abs_zero, zero_add]
    have hpow : bracket (‖lam‖ * s) ^ (1 / 2 : ℝ) * bracket (‖lam‖ * s) ^ (1 / 2 : ℝ) =
        bracket (‖lam‖ * s) := by
      rw [← Real.rpow_add hbr_pos]; norm_num
    have hlog : bracket (‖lam‖ * s) * Real.log (2 / bracket (‖lam‖ * s)) ≤ 2 := by
      have h1 : Real.log (2 / bracket (‖lam‖ * s)) ≤ 2 / bracket (‖lam‖ * s) :=
        (Real.log_le_sub_one_of_pos (div_pos two_pos hbr_pos)).trans (by linarith)
      calc bracket (‖lam‖ * s) * Real.log (2 / bracket (‖lam‖ * s))
          ≤ bracket (‖lam‖ * s) * (2 / bracket (‖lam‖ * s)) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hbr_pos)
        _ = 2 := mul_div_cancel₀ 2 (ne_of_gt hbr_pos)
    calc (C_k / ‖lam‖) * bracket (‖lam‖ * s) ^ (1 / 2 : ℝ) * Real.exp (|lam.im| * s) *
          (bracket (‖lam‖ * s) ^ (1 / 2 : ℝ) * Real.log (2 / bracket (‖lam‖ * s)) * Real.exp (-|lam.im| * s))
        = (C_k / ‖lam‖) * (bracket (‖lam‖ * s) ^ (1 / 2 : ℝ) * bracket (‖lam‖ * s) ^ (1 / 2 : ℝ) *
          Real.log (2 / bracket (‖lam‖ * s))) * (Real.exp (|lam.im| * s) * Real.exp (-|lam.im| * s)) := by ring
      _ = (C_k / ‖lam‖) * (bracket (‖lam‖ * s) * Real.log (2 / bracket (‖lam‖ * s))) := by
          rw [hpow, hexp0, mul_one]
      _ ≤ (C_k / ‖lam‖) * 2 := mul_le_mul_of_nonneg_left hlog (div_nonneg hCk (le_of_lt hlam_pos))
      _ = (2 * C_k) / ‖lam‖ := by ring

/-- Brandolini–Gigante Theorem A.2 for our separable Bessel Green's function
`k(t, s) = u₁(s) u₂(t) - u₂(s) u₁(t)`: constructs a `C²` solution `R` on `(0, ∞)` of
`R'' + (λ² - (α² - 1/4)/t²) R = ψ(t) R + h(t)` with uniform bounds on `R` and `R'`. -/
lemma volterra_picard_bessel {α C_k : ℝ} (hα : -1 < α) (hCk_pos : 0 < C_k)
    {lam : ℂ} (hlam : lam ≠ 0) {u₂ u₂' : ℝ → ℂ}
    (hu₂_d1 : ∀ t : ℝ, 0 < t → HasDerivAt u₂ (u₂' t) t)
    (hu₂_d2 : ∀ t : ℝ, 0 < t → HasDerivAt u₂' ((((α ^ 2 - 1 / 4 : ℝ) : ℂ) / (t : ℂ) ^ 2 - lam ^ 2) * u₂ t) t)
    (hW : ∀ t : ℝ, 0 < t → eBessel α lam t * u₂' t - deriv (eBessel α lam) t * u₂ t = 1)
    (hk_bd : ∀ s t : ℝ, 0 < s → s ≤ t →
      ‖eBessel α lam s * u₂ t - u₂ s * eBessel α lam t‖ ≤
        (C_k / ‖lam‖) * bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s ∧
      ‖eBessel α lam s * u₂' t - u₂ s * deriv (eBessel α lam) t‖ ≤
        C_k * bracket (‖lam‖ * t) ^ (|α| - 1 / 2) * Real.exp (|lam.im| * t) * bgQ α lam s)
    {ψ h : ℝ → ℂ} (hψ_cont : ContinuousOn ψ (Ici 0)) (hh_cont : ContinuousOn h (Ioi 0))
    (hh_int : ∀ t : ℝ, 0 < t → IntegrableOn (fun s => ‖h s‖ * bgQ α lam s) (Ioc 0 t) volume) :
    ∃ R R' : ℝ → ℂ,
      (∀ t : ℝ, 0 < t → HasDerivAt R (R' t) t) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt R' ((((α ^ 2 - 1 / 4 : ℝ) : ℂ) / (t : ℂ) ^ 2 - lam ^ 2) * R t +
        ψ t * R t + h t) t) ∧
      (∀ t : ℝ, 0 < t →
        let P₀ := (C_k / ‖lam‖) * bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * Real.exp (|lam.im| * t)
        let P₁ := C_k * bracket (‖lam‖ * t) ^ (|α| - 1 / 2) * Real.exp (|lam.im| * t)
        let Φ := ∫ s in (0 : ℝ)..t, ‖h s‖ * bgQ α lam s
        let Ψ := ∫ s in (0 : ℝ)..t, ‖ψ s‖
        ‖R t‖ ≤ P₀ * Φ * Real.exp ((2 * C_k / ‖lam‖) * Ψ) ∧
        ‖R' t‖ ≤ P₁ * Φ * Real.exp ((2 * C_k / ‖lam‖) * Ψ)) := by
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  set u₁ := eBessel α lam
  let P₀ : ℝ → ℝ := fun t => (C_k / ‖lam‖) * bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * Real.exp (|lam.im| * t)
  let P₁ : ℝ → ℝ := fun t => C_k * bracket (‖lam‖ * t) ^ (|α| - 1 / 2) * Real.exp (|lam.im| * t)
  let Φ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ‖h s‖ * bgQ α lam s
  let Ψ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ‖ψ s‖
  set κ₀ : ℝ := 2 * C_k / ‖lam‖
  have hκ₀_nn : 0 ≤ κ₀ := by positivity
  -- Helper: on `(0, t₁]`, both `‖u₁ s‖` and `‖u₂ s‖` are bounded by a constant multiple of `bgQ α lam s`!
  have hu12_le_bgQ : ∀ t₁ : ℝ, 0 < t₁ → ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, 0 < s → s ≤ t₁ →
      ‖u₁ s‖ ≤ M * bgQ α lam s ∧ ‖u₂ s‖ ≤ M * bgQ α lam s := by
    intro t₁ ht₁
    set M := (‖deriv u₁ t₁‖ + ‖u₂' t₁‖) * P₀ t₁ + (‖u₁ t₁‖ + ‖u₂ t₁‖) * P₁ t₁
    have hP₀_nn : 0 ≤ P₀ t₁ := mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (bracket_nonneg _) _)) (le_of_lt (Real.exp_pos _))
    have hP₁_nn : 0 ≤ P₁ t₁ := mul_nonneg (mul_nonneg (le_of_lt hCk_pos) (Real.rpow_nonneg (bracket_nonneg _) _)) (le_of_lt (Real.exp_pos _))
    refine ⟨M, by positivity, fun s hs hst₁ => ?_⟩
    obtain ⟨hk0, hk1⟩ := hk_bd s t₁ hs hst₁
    have hW1 := hW t₁ ht₁
    have hu1_eq : u₁ s = u₁ t₁ * (u₁ s * u₂' t₁ - u₂ s * deriv u₁ t₁) -
        deriv u₁ t₁ * (u₁ s * u₂ t₁ - u₂ s * u₁ t₁) := by linear_combination u₁ s * hW1.symm
    have hu2_eq : u₂ s = u₂ t₁ * (u₁ s * u₂' t₁ - u₂ s * deriv u₁ t₁) -
        u₂' t₁ * (u₁ s * u₂ t₁ - u₂ s * u₁ t₁) := by linear_combination u₂ s * hW1.symm
    have hQ_nn : 0 ≤ bgQ α lam s := le_of_lt (bgQ_pos hlam hs)
    constructor
    · rw [hu1_eq]
      calc ‖u₁ t₁ * (u₁ s * u₂' t₁ - u₂ s * deriv u₁ t₁) - deriv u₁ t₁ * (u₁ s * u₂ t₁ - u₂ s * u₁ t₁)‖
          ≤ ‖u₁ t₁ * (u₁ s * u₂' t₁ - u₂ s * deriv u₁ t₁)‖ + ‖deriv u₁ t₁ * (u₁ s * u₂ t₁ - u₂ s * u₁ t₁)‖ :=
            norm_sub_le _ _
        _ = ‖u₁ t₁‖ * ‖u₁ s * u₂' t₁ - u₂ s * deriv u₁ t₁‖ + ‖deriv u₁ t₁‖ * ‖u₁ s * u₂ t₁ - u₂ s * u₁ t₁‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ ‖u₁ t₁‖ * (P₁ t₁ * bgQ α lam s) + ‖deriv u₁ t₁‖ * (P₀ t₁ * bgQ α lam s) := by gcongr
        _ ≤ M * bgQ α lam s := by
            have : ‖u₁ t₁‖ * P₁ t₁ + ‖deriv u₁ t₁‖ * P₀ t₁ ≤ M := by
              simp only [M]; nlinarith [norm_nonneg (u₂ t₁), norm_nonneg (u₂' t₁)]
            nlinarith
    · rw [hu2_eq]
      calc ‖u₂ t₁ * (u₁ s * u₂' t₁ - u₂ s * deriv u₁ t₁) - u₂' t₁ * (u₁ s * u₂ t₁ - u₂ s * u₁ t₁)‖
          ≤ ‖u₂ t₁ * (u₁ s * u₂' t₁ - u₂ s * deriv u₁ t₁)‖ + ‖u₂' t₁ * (u₁ s * u₂ t₁ - u₂ s * u₁ t₁)‖ :=
            norm_sub_le _ _
        _ = ‖u₂ t₁‖ * ‖u₁ s * u₂' t₁ - u₂ s * deriv u₁ t₁‖ + ‖u₂' t₁‖ * ‖u₁ s * u₂ t₁ - u₂ s * u₁ t₁‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ ‖u₂ t₁‖ * (P₁ t₁ * bgQ α lam s) + ‖u₂' t₁‖ * (P₀ t₁ * bgQ α lam s) := by gcongr
        _ ≤ M * bgQ α lam s := by
            have : ‖u₂ t₁‖ * P₁ t₁ + ‖u₂' t₁‖ * P₀ t₁ ≤ M := by
              simp only [M]; nlinarith [norm_nonneg (u₁ t₁), norm_nonneg (deriv u₁ t₁)]
            nlinarith
  -- Helper: `Φ` is nonneg and nondecreasing on `(0, ∞)`
  have hΦ_nn : ∀ t : ℝ, 0 < t → 0 ≤ Φ t := fun t ht => by
    simp only [Φ, intervalIntegral.integral_of_le (le_of_lt ht)]
    refine setIntegral_nonneg measurableSet_Ioc fun s hs =>
      mul_nonneg (norm_nonneg _) (le_of_lt (bgQ_pos hlam hs.1))
  have hΦ_mono : ∀ s t : ℝ, 0 < s → s ≤ t → Φ s ≤ Φ t := by
    intro s t hs hst
    have ht : 0 < t := lt_of_lt_of_le hs hst
    simp only [Φ, intervalIntegral.integral_of_le (le_of_lt hs), intervalIntegral.integral_of_le (le_of_lt ht)]
    refine setIntegral_mono_set (hh_int t ht)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
        mul_nonneg (norm_nonneg _) (le_of_lt (bgQ_pos hlam hx.1)))
      (Eventually.of_forall (Ioc_subset_Ioc_right hst))
  -- Helper: `∫ s in 0..t, κ₀ * ‖ψ s‖ * ((κ₀ * Ψ s)^n / n!) = (κ₀ * Ψ t)^(n+1) / (n+1)!`
  have hΨ_int_pow : ∀ (n : ℕ) (t : ℝ), 0 < t →
      ∫ s in (0 : ℝ)..t, κ₀ * ‖ψ s‖ * ((κ₀ * Ψ s) ^ n / (n.factorial : ℝ)) =
        (κ₀ * Ψ t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    intro n t ht
    have hψ_int : IntegrableOn (fun s => ‖ψ s‖) (Set.uIcc 0 t) volume := by
      rw [Set.uIcc_of_le (le_of_lt ht)]
      exact (continuous_norm.comp_continuousOn (hψ_cont.mono Icc_subset_Ici_self)).integrableOn_Icc
    have hΨ_cont : ContinuousOn Ψ (Icc 0 t) := by
      simpa [Ψ, Set.uIcc_of_le (le_of_lt ht)] using
        intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t) hψ_int
    have hΨ_d : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt Ψ ‖ψ s‖ s := by
      intro s hs
      have hint : IntervalIntegrable (fun x => ‖ψ x‖) volume 0 s :=
        (continuous_norm.comp_continuousOn (hψ_cont.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc (le_of_lt hs.1)
      have hsm : StronglyMeasurableAtFilter (fun x => ‖ψ x‖) (𝓝 s) volume :=
        (continuous_norm.comp_continuousOn (hψ_cont.mono Ioi_subset_Ici_self)).stronglyMeasurableAtFilter isOpen_Ioi s hs.1
      have hca : ContinuousAt (fun x => ‖ψ x‖) s :=
        (continuous_norm.comp_continuousOn hψ_cont).continuousAt (Ici_mem_nhds hs.1)
      exact intervalIntegral.integral_hasDerivAt_right hint hsm hca
    have hF_cont : ContinuousOn (fun s => (κ₀ * Ψ s) ^ (n + 1) / ((n + 1).factorial : ℝ)) (Icc 0 t) :=
      ((continuousOn_const.mul hΨ_cont).pow (n + 1)).div_const _
    have hF_d : ∀ s ∈ Ioo (0 : ℝ) t,
        HasDerivAt (fun x => (κ₀ * Ψ x) ^ (n + 1) / ((n + 1).factorial : ℝ))
          (κ₀ * ‖ψ s‖ * ((κ₀ * Ψ s) ^ n / (n.factorial : ℝ))) s := by
      intro s hs
      have h1 := ((hΨ_d s hs).const_mul κ₀).pow (n + 1)
      refine (h1.div_const ((n + 1).factorial : ℝ)).congr_deriv ?_
      rw [Nat.factorial_succ]; push_cast
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hn1, hfac]
    have hint_f : IntervalIntegrable (fun s => κ₀ * ‖ψ s‖ * ((κ₀ * Ψ s) ^ n / (n.factorial : ℝ))) volume 0 t :=
      ((continuousOn_const.mul (continuous_norm.comp_continuousOn (hψ_cont.mono Icc_subset_Ici_self))).mul
        (((continuousOn_const.mul hΨ_cont).pow n).div_const _)).intervalIntegrable_of_Icc (le_of_lt ht)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt ht) hF_cont hF_d hint_f
    rw [hftc]
    simp [Ψ, zero_pow (Nat.succ_ne_zero n)]
  -- Define Picard difference sequence `d : ℕ → ℝ → ℂ` on `(0, ∞)` (0 at `≤ 0`)
  let step : (ℝ → ℂ) → ℝ → ℂ := fun F t =>
    if 0 < t then ∫ s in (0 : ℝ)..t, (u₁ s * u₂ t - u₂ s * u₁ t) * F s else 0
  let step' : (ℝ → ℂ) → ℝ → ℂ := fun F t =>
    if 0 < t then ∫ s in (0 : ℝ)..t, (u₁ s * u₂' t - u₂ s * deriv u₁ t) * F s else 0
  let d : ℕ → ℝ → ℂ := Nat.rec (step h) (fun _ prev => step (fun s => ψ s * prev s))
  let d' : ℕ → ℝ → ℂ := fun n =>
    match n with
    | 0 => step' h
    | k + 1 => step' (fun s => ψ s * d k s)
  have hu₁_cont : ContinuousOn u₁ (Ioi 0) := fun t ht => (hasDerivAt_eBessel hα lam ht).continuousAt.continuousWithinAt
  have hu₂_cont : ContinuousOn u₂ (Ioi 0) := fun t ht => (hu₂_d1 t ht).continuousAt.continuousWithinAt
  -- Prove by induction on `n`: `d n` is continuous on `Ioi 0`, and satisfies the Picard factorial bounds!
  have hd_props : ∀ n : ℕ, ContinuousOn (d n) (Ioi 0) ∧
      ∀ t : ℝ, 0 < t →
        ‖d n t‖ ≤ P₀ t * Φ t * (κ₀ * Ψ t) ^ n / (n.factorial : ℝ) ∧
        ‖d' n t‖ ≤ P₁ t * Φ t * (κ₀ * Ψ t) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      have hbd : ∀ t : ℝ, 0 < t →
          ‖d 0 t‖ ≤ P₀ t * Φ t * (κ₀ * Ψ t) ^ 0 / ((0 : ℕ).factorial : ℝ) ∧
          ‖d' 0 t‖ ≤ P₁ t * Φ t * (κ₀ * Ψ t) ^ 0 / ((0 : ℕ).factorial : ℝ) := by
        intro t ht
        simp only [d, d', step, step', if_pos ht, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
        constructor
        · have hle : ‖∫ s in (0 : ℝ)..t, (u₁ s * u₂ t - u₂ s * u₁ t) * h s‖ ≤
              ∫ s in (0 : ℝ)..t, P₀ t * (‖h s‖ * bgQ α lam s) :=
            intervalIntegral.norm_integral_le_of_norm_le (le_of_lt ht)
              (ae_of_all _ fun s hs => by
                rw [norm_mul]
                exact (mul_le_mul_of_nonneg_right (hk_bd s t hs.1 hs.2).1 (norm_nonneg _)).trans_eq
                  (by dsimp only [P₀]; ring))
              (intervalIntegrable_of_Ioc (le_of_lt ht) ((hh_int t ht).const_mul (P₀ t)))
          simpa [Φ, intervalIntegral.integral_const_mul, if_pos ht] using hle
        · have hle : ‖∫ s in (0 : ℝ)..t, (u₁ s * u₂' t - u₂ s * deriv u₁ t) * h s‖ ≤
              ∫ s in (0 : ℝ)..t, P₁ t * (‖h s‖ * bgQ α lam s) :=
            intervalIntegral.norm_integral_le_of_norm_le (le_of_lt ht)
              (ae_of_all _ fun s hs => by
                rw [norm_mul]
                exact (mul_le_mul_of_nonneg_right (hk_bd s t hs.1 hs.2).2 (norm_nonneg _)).trans_eq
                  (by dsimp only [P₁]; ring))
              (intervalIntegrable_of_Ioc (le_of_lt ht) ((hh_int t ht).const_mul (P₁ t)))
          simpa [Φ, intervalIntegral.integral_const_mul, if_pos ht] using hle
      have hcont : ContinuousOn (d 0) (Ioi 0) := by
        intro t ht
        set t₁ := t + 1
        have ht₁ : 0 < t₁ := by linarith [mem_Ioi.mp ht]
        obtain ⟨M, hM_nn, hM⟩ := hu12_le_bgQ t₁ ht₁
        have hi1 : IntegrableOn (fun s => u₁ s * h s) (Ioc 0 t₁) volume := by
          refine ((hh_int t₁ ht₁).const_mul M).mono'
            ((hu₁_cont.mul hh_cont).mono Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
          rw [ae_restrict_iff' measurableSet_Ioc]
          exact ae_of_all _ fun s hs => by
            rw [norm_mul]
            exact (mul_le_mul_of_nonneg_right (hM s hs.1 hs.2).1 (norm_nonneg _)).trans (le_of_eq (by ring))
        have hi2 : IntegrableOn (fun s => u₂ s * h s) (Ioc 0 t₁) volume := by
          refine ((hh_int t₁ ht₁).const_mul M).mono'
            ((hu₂_cont.mul hh_cont).mono Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
          rw [ae_restrict_iff' measurableSet_Ioc]
          exact ae_of_all _ fun s hs => by
            rw [norm_mul]
            exact (mul_le_mul_of_nonneg_right (hM s hs.1 hs.2).2 (norm_nonneg _)).trans (le_of_eq (by ring))
        have hi1_u : IntegrableOn (fun s => u₁ s * h s) (Set.uIcc 0 t₁) volume := by
          rw [Set.uIcc_of_le (le_of_lt ht₁), integrableOn_Icc_iff_integrableOn_Ioc]; exact hi1
        have hi2_u : IntegrableOn (fun s => u₂ s * h s) (Set.uIcc 0 t₁) volume := by
          rw [Set.uIcc_of_le (le_of_lt ht₁), integrableOn_Icc_iff_integrableOn_Ioc]; exact hi2
        have hc1 := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t₁) hi1_u
        have hc2 := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t₁) hi2_u
        rw [Set.uIcc_of_le (le_of_lt ht₁)] at hc1 hc2
        have hcomb : ContinuousOn (fun x => u₂ x * (∫ s in (0 : ℝ)..x, u₁ s * h s) -
            u₁ x * (∫ s in (0 : ℝ)..x, u₂ s * h s)) (Ioo 0 t₁) :=
          ((hu₂_cont.mono Ioo_subset_Ioi_self).mul (hc1.mono Ioo_subset_Icc_self)).sub
            ((hu₁_cont.mono Ioo_subset_Ioi_self).mul (hc2.mono Ioo_subset_Icc_self))
        have hev : d 0 =ᶠ[𝓝 t] fun x => u₂ x * (∫ s in (0 : ℝ)..x, u₁ s * h s) -
            u₁ x * (∫ s in (0 : ℝ)..x, u₂ s * h s) := by
          filter_upwards [Ioo_mem_nhds (mem_Ioi.mp ht) (by linarith : t < t₁)] with x hx
          change (if 0 < x then ∫ s in (0 : ℝ)..x, (u₁ s * u₂ x - u₂ s * u₁ x) * h s else 0) = _
          rw [if_pos hx.1]
          have h1x : IntervalIntegrable (fun s => u₁ s * h s) volume 0 x :=
            intervalIntegrable_of_Ioc (le_of_lt hx.1) (hi1.mono_set (Ioc_subset_Ioc_right (le_of_lt hx.2)))
          have h2x : IntervalIntegrable (fun s => u₂ s * h s) volume 0 x :=
            intervalIntegrable_of_Ioc (le_of_lt hx.1) (hi2.mono_set (Ioc_subset_Ioc_right (le_of_lt hx.2)))
          have hsplit : ∀ s : ℝ, (u₁ s * u₂ x - u₂ s * u₁ x) * h s =
              u₂ x * (u₁ s * h s) - u₁ x * (u₂ s * h s) := fun s => by ring
          simp_rw [hsplit]
          rw [intervalIntegral.integral_sub (h1x.const_mul _) (h2x.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        exact ((hcomb.continuousAt (Ioo_mem_nhds (mem_Ioi.mp ht) (by linarith : t < t₁))).congr hev.symm).continuousWithinAt
      exact ⟨hcont, hbd⟩
    | succ n ih =>
      obtain ⟨ih_cont, ih_bd⟩ := ih
      have hdom : ∀ t : ℝ, 0 < t → ∀ s : ℝ, 0 < s → s ≤ t →
          ‖ψ s * d n s‖ * bgQ α lam s ≤ Φ t * (κ₀ * ‖ψ s‖ * ((κ₀ * Ψ s) ^ n / (n.factorial : ℝ))) := by
        intro t ht s hs hst
        have hdn := (ih_bd s hs).1
        have hPQ := bgP0_mul_bgQ_le (α := α) (le_of_lt hCk_pos) hlam hs
        have hΦs : Φ s ≤ Φ t := hΦ_mono s t hs hst
        have hΨ_nn : 0 ≤ (κ₀ * Ψ s) ^ n / (n.factorial : ℝ) := by
          have : 0 ≤ Ψ s := intervalIntegral.integral_nonneg (le_of_lt hs) fun x _ => norm_nonneg _
          positivity
        rw [norm_mul]
        calc ‖ψ s‖ * ‖d n s‖ * bgQ α lam s
            ≤ ‖ψ s‖ * (P₀ s * Φ s * (κ₀ * Ψ s) ^ n / (n.factorial : ℝ)) * bgQ α lam s := by
              have hQ_nn : 0 ≤ bgQ α lam s := le_of_lt (bgQ_pos hlam hs)
              gcongr
          _ = (P₀ s * bgQ α lam s) * Φ s * (‖ψ s‖ * ((κ₀ * Ψ s) ^ n / (n.factorial : ℝ))) := by ring
          _ ≤ κ₀ * Φ t * (‖ψ s‖ * ((κ₀ * Ψ s) ^ n / (n.factorial : ℝ))) := by
              have h3 : (P₀ s * bgQ α lam s) * Φ s ≤ κ₀ * Φ t :=
                mul_le_mul hPQ hΦs (hΦ_nn s hs) hκ₀_nn
              exact mul_le_mul_of_nonneg_right h3 (mul_nonneg (norm_nonneg _) hΨ_nn)
          _ = Φ t * (κ₀ * ‖ψ s‖ * ((κ₀ * Ψ s) ^ n / (n.factorial : ℝ))) := by ring
      have hdom_int : ∀ t : ℝ, 0 < t →
          IntervalIntegrable (fun s => Φ t * (κ₀ * ‖ψ s‖ * ((κ₀ * Ψ s) ^ n / (n.factorial : ℝ)))) volume 0 t := by
        intro t ht
        have hψ_int : IntegrableOn (fun s => ‖ψ s‖) (Set.uIcc 0 t) volume := by
          rw [Set.uIcc_of_le (le_of_lt ht)]
          exact (continuous_norm.comp_continuousOn (hψ_cont.mono Icc_subset_Ici_self)).integrableOn_Icc
        have hΨ_cont : ContinuousOn Ψ (Icc 0 t) := by
          simpa [Ψ, Set.uIcc_of_le (le_of_lt ht)] using
            intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t) hψ_int
        exact (continuousOn_const.mul ((continuousOn_const.mul (continuous_norm.comp_continuousOn (hψ_cont.mono Icc_subset_Ici_self))).mul
          (((continuousOn_const.mul hΨ_cont).pow n).div_const _))).intervalIntegrable_of_Icc (le_of_lt ht)
      have hbd : ∀ t : ℝ, 0 < t →
          ‖d (n + 1) t‖ ≤ P₀ t * Φ t * (κ₀ * Ψ t) ^ (n + 1) / ((n + 1).factorial : ℝ) ∧
          ‖d' (n + 1) t‖ ≤ P₁ t * Φ t * (κ₀ * Ψ t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        intro t ht
        have hd_eq : d (n + 1) t = ∫ s in (0 : ℝ)..t, (u₁ s * u₂ t - u₂ s * u₁ t) * (ψ s * d n s) := by
          change (if 0 < t then ∫ s in (0 : ℝ)..t, (u₁ s * u₂ t - u₂ s * u₁ t) * (ψ s * d n s) else 0) = _
          rw [if_pos ht]
        have hd'_eq : d' (n + 1) t = ∫ s in (0 : ℝ)..t, (u₁ s * u₂' t - u₂ s * deriv u₁ t) * (ψ s * d n s) := by
          simp only [d', step', if_pos ht]
        rw [hd_eq, hd'_eq]
        constructor
        · have hle : ‖∫ s in (0 : ℝ)..t, (u₁ s * u₂ t - u₂ s * u₁ t) * (ψ s * d n s)‖ ≤
              ∫ s in (0 : ℝ)..t, P₀ t * (Φ t * (κ₀ * ‖ψ s‖ * ((κ₀ * Ψ s) ^ n / (n.factorial : ℝ)))) :=
            intervalIntegral.norm_integral_le_of_norm_le (le_of_lt ht)
              (ae_of_all _ fun s hs => by
                rw [norm_mul]
                calc ‖u₁ s * u₂ t - u₂ s * u₁ t‖ * ‖ψ s * d n s‖
                    ≤ (P₀ t * bgQ α lam s) * ‖ψ s * d n s‖ :=
                      mul_le_mul_of_nonneg_right (hk_bd s t hs.1 hs.2).1 (norm_nonneg _)
                  _ = P₀ t * (‖ψ s * d n s‖ * bgQ α lam s) := by ring
                  _ ≤ P₀ t * (Φ t * (κ₀ * ‖ψ s‖ * ((κ₀ * Ψ s) ^ n / (n.factorial : ℝ)))) :=
                      mul_le_mul_of_nonneg_left (hdom t ht s hs.1 hs.2)
                        (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (bracket_nonneg _) _)) (le_of_lt (Real.exp_pos _))))
              ((hdom_int t ht).const_mul (P₀ t))
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hΨ_int_pow n t ht] at hle
          exact hle.trans_eq (by ring)
        · have hle : ‖∫ s in (0 : ℝ)..t, (u₁ s * u₂' t - u₂ s * deriv u₁ t) * (ψ s * d n s)‖ ≤
              ∫ s in (0 : ℝ)..t, P₁ t * (Φ t * (κ₀ * ‖ψ s‖ * ((κ₀ * Ψ s) ^ n / (n.factorial : ℝ)))) :=
            intervalIntegral.norm_integral_le_of_norm_le (le_of_lt ht)
              (ae_of_all _ fun s hs => by
                rw [norm_mul]
                calc ‖u₁ s * u₂' t - u₂ s * deriv u₁ t‖ * ‖ψ s * d n s‖
                    ≤ (P₁ t * bgQ α lam s) * ‖ψ s * d n s‖ :=
                      mul_le_mul_of_nonneg_right (hk_bd s t hs.1 hs.2).2 (norm_nonneg _)
                  _ = P₁ t * (‖ψ s * d n s‖ * bgQ α lam s) := by ring
                  _ ≤ P₁ t * (Φ t * (κ₀ * ‖ψ s‖ * ((κ₀ * Ψ s) ^ n / (n.factorial : ℝ)))) :=
                      mul_le_mul_of_nonneg_left (hdom t ht s hs.1 hs.2)
                        (mul_nonneg (mul_nonneg (le_of_lt hCk_pos) (Real.rpow_nonneg (bracket_nonneg _) _)) (le_of_lt (Real.exp_pos _))))
              ((hdom_int t ht).const_mul (P₁ t))
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hΨ_int_pow n t ht] at hle
          exact hle.trans_eq (by ring)
      have hcont : ContinuousOn (d (n + 1)) (Ioi 0) := by
        intro t ht
        set t₁ := t + 1
        have ht₁ : 0 < t₁ := by linarith [mem_Ioi.mp ht]
        obtain ⟨M, hM_nn, hM⟩ := hu12_le_bgQ t₁ ht₁
        have hdom_io : IntegrableOn (fun s => M * (Φ t₁ * (κ₀ * ‖ψ s‖ * ((κ₀ * Ψ s) ^ n / (n.factorial : ℝ))))) (Ioc 0 t₁) volume :=
          ((hdom_int t₁ ht₁).const_mul M).1
        have hi1 : IntegrableOn (fun s => u₁ s * (ψ s * d n s)) (Ioc 0 t₁) volume := by
          refine hdom_io.mono'
            ((hu₁_cont.mul ((hψ_cont.mono Ioi_subset_Ici_self).mul ih_cont)).mono Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
          rw [ae_restrict_iff' measurableSet_Ioc]
          exact ae_of_all _ fun s hs => by
            rw [norm_mul]
            calc ‖u₁ s‖ * ‖ψ s * d n s‖ ≤ (M * bgQ α lam s) * ‖ψ s * d n s‖ :=
                  mul_le_mul_of_nonneg_right (hM s hs.1 hs.2).1 (norm_nonneg _)
              _ = M * (‖ψ s * d n s‖ * bgQ α lam s) := by ring
              _ ≤ M * (Φ t₁ * (κ₀ * ‖ψ s‖ * ((κ₀ * Ψ s) ^ n / (n.factorial : ℝ)))) :=
                  mul_le_mul_of_nonneg_left (hdom t₁ ht₁ s hs.1 hs.2) hM_nn
        have hi2 : IntegrableOn (fun s => u₂ s * (ψ s * d n s)) (Ioc 0 t₁) volume := by
          refine hdom_io.mono'
            ((hu₂_cont.mul ((hψ_cont.mono Ioi_subset_Ici_self).mul ih_cont)).mono Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
          rw [ae_restrict_iff' measurableSet_Ioc]
          exact ae_of_all _ fun s hs => by
            rw [norm_mul]
            calc ‖u₂ s‖ * ‖ψ s * d n s‖ ≤ (M * bgQ α lam s) * ‖ψ s * d n s‖ :=
                  mul_le_mul_of_nonneg_right (hM s hs.1 hs.2).2 (norm_nonneg _)
              _ = M * (‖ψ s * d n s‖ * bgQ α lam s) := by ring
              _ ≤ M * (Φ t₁ * (κ₀ * ‖ψ s‖ * ((κ₀ * Ψ s) ^ n / (n.factorial : ℝ)))) :=
                  mul_le_mul_of_nonneg_left (hdom t₁ ht₁ s hs.1 hs.2) hM_nn
        have hi1_u : IntegrableOn (fun s => u₁ s * (ψ s * d n s)) (Set.uIcc 0 t₁) volume := by
          rw [Set.uIcc_of_le (le_of_lt ht₁), integrableOn_Icc_iff_integrableOn_Ioc]; exact hi1
        have hi2_u : IntegrableOn (fun s => u₂ s * (ψ s * d n s)) (Set.uIcc 0 t₁) volume := by
          rw [Set.uIcc_of_le (le_of_lt ht₁), integrableOn_Icc_iff_integrableOn_Ioc]; exact hi2
        have hc1 := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t₁) hi1_u
        have hc2 := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t₁) hi2_u
        rw [Set.uIcc_of_le (le_of_lt ht₁)] at hc1 hc2
        have hcomb : ContinuousOn (fun x => u₂ x * (∫ s in (0 : ℝ)..x, u₁ s * (ψ s * d n s)) -
            u₁ x * (∫ s in (0 : ℝ)..x, u₂ s * (ψ s * d n s))) (Ioo 0 t₁) :=
          ((hu₂_cont.mono Ioo_subset_Ioi_self).mul (hc1.mono Ioo_subset_Icc_self)).sub
            ((hu₁_cont.mono Ioo_subset_Ioi_self).mul (hc2.mono Ioo_subset_Icc_self))
        have hev : d (n + 1) =ᶠ[𝓝 t] fun x => u₂ x * (∫ s in (0 : ℝ)..x, u₁ s * (ψ s * d n s)) -
            u₁ x * (∫ s in (0 : ℝ)..x, u₂ s * (ψ s * d n s)) := by
          filter_upwards [Ioo_mem_nhds (mem_Ioi.mp ht) (by linarith : t < t₁)] with x hx
          change (if 0 < x then ∫ s in (0 : ℝ)..x, (u₁ s * u₂ x - u₂ s * u₁ x) * (ψ s * d n s) else 0) = _
          rw [if_pos hx.1]
          have h1x : IntervalIntegrable (fun s => u₁ s * (ψ s * d n s)) volume 0 x :=
            intervalIntegrable_of_Ioc (le_of_lt hx.1) (hi1.mono_set (Ioc_subset_Ioc_right (le_of_lt hx.2)))
          have h2x : IntervalIntegrable (fun s => u₂ s * (ψ s * d n s)) volume 0 x :=
            intervalIntegrable_of_Ioc (le_of_lt hx.1) (hi2.mono_set (Ioc_subset_Ioc_right (le_of_lt hx.2)))
          have hsplit : ∀ s : ℝ, (u₁ s * u₂ x - u₂ s * u₁ x) * (ψ s * d n s) =
              u₂ x * (u₁ s * (ψ s * d n s)) - u₁ x * (u₂ s * (ψ s * d n s)) := fun s => by ring
          simp_rw [hsplit]
          rw [intervalIntegral.integral_sub (h1x.const_mul _) (h2x.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        exact ((hcomb.continuousAt (Ioo_mem_nhds (mem_Ioi.mp ht) (by linarith : t < t₁))).congr hev.symm).continuousWithinAt
      exact ⟨hcont, hbd⟩
  -- Define `R t = ∑' n, d n t` and `R' t = ∑' n, d' n t`
  let R : ℝ → ℂ := fun t => ∑' n : ℕ, d n t
  let R' : ℝ → ℂ := fun t => ∑' n : ℕ, d' n t
  have hR_bd : ∀ t : ℝ, 0 < t →
      ‖R t‖ ≤ P₀ t * Φ t * Real.exp (κ₀ * Ψ t) ∧ ‖R' t‖ ≤ P₁ t * Φ t * Real.exp (κ₀ * Ψ t) := by
    intro t ht
    have hsum0 : Summable (fun n : ℕ => P₀ t * Φ t * (κ₀ * Ψ t) ^ n / (n.factorial : ℝ)) := by
      simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (κ₀ * Ψ t)).mul_left (P₀ t * Φ t)
    have hsum1 : Summable (fun n : ℕ => P₁ t * Φ t * (κ₀ * Ψ t) ^ n / (n.factorial : ℝ)) := by
      simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (κ₀ * Ψ t)).mul_left (P₁ t * Φ t)
    constructor
    · calc ‖R t‖ ≤ ∑' n : ℕ, ‖d n t‖ := norm_tsum_le_tsum_norm (Summable.of_norm_bounded hsum0 fun n => (hd_props n).2 t ht |>.1).norm
        _ ≤ ∑' n : ℕ, P₀ t * Φ t * (κ₀ * Ψ t) ^ n / (n.factorial : ℝ) :=
            (Summable.of_norm_bounded hsum0 fun n => (hd_props n).2 t ht |>.1).norm.tsum_le_tsum
              (fun n => (hd_props n).2 t ht |>.1) hsum0
        _ = P₀ t * Φ t * Real.exp (κ₀ * Ψ t) := by
            simp_rw [mul_div_assoc, tsum_mul_left]
            rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    · calc ‖R' t‖ ≤ ∑' n : ℕ, ‖d' n t‖ := norm_tsum_le_tsum_norm (Summable.of_norm_bounded hsum1 fun n => (hd_props n).2 t ht |>.2).norm
        _ ≤ ∑' n : ℕ, P₁ t * Φ t * (κ₀ * Ψ t) ^ n / (n.factorial : ℝ) :=
            (Summable.of_norm_bounded hsum1 fun n => (hd_props n).2 t ht |>.2).norm.tsum_le_tsum
              (fun n => (hd_props n).2 t ht |>.2) hsum1
        _ = P₁ t * Φ t * Real.exp (κ₀ * Ψ t) := by
            simp_rw [mul_div_assoc, tsum_mul_left]
            rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hR_cont : ContinuousOn R (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    set a := t / 2
    set b := t + 1
    have ha : 0 < a := half_pos ht0
    have hP₀_cont : ContinuousOn P₀ (Icc a b) := by
      have hbr_cont : ContinuousOn (fun x => bracket (‖lam‖ * x)) (Icc a b) :=
        ((continuous_abs.comp (continuous_const.mul continuous_id)).div
          (continuous_const.add (continuous_abs.comp (continuous_const.mul continuous_id)))
          fun _ => by dsimp; positivity).continuousOn
      exact (continuousOn_const.mul (hbr_cont.rpow_const fun x hx =>
        Or.inl (ne_of_gt (bracket_pos (ne_of_gt (mul_pos hlam_pos (lt_of_lt_of_le ha hx.1))))))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    obtain ⟨MP, hMP⟩ := isCompact_Icc.exists_bound_of_continuousOn hP₀_cont
    set M := max MP 0 * Φ b
    have hsum : Summable (fun n : ℕ => M * (κ₀ * Ψ b) ^ n / (n.factorial : ℝ)) := by
      simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (κ₀ * Ψ b)).mul_left M
    have hcR : ContinuousOn R (Icc a b) := by
      refine continuousOn_tsum (fun n => (hd_props n).1.mono (fun x hx => lt_of_lt_of_le ha hx.1)) hsum ?_
      intro n x hx
      have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
      have hP0x : P₀ x ≤ max MP 0 := by
        have := (hMP x hx).trans (le_max_left MP 0)
        rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (bracket_nonneg _) _)) (le_of_lt (Real.exp_pos _)))] at this
      have hΦx : Φ x ≤ Φ b := hΦ_mono x b hx0 hx.2
      have hΨx : Ψ x ≤ Ψ b := by
        simp only [Ψ, intervalIntegral.integral_of_le (le_of_lt hx0), intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ b)]
        exact setIntegral_mono_set
          ((continuous_norm.comp_continuousOn (hψ_cont.mono (Icc_subset_Ici_self : Icc 0 b ⊆ Ici 0))).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_of_all _ fun _ => norm_nonneg _) (Eventually.of_forall (Ioc_subset_Ioc_right hx.2))
      have hΨx_nn : 0 ≤ Ψ x := intervalIntegral.integral_nonneg (le_of_lt hx0) fun _ _ => norm_nonneg _
      have h1 : P₀ x * Φ x ≤ max MP 0 * Φ b :=
        mul_le_mul hP0x hΦx (hΦ_nn x hx0) (le_max_right _ _)
      have h2 : (κ₀ * Ψ x) ^ n ≤ (κ₀ * Ψ b) ^ n :=
        pow_le_pow_left₀ (mul_nonneg hκ₀_nn hΨx_nn) (mul_le_mul_of_nonneg_left hΨx hκ₀_nn) n
      have hnn1 : 0 ≤ P₀ x * Φ x :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (bracket_nonneg _) _)) (le_of_lt (Real.exp_pos _))) (hΦ_nn x hx0)
      have hnn2 : 0 ≤ (κ₀ * Ψ x) ^ n := pow_nonneg (mul_nonneg hκ₀_nn hΨx_nn) n
      calc ‖d n x‖ ≤ P₀ x * Φ x * (κ₀ * Ψ x) ^ n / (n.factorial : ℝ) := (hd_props n).2 x hx0 |>.1
        _ ≤ max MP 0 * Φ b * (κ₀ * Ψ b) ^ n / (n.factorial : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul h1 h2 hnn2 (mul_nonneg (le_max_right _ _) (hΦ_nn b (by linarith)))) (Nat.cast_nonneg _)
        _ = M * (κ₀ * Ψ b) ^ n / (n.factorial : ℝ) := rfl
    have hmem : Icc a b ∈ 𝓝 t := Icc_mem_nhds (by simp only [a]; linarith [half_lt_self ht0]) (by simp only [b]; linarith)
    exact (hcR.continuousAt hmem).continuousWithinAt
  -- Volterra integral identities for `R` and `R'` via dominated convergence on `(0, t]`
  have hR_volt : ∀ t : ℝ, 0 < t →
      R t = ∫ s in (0 : ℝ)..t, (u₁ s * u₂ t - u₂ s * u₁ t) * (ψ s * R s + h s) ∧
      R' t = ∫ s in (0 : ℝ)..t, (u₁ s * u₂' t - u₂ s * deriv u₁ t) * (ψ s * R s + h s) := by
    intro t ht
    let S : ℕ → ℝ → ℂ := fun N s => ∑ k ∈ Finset.range (N + 1), d k s
    have hdom_d : ∀ (k : ℕ) (s : ℝ), 0 < s → s ≤ t →
        ‖ψ s * d k s‖ * bgQ α lam s ≤ Φ t * (κ₀ * ‖ψ s‖ * ((κ₀ * Ψ t) ^ k / (k.factorial : ℝ))) := by
      intro k s hs hst
      have hdk := (hd_props k).2 s hs |>.1
      have hPQ := bgP0_mul_bgQ_le (α := α) (le_of_lt hCk_pos) hlam hs
      have hΦs : Φ s ≤ Φ t := hΦ_mono s t hs hst
      have hΨs : Ψ s ≤ Ψ t := by
        simp only [Ψ, intervalIntegral.integral_of_le (le_of_lt hs), intervalIntegral.integral_of_le (le_of_lt ht)]
        exact setIntegral_mono_set
          ((continuous_norm.comp_continuousOn (hψ_cont.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0))).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_of_all _ fun _ => norm_nonneg _) (Eventually.of_forall (Ioc_subset_Ioc_right hst))
      have hΨs_nn : 0 ≤ Ψ s := intervalIntegral.integral_nonneg (le_of_lt hs) fun _ _ => norm_nonneg _
      have hpow : (κ₀ * Ψ s) ^ k ≤ (κ₀ * Ψ t) ^ k :=
        pow_le_pow_left₀ (mul_nonneg hκ₀_nn hΨs_nn) (mul_le_mul_of_nonneg_left hΨs hκ₀_nn) k
      have hQ_nn : 0 ≤ bgQ α lam s := le_of_lt (bgQ_pos hlam hs)
      rw [norm_mul]
      calc ‖ψ s‖ * ‖d k s‖ * bgQ α lam s
          ≤ ‖ψ s‖ * (P₀ s * Φ s * (κ₀ * Ψ s) ^ k / (k.factorial : ℝ)) * bgQ α lam s := by gcongr
        _ = (P₀ s * bgQ α lam s) * Φ s * (‖ψ s‖ * ((κ₀ * Ψ s) ^ k / (k.factorial : ℝ))) := by ring
        _ ≤ κ₀ * Φ t * (‖ψ s‖ * ((κ₀ * Ψ t) ^ k / (k.factorial : ℝ))) := by
            have h1 : (P₀ s * bgQ α lam s) * Φ s ≤ κ₀ * Φ t := mul_le_mul hPQ hΦs (hΦ_nn s hs) hκ₀_nn
            have h2 : ‖ψ s‖ * ((κ₀ * Ψ s) ^ k / (k.factorial : ℝ)) ≤ ‖ψ s‖ * ((κ₀ * Ψ t) ^ k / (k.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)) (norm_nonneg _)
            exact mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) (div_nonneg (pow_nonneg (mul_nonneg hκ₀_nn hΨs_nn) k) (Nat.cast_nonneg _)))
              (mul_nonneg hκ₀_nn (hΦ_nn t ht))
        _ = Φ t * (κ₀ * ‖ψ s‖ * ((κ₀ * Ψ t) ^ k / (k.factorial : ℝ))) := by ring
    have hψ_int : IntegrableOn (fun s => ‖ψ s‖) (Ioc 0 t) volume :=
      ((continuous_norm.comp_continuousOn (hψ_cont.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0))).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hP₀t_nn : 0 ≤ P₀ t := mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (bracket_nonneg _) _)) (le_of_lt (Real.exp_pos _))
    have hP₁t_nn : 0 ≤ P₁ t := mul_nonneg (mul_nonneg (le_of_lt hCk_pos) (Real.rpow_nonneg (bracket_nonneg _) _)) (le_of_lt (Real.exp_pos _))
    -- Integrability of each term `k(t, s) * (ψ s * d k s)` and `k(t, s) * h s` on `(0, t]`
    have hk_int_h : IntervalIntegrable (fun s => (u₁ s * u₂ t - u₂ s * u₁ t) * h s) volume 0 t := by
      refine intervalIntegrable_of_Ioc (le_of_lt ht) (((hh_int t ht).const_mul (P₀ t)).mono'
        (((hu₁_cont.mul continuousOn_const).sub (hu₂_cont.mul continuousOn_const)).mul hh_cont |>.mono Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc) ?_)
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun s hs => by
        rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (hk_bd s t hs.1 hs.2).1 (norm_nonneg _)).trans (le_of_eq (by ring))
    have hk'_int_h : IntervalIntegrable (fun s => (u₁ s * u₂' t - u₂ s * deriv u₁ t) * h s) volume 0 t := by
      refine intervalIntegrable_of_Ioc (le_of_lt ht) (((hh_int t ht).const_mul (P₁ t)).mono'
        (((hu₁_cont.mul continuousOn_const).sub (hu₂_cont.mul continuousOn_const)).mul hh_cont |>.mono Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc) ?_)
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun s hs => by
        rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (hk_bd s t hs.1 hs.2).2 (norm_nonneg _)).trans (le_of_eq (by ring))
    have hk_int_d : ∀ k : ℕ, IntervalIntegrable (fun s => (u₁ s * u₂ t - u₂ s * u₁ t) * (ψ s * d k s)) volume 0 t := fun k => by
      have hmaj : IntegrableOn (fun s => (P₀ t * Φ t * κ₀ * ((κ₀ * Ψ t) ^ k / (k.factorial : ℝ))) * ‖ψ s‖) (Ioc 0 t) volume :=
        hψ_int.const_mul _
      refine intervalIntegrable_of_Ioc (le_of_lt ht) (hmaj.mono'
        ((((hu₁_cont.mul continuousOn_const).sub (hu₂_cont.mul continuousOn_const)).mul
          ((hψ_cont.mono Ioi_subset_Ici_self).mul (hd_props k).1)).mono Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc) ?_)
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun s hs => by
        rw [norm_mul]
        calc ‖u₁ s * u₂ t - u₂ s * u₁ t‖ * ‖ψ s * d k s‖
            ≤ P₀ t * (‖ψ s * d k s‖ * bgQ α lam s) :=
              (mul_le_mul_of_nonneg_right (hk_bd s t hs.1 hs.2).1 (norm_nonneg _)).trans (le_of_eq (by ring))
          _ ≤ P₀ t * (Φ t * (κ₀ * ‖ψ s‖ * ((κ₀ * Ψ t) ^ k / (k.factorial : ℝ)))) :=
              mul_le_mul_of_nonneg_left (hdom_d k s hs.1 hs.2) hP₀t_nn
          _ = _ := by ring
    have hk'_int_d : ∀ k : ℕ, IntervalIntegrable (fun s => (u₁ s * u₂' t - u₂ s * deriv u₁ t) * (ψ s * d k s)) volume 0 t := fun k => by
      have hmaj : IntegrableOn (fun s => (P₁ t * Φ t * κ₀ * ((κ₀ * Ψ t) ^ k / (k.factorial : ℝ))) * ‖ψ s‖) (Ioc 0 t) volume :=
        hψ_int.const_mul _
      refine intervalIntegrable_of_Ioc (le_of_lt ht) (hmaj.mono'
        ((((hu₁_cont.mul continuousOn_const).sub (hu₂_cont.mul continuousOn_const)).mul
          ((hψ_cont.mono Ioi_subset_Ici_self).mul (hd_props k).1)).mono Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc) ?_)
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun s hs => by
        rw [norm_mul]
        calc ‖u₁ s * u₂' t - u₂ s * deriv u₁ t‖ * ‖ψ s * d k s‖
            ≤ P₁ t * (‖ψ s * d k s‖ * bgQ α lam s) :=
              (mul_le_mul_of_nonneg_right (hk_bd s t hs.1 hs.2).2 (norm_nonneg _)).trans (le_of_eq (by ring))
          _ ≤ P₁ t * (Φ t * (κ₀ * ‖ψ s‖ * ((κ₀ * Ψ t) ^ k / (k.factorial : ℝ)))) :=
              mul_le_mul_of_nonneg_left (hdom_d k s hs.1 hs.2) hP₁t_nn
          _ = _ := by ring
    have hS_step : ∀ N : ℕ,
        S (N + 1) t = ∫ s in (0 : ℝ)..t, (u₁ s * u₂ t - u₂ s * u₁ t) * (ψ s * S N s + h s) ∧
        (∑ k ∈ Finset.range (N + 2), d' k t) =
          ∫ s in (0 : ℝ)..t, (u₁ s * u₂' t - u₂ s * deriv u₁ t) * (ψ s * S N s + h s) := by
      intro N
      constructor
      · have hsplit : S (N + 1) t = d 0 t + ∑ k ∈ Finset.range (N + 1), d (k + 1) t := by
          simp only [S]; rw [Finset.sum_range_succ']
          ring
        rw [hsplit]
        have h0 : d 0 t = ∫ s in (0 : ℝ)..t, (u₁ s * u₂ t - u₂ s * u₁ t) * h s := by
          change (if 0 < t then _ else 0) = _; rw [if_pos ht]
        have hsucc : ∀ k, d (k + 1) t = ∫ s in (0 : ℝ)..t, (u₁ s * u₂ t - u₂ s * u₁ t) * (ψ s * d k s) := fun k => by
          change (if 0 < t then _ else 0) = _; rw [if_pos ht]
        rw [h0]; simp_rw [hsucc]
        have hsum_int : IntervalIntegrable (fun s => ∑ k ∈ Finset.range (N + 1), (u₁ s * u₂ t - u₂ s * u₁ t) * (ψ s * d k s)) volume 0 t := by
          have h1 := IntervalIntegrable.sum (Finset.range (N + 1)) fun k _ => hk_int_d k
          exact h1.congr fun s _ => by simp only [Finset.sum_apply]
        rw [← intervalIntegral.integral_finsetSum (fun k _ => hk_int_d k),
          ← intervalIntegral.integral_add hk_int_h hsum_int]
        refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [S, mul_add, Finset.mul_sum]; ring
      · have hsplit : ∑ k ∈ Finset.range (N + 2), d' k t = d' 0 t + ∑ k ∈ Finset.range (N + 1), d' (k + 1) t := by
          rw [Finset.sum_range_succ']; ring
        rw [hsplit]
        have h0 : d' 0 t = ∫ s in (0 : ℝ)..t, (u₁ s * u₂' t - u₂ s * deriv u₁ t) * h s := by
          simp only [d', step', if_pos ht]
        have hsucc : ∀ k, d' (k + 1) t = ∫ s in (0 : ℝ)..t, (u₁ s * u₂' t - u₂ s * deriv u₁ t) * (ψ s * d k s) := fun k => by
          simp only [d', step', if_pos ht]
        rw [h0]; simp_rw [hsucc]
        have hsum_int : IntervalIntegrable (fun s => ∑ k ∈ Finset.range (N + 1), (u₁ s * u₂' t - u₂ s * deriv u₁ t) * (ψ s * d k s)) volume 0 t := by
          have h1 := IntervalIntegrable.sum (Finset.range (N + 1)) fun k _ => hk'_int_d k
          exact h1.congr fun s _ => by simp only [Finset.sum_apply]
        rw [← intervalIntegral.integral_finsetSum (fun k _ => hk'_int_d k),
          ← intervalIntegral.integral_add hk'_int_h hsum_int]
        refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [S, mul_add, Finset.mul_sum]; ring
    -- Dominated convergence as `N → ∞`
    have hS_norm_Q : ∀ (N : ℕ) (s : ℝ), 0 < s → s ≤ t →
        ‖ψ s * S N s + h s‖ * bgQ α lam s ≤
          (Φ t * κ₀ * Real.exp (κ₀ * Ψ t)) * ‖ψ s‖ + ‖h s‖ * bgQ α lam s := by
      intro N s hs hst
      have hQ_nn : 0 ≤ bgQ α lam s := le_of_lt (bgQ_pos hlam hs)
      have hsum_exp : Summable (fun k : ℕ => (κ₀ * Ψ t) ^ k / (k.factorial : ℝ)) :=
        Real.summable_pow_div_factorial (κ₀ * Ψ t)
      have hΨt_nn : 0 ≤ Ψ t := intervalIntegral.integral_nonneg (le_of_lt ht) fun _ _ => norm_nonneg _
      have h1 : ‖ψ s * S N s‖ * bgQ α lam s ≤ (Φ t * κ₀ * Real.exp (κ₀ * Ψ t)) * ‖ψ s‖ := by
        simp only [S, Finset.mul_sum]
        calc ‖∑ k ∈ Finset.range (N + 1), ψ s * d k s‖ * bgQ α lam s
            ≤ (∑ k ∈ Finset.range (N + 1), ‖ψ s * d k s‖) * bgQ α lam s :=
              mul_le_mul_of_nonneg_right (norm_sum_le _ _) hQ_nn
          _ = ∑ k ∈ Finset.range (N + 1), ‖ψ s * d k s‖ * bgQ α lam s := Finset.sum_mul _ _ _
          _ ≤ ∑ k ∈ Finset.range (N + 1), Φ t * (κ₀ * ‖ψ s‖ * ((κ₀ * Ψ t) ^ k / (k.factorial : ℝ))) :=
              Finset.sum_le_sum fun k _ => hdom_d k s hs hst
          _ = (Φ t * κ₀ * ‖ψ s‖) * ∑ k ∈ Finset.range (N + 1), (κ₀ * Ψ t) ^ k / (k.factorial : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          _ ≤ (Φ t * κ₀ * ‖ψ s‖) * Real.exp (κ₀ * Ψ t) := by
              have hle : ∑ k ∈ Finset.range (N + 1), (κ₀ * Ψ t) ^ k / (k.factorial : ℝ) ≤ Real.exp (κ₀ * Ψ t) := by
                rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
                exact hsum_exp.sum_le_tsum (Finset.range (N + 1)) fun k _ =>
                  div_nonneg (pow_nonneg (mul_nonneg hκ₀_nn hΨt_nn) k) (Nat.cast_nonneg _)
              exact mul_le_mul_of_nonneg_left hle (mul_nonneg (mul_nonneg (hΦ_nn t ht) hκ₀_nn) (norm_nonneg _))
          _ = (Φ t * κ₀ * Real.exp (κ₀ * Ψ t)) * ‖ψ s‖ := by ring
      calc ‖ψ s * S N s + h s‖ * bgQ α lam s
          ≤ (‖ψ s * S N s‖ + ‖h s‖) * bgQ α lam s := mul_le_mul_of_nonneg_right (norm_add_le _ _) hQ_nn
        _ = ‖ψ s * S N s‖ * bgQ α lam s + ‖h s‖ * bgQ α lam s := add_mul _ _ _
        _ ≤ (Φ t * κ₀ * Real.exp (κ₀ * Ψ t)) * ‖ψ s‖ + ‖h s‖ * bgQ α lam s := by gcongr
    have hsum_d_s : ∀ s : ℝ, 0 < s → Summable (fun k => d k s) := fun s hs =>
      Summable.of_norm_bounded (by simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (κ₀ * Ψ s)).mul_left (P₀ s * Φ s))
        fun k => (hd_props k).2 s hs |>.1
    have hsum_d'_t : Summable (fun k => d' k t) :=
      Summable.of_norm_bounded (by simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (κ₀ * Ψ t)).mul_left (P₁ t * Φ t))
        fun k => (hd_props k).2 t ht |>.2
    have hlim_S : ∀ s : ℝ, 0 < s → Tendsto (fun N => S N s) atTop (𝓝 (R s)) := fun s hs =>
      ((hsum_d_s s hs).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have hbound_int : IntervalIntegrable (fun s => (Φ t * κ₀ * Real.exp (κ₀ * Ψ t)) * ‖ψ s‖ + ‖h s‖ * bgQ α lam s) volume 0 t :=
      intervalIntegrable_of_Ioc (le_of_lt ht) ((hψ_int.const_mul _).add (hh_int t ht))
    constructor
    · have htend_l : Tendsto (fun N => S (N + 1) t) atTop (𝓝 (R t)) :=
        ((hsum_d_s t ht).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 2)
      have htend_r : Tendsto (fun N => ∫ s in (0 : ℝ)..t, (u₁ s * u₂ t - u₂ s * u₁ t) * (ψ s * S N s + h s))
          atTop (𝓝 (∫ s in (0 : ℝ)..t, (u₁ s * u₂ t - u₂ s * u₁ t) * (ψ s * R s + h s))) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun s => P₀ t * ((Φ t * κ₀ * Real.exp (κ₀ * Ψ t)) * ‖ψ s‖ + ‖h s‖ * bgQ α lam s))
          ?_ ?_ (hbound_int.const_mul (P₀ t)) ?_
        · exact Eventually.of_forall fun N =>
            ((((hu₁_cont.mul continuousOn_const).sub (hu₂_cont.mul continuousOn_const)).mul
              (((hψ_cont.mono Ioi_subset_Ici_self).mul (continuousOn_finset_sum _ fun k _ => (hd_props k).1)).add hh_cont)).mono
              (by rw [Set.uIoc_of_le (le_of_lt ht)]; exact Ioc_subset_Ioi_self)).aestronglyMeasurable measurableSet_uIoc
        · refine Eventually.of_forall fun N => ae_of_all _ fun s hs => ?_
          rw [Set.uIoc_of_le (le_of_lt ht)] at hs
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (hk_bd s t hs.1 hs.2).1 (norm_nonneg _)).trans
            ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (hS_norm_Q N s hs.1 hs.2) hP₀t_nn))
        · refine ae_of_all _ fun s hs => ?_
          rw [Set.uIoc_of_le (le_of_lt ht)] at hs
          exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul (hlim_S s hs.1)).add tendsto_const_nhds)
      exact tendsto_nhds_unique htend_l (htend_r.congr fun N => (hS_step N).1.symm)
    · have htend_l : Tendsto (fun N => ∑ k ∈ Finset.range (N + 2), d' k t) atTop (𝓝 (R' t)) :=
        (hsum_d'_t.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 2)
      have htend_r : Tendsto (fun N => ∫ s in (0 : ℝ)..t, (u₁ s * u₂' t - u₂ s * deriv u₁ t) * (ψ s * S N s + h s))
          atTop (𝓝 (∫ s in (0 : ℝ)..t, (u₁ s * u₂' t - u₂ s * deriv u₁ t) * (ψ s * R s + h s))) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun s => P₁ t * ((Φ t * κ₀ * Real.exp (κ₀ * Ψ t)) * ‖ψ s‖ + ‖h s‖ * bgQ α lam s))
          ?_ ?_ (hbound_int.const_mul (P₁ t)) ?_
        · exact Eventually.of_forall fun N =>
            ((((hu₁_cont.mul continuousOn_const).sub (hu₂_cont.mul continuousOn_const)).mul
              (((hψ_cont.mono Ioi_subset_Ici_self).mul (continuousOn_finset_sum _ fun k _ => (hd_props k).1)).add hh_cont)).mono
              (by rw [Set.uIoc_of_le (le_of_lt ht)]; exact Ioc_subset_Ioi_self)).aestronglyMeasurable measurableSet_uIoc
        · refine Eventually.of_forall fun N => ae_of_all _ fun s hs => ?_
          rw [Set.uIoc_of_le (le_of_lt ht)] at hs
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (hk_bd s t hs.1 hs.2).2 (norm_nonneg _)).trans
            ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (hS_norm_Q N s hs.1 hs.2) hP₁t_nn))
        · refine ae_of_all _ fun s hs => ?_
          rw [Set.uIoc_of_le (le_of_lt ht)] at hs
          exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul (hlim_S s hs.1)).add tendsto_const_nhds)
      exact tendsto_nhds_unique htend_l (htend_r.congr fun N => (hS_step N).2.symm)
  -- Helper: integrability of `u₁ * F` and `u₂ * F` on `(0, t₁]` where `F = ψ * R + h`
  let F : ℝ → ℂ := fun s => ψ s * R s + h s
  have hF_cont : ContinuousOn F (Ioi 0) := ((hψ_cont.mono Ioi_subset_Ici_self).mul hR_cont).add hh_cont
  have hF_int_u12 : ∀ t₁ : ℝ, 0 < t₁ →
      IntegrableOn (fun s => u₁ s * F s) (Ioc 0 t₁) volume ∧
      IntegrableOn (fun s => u₂ s * F s) (Ioc 0 t₁) volume := by
    intro t₁ ht₁
    obtain ⟨M, hM_nn, hM⟩ := hu12_le_bgQ t₁ ht₁
    have hF_int_Q : IntegrableOn (fun s => ‖F s‖ * bgQ α lam s) (Ioc 0 t₁) volume := by
      have h1 : IntegrableOn (fun s => κ₀ * Φ t₁ * Real.exp (κ₀ * Ψ t₁) * ‖ψ s‖ + ‖h s‖ * bgQ α lam s) (Ioc 0 t₁) volume :=
        ((continuousOn_const.mul (continuous_norm.comp_continuousOn (hψ_cont.mono (Icc_subset_Ici_self : Icc 0 t₁ ⊆ Ici 0)))).integrableOn_Icc.mono_set Ioc_subset_Icc_self).add
          (hh_int t₁ ht₁)
      refine h1.mono' (((continuous_norm.comp_continuousOn hF_cont).mul (continuousOn_bgQ hlam)).mono
        Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun s hs => ?_
      have hQ_nn : 0 ≤ bgQ α lam s := le_of_lt (bgQ_pos hlam hs.1)
      have hPQ := bgP0_mul_bgQ_le (α := α) (le_of_lt hCk_pos) hlam hs.1
      have hRs := (hR_bd s hs.1).1
      have hΦs : Φ s ≤ Φ t₁ := hΦ_mono s t₁ hs.1 hs.2
      have hΨs : Ψ s ≤ Ψ t₁ := by
        simp only [Ψ, intervalIntegral.integral_of_le (le_of_lt hs.1), intervalIntegral.integral_of_le (le_of_lt ht₁)]
        exact setIntegral_mono_set
          ((continuous_norm.comp_continuousOn (hψ_cont.mono (Icc_subset_Ici_self : Icc 0 t₁ ⊆ Ici 0))).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_of_all _ fun _ => norm_nonneg _) (Eventually.of_forall (Ioc_subset_Ioc_right hs.2))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) hQ_nn)]
      dsimp only [F]
      calc ‖ψ s * R s + h s‖ * bgQ α lam s
          ≤ (‖ψ s‖ * ‖R s‖ + ‖h s‖) * bgQ α lam s := by
            gcongr; exact (norm_add_le _ _).trans (by rw [norm_mul])
        _ = (‖R s‖ * bgQ α lam s) * ‖ψ s‖ + ‖h s‖ * bgQ α lam s := by ring
        _ ≤ (κ₀ * Φ t₁ * Real.exp (κ₀ * Ψ t₁)) * ‖ψ s‖ + ‖h s‖ * bgQ α lam s := by
            have hR_Q : ‖R s‖ * bgQ α lam s ≤ κ₀ * Φ t₁ * Real.exp (κ₀ * Ψ t₁) := by
              calc ‖R s‖ * bgQ α lam s
                  ≤ (P₀ s * Φ s * Real.exp (κ₀ * Ψ s)) * bgQ α lam s := by gcongr
                _ = (P₀ s * bgQ α lam s) * Φ s * Real.exp (κ₀ * Ψ s) := by ring
                _ ≤ κ₀ * Φ t₁ * Real.exp (κ₀ * Ψ t₁) := by
                    have h1' : (P₀ s * bgQ α lam s) * Φ s ≤ κ₀ * Φ t₁ :=
                      mul_le_mul hPQ hΦs (hΦ_nn s hs.1) hκ₀_nn
                    exact mul_le_mul h1' (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hΨs hκ₀_nn))
                      (le_of_lt (Real.exp_pos _)) (mul_nonneg hκ₀_nn (hΦ_nn t₁ ht₁))
            gcongr
    constructor
    · refine (hF_int_Q.const_mul M).mono'
        ((hu₁_cont.mul hF_cont).mono Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun s hs => by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hM s hs.1 hs.2).1 (norm_nonneg _)).trans (le_of_eq (by ring))
    · refine (hF_int_Q.const_mul M).mono'
        ((hu₂_cont.mul hF_cont).mono Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun s hs => by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hM s hs.1 hs.2).2 (norm_nonneg _)).trans (le_of_eq (by ring))
  -- Differentiate `R` and `R'` on `(0, ∞)` using the separable representation!
  refine ⟨R, R', ?_, ?_, hR_bd⟩
  · intro t ht
    set t₁ := t + 1
    have ht₁ : 0 < t₁ := by linarith
    obtain ⟨hi1, hi2⟩ := hF_int_u12 t₁ ht₁
    have hI1_d : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, u₁ s * F s) (u₁ t * F t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (intervalIntegrable_of_Ioc (le_of_lt ht) (hi1.mono_set (Ioc_subset_Ioc_right (by linarith))))
        ((hu₁_cont.mul hF_cont).stronglyMeasurableAtFilter isOpen_Ioi t ht)
        ((hu₁_cont.mul hF_cont).continuousAt (Ioi_mem_nhds ht))
    have hI2_d : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, u₂ s * F s) (u₂ t * F t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (intervalIntegrable_of_Ioc (le_of_lt ht) (hi2.mono_set (Ioc_subset_Ioc_right (by linarith))))
        ((hu₂_cont.mul hF_cont).stronglyMeasurableAtFilter isOpen_Ioi t ht)
        ((hu₂_cont.mul hF_cont).continuousAt (Ioi_mem_nhds ht))
    have hcomb := ((hu₂_d1 t ht).mul hI1_d).sub (((hasDerivAt_eBessel hα lam ht).differentiableAt.hasDerivAt).mul hI2_d)
    have hev : R =ᶠ[𝓝 t] fun x => u₂ x * (∫ s in (0 : ℝ)..x, u₁ s * F s) - u₁ x * (∫ s in (0 : ℝ)..x, u₂ s * F s) := by
      filter_upwards [Ioo_mem_nhds ht (by linarith : t < t₁)] with x hx
      rw [(hR_volt x hx.1).1]
      have h1x := intervalIntegrable_of_Ioc (le_of_lt hx.1) (hi1.mono_set (Ioc_subset_Ioc_right (le_of_lt hx.2)))
      have h2x := intervalIntegrable_of_Ioc (le_of_lt hx.1) (hi2.mono_set (Ioc_subset_Ioc_right (le_of_lt hx.2)))
      have hsplit : ∀ s : ℝ, (u₁ s * u₂ x - u₂ s * u₁ x) * F s = u₂ x * (u₁ s * F s) - u₁ x * (u₂ s * F s) :=
        fun s => by ring
      change (∫ s in (0 : ℝ)..x, (u₁ s * u₂ x - u₂ s * u₁ x) * F s) = _
      simp_rw [hsplit]
      rw [intervalIntegral.integral_sub (h1x.const_mul _) (h2x.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    refine (hcomb.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [(hR_volt t ht).2]
    have h1t := intervalIntegrable_of_Ioc (le_of_lt ht) (hi1.mono_set (Ioc_subset_Ioc_right (by linarith)))
    have h2t := intervalIntegrable_of_Ioc (le_of_lt ht) (hi2.mono_set (Ioc_subset_Ioc_right (by linarith)))
    have hsplit : ∀ s : ℝ, (u₁ s * u₂' t - u₂ s * deriv u₁ t) * F s =
        u₂' t * (u₁ s * F s) - deriv u₁ t * (u₂ s * F s) := fun s => by ring
    change _ = ∫ s in (0 : ℝ)..t, (u₁ s * u₂' t - u₂ s * deriv u₁ t) * F s
    simp_rw [hsplit]
    rw [intervalIntegral.integral_sub (h1t.const_mul _) (h2t.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  · intro t ht
    set t₁ := t + 1
    have ht₁ : 0 < t₁ := by linarith
    obtain ⟨hi1, hi2⟩ := hF_int_u12 t₁ ht₁
    have hI1_d : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, u₁ s * F s) (u₁ t * F t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (intervalIntegrable_of_Ioc (le_of_lt ht) (hi1.mono_set (Ioc_subset_Ioc_right (by linarith))))
        ((hu₁_cont.mul hF_cont).stronglyMeasurableAtFilter isOpen_Ioi t ht)
        ((hu₁_cont.mul hF_cont).continuousAt (Ioi_mem_nhds ht))
    have hI2_d : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, u₂ s * F s) (u₂ t * F t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (intervalIntegrable_of_Ioc (le_of_lt ht) (hi2.mono_set (Ioc_subset_Ioc_right (by linarith))))
        ((hu₂_cont.mul hF_cont).stronglyMeasurableAtFilter isOpen_Ioi t ht)
        ((hu₂_cont.mul hF_cont).continuousAt (Ioi_mem_nhds ht))
    have hcomb := ((hu₂_d2 t ht).mul hI1_d).sub ((hasDerivAt_deriv_eBessel hα lam ht).mul hI2_d)
    have hev : R' =ᶠ[𝓝 t] fun x => u₂' x * (∫ s in (0 : ℝ)..x, u₁ s * F s) - deriv u₁ x * (∫ s in (0 : ℝ)..x, u₂ s * F s) := by
      filter_upwards [Ioo_mem_nhds ht (by linarith : t < t₁)] with x hx
      rw [(hR_volt x hx.1).2]
      have h1x := intervalIntegrable_of_Ioc (le_of_lt hx.1) (hi1.mono_set (Ioc_subset_Ioc_right (le_of_lt hx.2)))
      have h2x := intervalIntegrable_of_Ioc (le_of_lt hx.1) (hi2.mono_set (Ioc_subset_Ioc_right (le_of_lt hx.2)))
      have hsplit : ∀ s : ℝ, (u₁ s * u₂' x - u₂ s * deriv u₁ x) * F s = u₂' x * (u₁ s * F s) - deriv u₁ x * (u₂ s * F s) :=
        fun s => by ring
      change (∫ s in (0 : ℝ)..x, (u₁ s * u₂' x - u₂ s * deriv u₁ x) * F s) = _
      simp_rw [hsplit]
      rw [intervalIntegral.integral_sub (h1x.const_mul _) (h2x.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    refine (hcomb.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [(hR_volt t ht).1]
    have h1t := intervalIntegrable_of_Ioc (le_of_lt ht) (hi1.mono_set (Ioc_subset_Ioc_right (by linarith)))
    have h2t := intervalIntegrable_of_Ioc (le_of_lt ht) (hi2.mono_set (Ioc_subset_Ioc_right (by linarith)))
    have hsplit : ∀ s : ℝ, (u₁ s * u₂ t - u₂ s * u₁ t) * F s =
        u₂ t * (u₁ s * F s) - u₁ t * (u₂ s * F s) := fun s => by ring
    have hRt : (∫ s in (0 : ℝ)..t, (u₁ s * u₂ t - u₂ s * u₁ t) * (ψ s * R s + h s)) =
        u₂ t * (∫ s in (0 : ℝ)..t, u₁ s * F s) - u₁ t * (∫ s in (0 : ℝ)..t, u₂ s * F s) := by
      change (∫ s in (0 : ℝ)..t, (u₁ s * u₂ t - u₂ s * u₁ t) * F s) = _
      simp_rw [hsplit]
      rw [intervalIntegral.integral_sub (h1t.const_mul _) (h2t.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hRt]
    have hWt : u₁ t * u₂' t - deriv u₁ t * u₂ t = 1 := hW t ht
    have hFt : F t = ψ t * (u₂ t * (∫ s in (0 : ℝ)..t, u₁ s * F s) - u₁ t * (∫ s in (0 : ℝ)..t, u₂ s * F s)) + h t := by
      dsimp only [F]; rw [(hR_volt t ht).1, hRt]
    linear_combination F t * hWt + hFt

/-! ### Section 6b: Forcing integral bounds and existence of the remainder `R_M` -/

lemma rpow_one_add_le_one_add_rpow {q x : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx : 0 ≤ x) :
    (1 + x) ^ q ≤ 1 + x ^ q := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp; exact Real.rpow_nonneg le_rfl q
  have h1x : 0 < 1 + x := by linarith
  have ha0 : 0 ≤ 1 / (1 + x) := by positivity
  have ha1 : 1 / (1 + x) ≤ 1 := by rw [div_le_one h1x]; linarith
  have hb0 : 0 ≤ x / (1 + x) := by positivity
  have hb1 : x / (1 + x) ≤ 1 := by rw [div_le_one h1x]; linarith
  have ha : 1 / (1 + x) ≤ (1 / (1 + x)) ^ q := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < 1 / (1 + x)) ha1 hq1
  have hb : x / (1 + x) ≤ (x / (1 + x)) ^ q := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < x / (1 + x)) hb1 hq1
  have hsum : 1 ≤ (1 / (1 + x)) ^ q + (x / (1 + x)) ^ q := by
    have : 1 / (1 + x) + x / (1 + x) = 1 := by field_simp [ne_of_gt h1x]
    linarith
  rw [Real.div_rpow zero_le_one (le_of_lt h1x), Real.one_rpow,
    Real.div_rpow (le_of_lt hx_pos) (le_of_lt h1x), ← add_div,
    le_div_iff₀ (Real.rpow_pos_of_pos h1x q), one_mul] at hsum
  exact hsum

lemma bracket_rpow_le_rpow_add_one {p x : ℝ} (hp1 : -1 < p) (hp0 : p < 0) (hx : 0 < x) :
    bracket x ^ p ≤ x ^ p + 1 := by
  have h1x : 0 < 1 + x := by linarith
  have hbr : bracket x = x / (1 + x) := by simp [bracket, abs_of_pos hx]
  rw [hbr, Real.div_rpow (le_of_lt hx) (le_of_lt h1x), div_eq_mul_inv, ← Real.rpow_neg (le_of_lt h1x)]
  have h1 := rpow_one_add_le_one_add_rpow (q := -p) (by linarith) (by linarith) (le_of_lt hx)
  calc x ^ p * (1 + x) ^ (-p)
      ≤ x ^ p * (1 + x ^ (-p)) := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (le_of_lt hx) p)
    _ = x ^ p + x ^ p * x ^ (-p) := by ring
    _ = x ^ p + 1 := by rw [← Real.rpow_add hx]; simp

lemma pow_mul_log_two_div_le (M : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    x ^ (M + 1) * Real.log (2 / x) ≤ 3 * (y ^ (M + 1) * Real.log (2 / y)) := by
  have hy_pos : 0 < y := lt_of_lt_of_le hx hxy
  have hlog_split : Real.log (2 / x) = Real.log (2 / y) + Real.log (y / x) := by
    have : 2 / x = (2 / y) * (y / x) := by field_simp [ne_of_gt hx, ne_of_gt hy_pos]
    rw [this, Real.log_mul (by positivity) (by positivity)]
  have hlog_yx : Real.log (y / x) ≤ y / x :=
    (Real.log_le_sub_one_of_pos (div_pos hy_pos hx)).trans (by linarith)
  have hlog_y : (1 / 2 : ℝ) ≤ Real.log (2 / y) := by
    have h2 : (2 : ℝ) ≤ 2 / y := by rw [le_div_iff₀ hy_pos]; linarith
    have h2l : Real.log 2 ≤ Real.log (2 / y) := Real.log_le_log two_pos h2
    linarith [Real.log_two_gt_d9]
  have h1 : x ^ (M + 1) * Real.log (2 / y) ≤ y ^ (M + 1) * Real.log (2 / y) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hx) hxy _) (by linarith)
  have h2 : x ^ (M + 1) * Real.log (y / x) ≤ y ^ (M + 1) := by
    calc x ^ (M + 1) * Real.log (y / x)
        ≤ x ^ (M + 1) * (y / x) := mul_le_mul_of_nonneg_left hlog_yx (pow_nonneg (le_of_lt hx) _)
      _ = x ^ M * y := by rw [pow_succ]; field_simp [ne_of_gt hx]
      _ ≤ y ^ M * y := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hx) hxy M) (le_of_lt hy_pos)
      _ = y ^ (M + 1) := by rw [pow_succ]
  rw [hlog_split, mul_add]
  have h3 : y ^ (M + 1) ≤ 2 * (y ^ (M + 1) * Real.log (2 / y)) := by
    have : (1 : ℝ) ≤ 2 * Real.log (2 / y) := by linarith
    calc y ^ (M + 1) = y ^ (M + 1) * 1 := (mul_one _).symm
      _ ≤ y ^ (M + 1) * (2 * Real.log (2 / y)) := mul_le_mul_of_nonneg_left this (pow_nonneg (le_of_lt hy_pos) _)
      _ = 2 * (y ^ (M + 1) * Real.log (2 / y)) := by ring
  linarith

lemma integral_fM_le (M : ℕ) {t : ℝ} (ht : 0 < t) :
    let fM : ℝ → ℝ := fun s => if s ≤ 1 then s ^ M else 1 / s ^ 2
    IntervalIntegrable fM volume 0 t ∧
    ∫ s in (0 : ℝ)..t, fM s ≤ 2 ^ (M + 2) * bracket t ^ (M + 1) := by
  intro fM
  have hbt : bracket t = t / (1 + t) := by simp [bracket, abs_of_pos ht]
  by_cases ht1 : t ≤ 1
  · have hcongr : EqOn fM (fun s => s ^ M) (Set.uIcc 0 t) := fun s hs => by
      rw [Set.uIcc_of_le (le_of_lt ht)] at hs
      simp [fM, hs.2.trans ht1]
    have hint_p : IntervalIntegrable (fun s : ℝ => s ^ M) volume 0 t :=
      (continuous_pow M).intervalIntegrable 0 t
    have hint : IntervalIntegrable fM volume 0 t :=
      hint_p.congr fun s hs => (hcongr (Set.uIoc_subset_uIcc hs)).symm
    refine ⟨hint, ?_⟩
    rw [intervalIntegral.integral_congr hcongr, integral_pow, zero_pow (Nat.succ_ne_zero M), sub_zero]
    have ht_le : t ≤ 2 * bracket t := by
      rw [hbt, mul_div_assoc', le_div_iff₀ (by linarith : (0 : ℝ) < 1 + t)]; nlinarith
    calc t ^ (M + 1) / ((M : ℝ) + 1)
        ≤ t ^ (M + 1) := div_le_self (pow_nonneg (le_of_lt ht) _) (by linarith [Nat.cast_nonneg (α := ℝ) M])
      _ ≤ (2 * bracket t) ^ (M + 1) := pow_le_pow_left₀ (le_of_lt ht) ht_le _
      _ = 2 ^ (M + 1) * bracket t ^ (M + 1) := mul_pow _ _ _
      _ ≤ 2 ^ (M + 2) * bracket t ^ (M + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega))
            (pow_nonneg (bracket_nonneg t) _)
  · push Not at ht1
    have hcongr1 : EqOn fM (fun s => s ^ M) (Set.uIcc 0 1) := fun s hs => by
      rw [Set.uIcc_of_le zero_le_one] at hs; simp [fM, hs.2]
    have hcongr2 : ∀ s ∈ Set.uIoc (1 : ℝ) t, fM s = 1 / s ^ 2 := fun s hs => by
      rw [Set.uIoc_of_le (le_of_lt ht1)] at hs
      simp [fM, not_le.mpr hs.1]
    have hint1 : IntervalIntegrable fM volume 0 1 :=
      ((continuous_pow M).intervalIntegrable 0 1).congr fun s hs => (hcongr1 (Set.uIoc_subset_uIcc hs)).symm
    have hint2_r : IntervalIntegrable (fun s : ℝ => 1 / s ^ 2) volume 1 t :=
      (continuousOn_const.div (continuousOn_id.pow 2) fun s hs => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le zero_lt_one hs.1))).intervalIntegrable_of_Icc (le_of_lt ht1)
    have hint2 : IntervalIntegrable fM volume 1 t :=
      hint2_r.congr fun s hs => (hcongr2 s hs).symm
    refine ⟨hint1.trans hint2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hI1 : ∫ s in (0 : ℝ)..1, fM s ≤ 1 := by
      rw [intervalIntegral.integral_congr hcongr1, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero M), sub_zero]
      exact div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) M])
    have hI2 : ∫ s in (1 : ℝ)..t, fM s ≤ 1 := by
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => hcongr2 s hs)]
      have hhas : ∀ s ∈ Set.uIcc (1 : ℝ) t, HasDerivAt (fun x : ℝ => -x⁻¹) (1 / s ^ 2) s := by
        intro s hs
        rw [Set.uIcc_of_le (le_of_lt ht1)] at hs
        simpa [div_eq_mul_inv, Pi.neg_def] using (hasDerivAt_inv (ne_of_gt (lt_of_lt_of_le zero_lt_one hs.1))).neg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhas hint2_r]
      have : 0 ≤ t⁻¹ := inv_nonneg.mpr (le_of_lt ht)
      linarith
    have hbt_ge : (1 / 2 : ℝ) ≤ bracket t := by
      rw [hbt, le_div_iff₀ (by linarith : (0 : ℝ) < 1 + t)]; linarith
    have hpow_ge : (1 : ℝ) ≤ 2 ^ (M + 1) * bracket t ^ (M + 1) := by
      rw [← mul_pow]
      exact one_le_pow₀ (by linarith)
    have h2 : (2 : ℝ) ≤ 2 ^ (M + 2) * bracket t ^ (M + 1) := by
      calc (2 : ℝ) = 2 * 1 := by ring
        _ ≤ 2 * (2 ^ (M + 1) * bracket t ^ (M + 1)) := by gcongr
        _ = 2 ^ (M + 2) * bracket t ^ (M + 1) := by rw [pow_succ]; ring
    linarith

/-- Uniform integrability and Brandolini–Gigante bound on the forcing integral
`Φ(t) = ∫_0^t ‖2 a'_{M+1}(s) eBessel (α+M) lam s‖ * bgQ α lam s ds`, valid for all
`α > -1`, `β : ℤ`, `M : ℕ`, `lam ≠ 0`, `t > 0` (including the critical range `-1 < α < -1/2, M = 0`). -/
lemma forcing_integral_bound {α : ℝ} (hα : -1 < α) (β : ℤ) (M : ℕ) :
    ∃ C_f C_g : ℝ, 0 < C_f ∧ 0 ≤ C_g ∧
      ∀ (lam : ℂ), lam ≠ 0 → ∀ (t : ℝ), 0 < t →
        let h : ℝ → ℂ := fun s =>
          2 * deriv (aCoeff α (β : ℝ) (M + 1)) (s : ℂ) * eBessel (α + (M : ℝ)) lam s
        IntegrableOn (fun s => ‖h s‖ * bgQ α lam s) (Ioc 0 t) volume ∧
        if α ≠ 0 then
          ∫ s in (0 : ℝ)..t, ‖h s‖ * bgQ α lam s ≤
            (C_f / ‖lam‖ ^ (α + (M : ℝ) + 1 / 2)) *
              bracket (‖lam‖ * t) ^ (α - |α| + (M : ℝ) + 1) * bracket t ^ (M + 1) *
              Real.exp ((C_g / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|)
        else
          ∫ s in (0 : ℝ)..t, ‖h s‖ * bgQ 0 lam s ≤
            (C_f / ‖lam‖ ^ ((M : ℝ) + 1 / 2)) *
              bracket (‖lam‖ * t) ^ ((M : ℝ) + 1) * bracket t ^ (M + 1) *
              Real.log (2 / bracket (‖lam‖ * t)) := by
  obtain ⟨C_a, hCa_pos, hCa0, hCa1⟩ := norm_deriv_aCoeff_succ_bound α (β : ℝ) M
  obtain ⟨C_e, hCe_pos, hCe⟩ := norm_eBessel_le (ν := α + (M : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) M])
  set fM : ℝ → ℝ := fun s => if s ≤ 1 then s ^ M else 1 / s ^ 2
  have ha_fM : ∀ s : ℝ, 0 < s → ‖deriv (aCoeff α (β : ℝ) (M + 1)) (s : ℂ)‖ ≤ C_a * fM s := fun s hs => by
    dsimp only [fM]
    split_ifs with h1
    · exact hCa0 s hs h1
    · rw [mul_one_div]; exact hCa1 s (le_of_lt (lt_of_not_ge h1))
  have hh_cont : ∀ lam : ℂ, lam ≠ 0 →
      ContinuousOn (fun s : ℝ => ‖2 * deriv (aCoeff α (β : ℝ) (M + 1)) (s : ℂ) * eBessel (α + (M : ℝ)) lam s‖ * bgQ α lam s) (Ioi 0) := by
    intro lam hlam
    have hda : ContinuousOn (fun s : ℝ => deriv (aCoeff α (β : ℝ) (M + 1)) (s : ℂ)) (Ioi 0) :=
      ((differentiableOn_aCoeff α (β : ℝ) (M + 1)).deriv isOpen_strip).continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun s _ => mem_strip_of_real s
    have heb : ContinuousOn (eBessel (α + (M : ℝ)) lam) (Ioi 0) := fun s hs =>
      (hasDerivAt_eBessel (by linarith [Nat.cast_nonneg (α := ℝ) M]) lam hs).continuousAt.continuousWithinAt
    exact (continuous_norm.comp_continuousOn ((continuousOn_const.mul hda).mul heb)).mul (continuousOn_bgQ hlam)
  -- Pointwise bound on `‖h s‖ * bgQ α lam s`
  have hpt : ∀ (lam : ℂ), lam ≠ 0 → ∀ (s : ℝ), 0 < s →
      let h_s := 2 * deriv (aCoeff α (β : ℝ) (M + 1)) (s : ℂ) * eBessel (α + (M : ℝ)) lam s
      if α ≠ 0 then
        ‖h_s‖ * bgQ α lam s ≤
          (2 * C_a * C_e / ‖lam‖ ^ (α + (M : ℝ) + 1 / 2)) *
            (fM s * bracket (‖lam‖ * s) ^ (α - |α| + (M : ℝ) + 1))
      else
        ‖h_s‖ * bgQ 0 lam s ≤
          (2 * C_a * C_e / ‖lam‖ ^ ((M : ℝ) + 1 / 2)) *
            (fM s * bracket (‖lam‖ * s) ^ (M + 1) * Real.log (2 / bracket (‖lam‖ * s))) := by
    intro lam hlam s hs
    have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
    have hbr_pos : 0 < bracket (‖lam‖ * s) := bracket_pos (ne_of_gt (mul_pos hlam_pos hs))
    have hexp0 : Real.exp (|lam.im| * s) * Real.exp (-|lam.im| * s) = 1 := by
      rw [← Real.exp_add]; simp
    have h1 : ‖2 * deriv (aCoeff α (β : ℝ) (M + 1)) (s : ℂ) * eBessel (α + (M : ℝ)) lam s‖ ≤
        2 * (C_a * fM s) * (C_e * (bracket (‖lam‖ * s) ^ (α + (M : ℝ) + 1 / 2) / ‖lam‖ ^ (α + (M : ℝ) + 1 / 2)) *
          Real.exp (|lam.im| * s)) := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      have := (hCe lam hlam s hs).1
      have ha' := ha_fM s hs
      gcongr
    split_ifs with hα0
    · have hQ_eq : bgQ α lam s = bracket (‖lam‖ * s) ^ (-|α| + 1 / 2) * Real.exp (-|lam.im| * s) := by
        simp [bgQ, hα0]
      have hQ_nn : 0 ≤ bgQ α lam s := le_of_lt (bgQ_pos hlam hs)
      have hpow : bracket (‖lam‖ * s) ^ (α + (M : ℝ) + 1 / 2) * bracket (‖lam‖ * s) ^ (-|α| + 1 / 2) =
          bracket (‖lam‖ * s) ^ (α - |α| + (M : ℝ) + 1) := by
        rw [← Real.rpow_add hbr_pos]; congr 1; ring
      calc _ ≤ (2 * (C_a * fM s) * (C_e * (bracket (‖lam‖ * s) ^ (α + (M : ℝ) + 1 / 2) / ‖lam‖ ^ (α + (M : ℝ) + 1 / 2)) *
              Real.exp (|lam.im| * s))) * bgQ α lam s := mul_le_mul_of_nonneg_right h1 hQ_nn
        _ = (2 * C_a * C_e / ‖lam‖ ^ (α + (M : ℝ) + 1 / 2)) *
            (fM s * (bracket (‖lam‖ * s) ^ (α + (M : ℝ) + 1 / 2) * bracket (‖lam‖ * s) ^ (-|α| + 1 / 2))) *
            (Real.exp (|lam.im| * s) * Real.exp (-|lam.im| * s)) := by rw [hQ_eq]; ring
        _ = _ := by rw [hpow, hexp0, mul_one]
    · push Not at hα0; subst hα0
      have hQ_eq : bgQ 0 lam s = bracket (‖lam‖ * s) ^ (1 / 2 : ℝ) * Real.log (2 / bracket (‖lam‖ * s)) *
          Real.exp (-|lam.im| * s) := by simp [bgQ]
      have hQ_nn : 0 ≤ bgQ 0 lam s := le_of_lt (bgQ_pos hlam hs)
      have hpow : bracket (‖lam‖ * s) ^ (0 + (M : ℝ) + 1 / 2) * bracket (‖lam‖ * s) ^ (1 / 2 : ℝ) =
          bracket (‖lam‖ * s) ^ (M + 1) := by
        rw [← Real.rpow_add hbr_pos]
        have : (0 : ℝ) + (M : ℝ) + 1 / 2 + 1 / 2 = ((M + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [this, Real.rpow_natCast]
      calc _ ≤ (2 * (C_a * fM s) * (C_e * (bracket (‖lam‖ * s) ^ (0 + (M : ℝ) + 1 / 2) / ‖lam‖ ^ (0 + (M : ℝ) + 1 / 2)) *
              Real.exp (|lam.im| * s))) * bgQ 0 lam s := mul_le_mul_of_nonneg_right h1 hQ_nn
        _ = (2 * C_a * C_e / ‖lam‖ ^ ((M : ℝ) + 1 / 2)) *
            (fM s * (bracket (‖lam‖ * s) ^ (0 + (M : ℝ) + 1 / 2) * bracket (‖lam‖ * s) ^ (1 / 2 : ℝ)) *
              Real.log (2 / bracket (‖lam‖ * s))) *
            (Real.exp (|lam.im| * s) * Real.exp (-|lam.im| * s)) := by rw [hQ_eq, zero_add]; ring
        _ = _ := by rw [hpow, hexp0, mul_one]
  by_cases hα0 : α = 0
  · subst hα0
    refine ⟨2 * C_a * C_e * 3 * 2 ^ (M + 2), 0, by positivity, le_rfl, fun lam hlam t ht => ?_⟩
    have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
    have hbr_t_pos : 0 < bracket (‖lam‖ * t) := bracket_pos (ne_of_gt (mul_pos hlam_pos ht))
    have hbr_t_le : bracket (‖lam‖ * t) ≤ 1 := bracket_le_one _
    obtain ⟨hfM_int, hfM_bd⟩ := integral_fM_le M ht
    set K := (2 * C_a * C_e / ‖lam‖ ^ ((M : ℝ) + 1 / 2)) *
        (3 * (bracket (‖lam‖ * t) ^ (M + 1) * Real.log (2 / bracket (‖lam‖ * t))))
    have hdom : ∀ s ∈ Ioc (0 : ℝ) t,
        ‖2 * deriv (aCoeff 0 (β : ℝ) (M + 1)) (s : ℂ) * eBessel (0 + (M : ℝ)) lam s‖ * bgQ 0 lam s ≤ K * fM s := by
      intro s hs
      have hpts := hpt lam hlam s hs.1
      simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hpts
      have hbr_s_pos : 0 < bracket (‖lam‖ * s) := bracket_pos (ne_of_gt (mul_pos hlam_pos hs.1))
      have hbr_mono : bracket (‖lam‖ * s) ≤ bracket (‖lam‖ * t) := by
        have h1 : |‖lam‖ * s| ≤ |‖lam‖ * t| := by
          rw [abs_of_pos (mul_pos hlam_pos hs.1), abs_of_pos (mul_pos hlam_pos ht)]
          exact mul_le_mul_of_nonneg_left hs.2 (le_of_lt hlam_pos)
        simp only [bracket]
        rw [div_le_div_iff₀ (by linarith [abs_nonneg (‖lam‖ * s)]) (by linarith [abs_nonneg (‖lam‖ * t)])]; nlinarith
      have hlog := pow_mul_log_two_div_le M hbr_s_pos hbr_mono hbr_t_le
      have hfM_nn : 0 ≤ fM s := by have hs0 : 0 < s := hs.1; dsimp only [fM]; split_ifs <;> positivity
      calc _ ≤ (2 * C_a * C_e / ‖lam‖ ^ ((M : ℝ) + 1 / 2)) *
              (fM s * (bracket (‖lam‖ * s) ^ (M + 1) * Real.log (2 / bracket (‖lam‖ * s)))) := by
            simpa [mul_assoc] using hpts
        _ ≤ (2 * C_a * C_e / ‖lam‖ ^ ((M : ℝ) + 1 / 2)) *
              (fM s * (3 * (bracket (‖lam‖ * t) ^ (M + 1) * Real.log (2 / bracket (‖lam‖ * t))))) := by gcongr
        _ = K * fM s := by simp only [K]; ring
    have hint : IntegrableOn (fun s : ℝ => ‖2 * deriv (aCoeff 0 (β : ℝ) (M + 1)) (s : ℂ) *
        eBessel (0 + (M : ℝ)) lam s‖ * bgQ 0 lam s) (Ioc 0 t) volume := by
      refine (hfM_int.1.const_mul K).mono'
        (((hh_cont lam hlam).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun s hs => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (le_of_lt (bgQ_pos hlam hs.1)))]
      exact hdom s hs
    refine ⟨hint, ?_⟩
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    have hle : ∫ s in (0 : ℝ)..t, ‖2 * deriv (aCoeff 0 (β : ℝ) (M + 1)) (s : ℂ) *
        eBessel (0 + (M : ℝ)) lam s‖ * bgQ 0 lam s ≤ ∫ s in (0 : ℝ)..t, K * fM s := by
      rw [intervalIntegral.integral_of_le (le_of_lt ht), intervalIntegral.integral_of_le (le_of_lt ht)]
      exact setIntegral_mono_on hint (hfM_int.1.const_mul K) measurableSet_Ioc hdom
    rw [intervalIntegral.integral_const_mul] at hle
    have hlog_nn : 0 ≤ Real.log (2 / bracket (‖lam‖ * t)) :=
      Real.log_nonneg (by rw [le_div_iff₀ hbr_t_pos]; linarith)
    have hK_nn : 0 ≤ K := mul_nonneg (by positivity) (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg (le_of_lt hbr_t_pos) _) hlog_nn))
    have hpow_eq : bracket (‖lam‖ * t) ^ (M + 1) = bracket (‖lam‖ * t) ^ ((M : ℝ) + 1) := by
      rw [← Real.rpow_natCast]; congr 1; push_cast; rfl
    exact hle.trans ((mul_le_mul_of_nonneg_left hfM_bd hK_nn).trans_eq (by simp only [K, hpow_eq]; ring))
  · -- `α ≠ 0`
    set p : ℝ := α - |α| + (M : ℝ) + 1
    by_cases hp : 0 ≤ p
    · -- Subcase A: `p ≥ 0` (covers `α > 0`, `M ≥ 1`, and `-1/2 ≤ α < 0`)
      refine ⟨2 * C_a * C_e * 2 ^ (M + 2), 0, by positivity, le_rfl, fun lam hlam t ht => ?_⟩
      have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
      obtain ⟨hfM_int, hfM_bd⟩ := integral_fM_le M ht
      set K := (2 * C_a * C_e / ‖lam‖ ^ (α + (M : ℝ) + 1 / 2)) * bracket (‖lam‖ * t) ^ p
      have hdom : ∀ s ∈ Ioc (0 : ℝ) t,
          ‖2 * deriv (aCoeff α (β : ℝ) (M + 1)) (s : ℂ) * eBessel (α + (M : ℝ)) lam s‖ * bgQ α lam s ≤ K * fM s := by
        intro s hs
        have hpts := hpt lam hlam s hs.1
        simp only [ne_eq, hα0, not_false_eq_true, ↓reduceIte] at hpts
        have hbr_mono : bracket (‖lam‖ * s) ≤ bracket (‖lam‖ * t) := by
          have h1 : |‖lam‖ * s| ≤ |‖lam‖ * t| := by
            rw [abs_of_pos (mul_pos hlam_pos hs.1), abs_of_pos (mul_pos hlam_pos ht)]
            exact mul_le_mul_of_nonneg_left hs.2 (le_of_lt hlam_pos)
          simp only [bracket]; rw [div_le_div_iff₀ (by linarith [abs_nonneg (‖lam‖ * s)]) (by linarith [abs_nonneg (‖lam‖ * t)])]; nlinarith
        have hbr_p : bracket (‖lam‖ * s) ^ p ≤ bracket (‖lam‖ * t) ^ p :=
          Real.rpow_le_rpow (bracket_nonneg _) hbr_mono hp
        have hfM_nn : 0 ≤ fM s := by have hs0 : 0 < s := hs.1; dsimp only [fM]; split_ifs <;> positivity
        calc _ ≤ (2 * C_a * C_e / ‖lam‖ ^ (α + (M : ℝ) + 1 / 2)) * (fM s * bracket (‖lam‖ * s) ^ p) := hpts
          _ ≤ (2 * C_a * C_e / ‖lam‖ ^ (α + (M : ℝ) + 1 / 2)) * (fM s * bracket (‖lam‖ * t) ^ p) := by gcongr
          _ = K * fM s := by simp only [K]; ring
      have hint : IntegrableOn (fun s : ℝ => ‖2 * deriv (aCoeff α (β : ℝ) (M + 1)) (s : ℂ) *
          eBessel (α + (M : ℝ)) lam s‖ * bgQ α lam s) (Ioc 0 t) volume := by
        refine (hfM_int.1.const_mul K).mono'
          (((hh_cont lam hlam).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
        rw [ae_restrict_iff' measurableSet_Ioc]
        refine ae_of_all _ fun s hs => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (le_of_lt (bgQ_pos hlam hs.1)))]
        exact hdom s hs
      refine ⟨hint, ?_⟩
      simp only [ne_eq, hα0, not_false_eq_true, ↓reduceIte, zero_div, zero_mul, Real.exp_zero, mul_one]
      have hle : ∫ s in (0 : ℝ)..t, ‖2 * deriv (aCoeff α (β : ℝ) (M + 1)) (s : ℂ) *
          eBessel (α + (M : ℝ)) lam s‖ * bgQ α lam s ≤ ∫ s in (0 : ℝ)..t, K * fM s := by
        rw [intervalIntegral.integral_of_le (le_of_lt ht), intervalIntegral.integral_of_le (le_of_lt ht)]
        exact setIntegral_mono_on hint (hfM_int.1.const_mul K) measurableSet_Ioc hdom
      rw [intervalIntegral.integral_const_mul] at hle
      have hK_nn : 0 ≤ K := mul_nonneg (by positivity) (Real.rpow_nonneg (bracket_nonneg _) p)
      exact hle.trans ((mul_le_mul_of_nonneg_left hfM_bd hK_nn).trans_eq (by simp only [K, p]; ring))
    · -- Subcase B: `p < 0` (only `-1 < α < -1/2` and `M = 0`, so `p = 2α + 1 ∈ (-1, 0)`)
      push Not at hp
      have hM0 : M = 0 := by
        by_contra hMne
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hMne)
        have hα_bd : -2 < α - |α| := by
          rcases le_or_gt 0 α with hα_nn | hα_neg
          · rw [abs_of_nonneg hα_nn]; linarith
          · rw [abs_of_neg hα_neg]; linarith
        dsimp only [p] at hp
        linarith
      subst hM0
      have hp_gt : -1 < p := by
        have hα_neg : α < 0 := by
          by_contra hnn; push Not at hnn
          dsimp only [p] at hp
          rw [abs_of_nonneg hnn] at hp; linarith
        dsimp only [p]
        rw [abs_of_neg hα_neg]
        simp only [Nat.cast_zero, add_zero]
        linarith
      have hp1_pos : 0 < p + 1 := by linarith
      set c_G : ℝ := ∫ v in (0 : ℝ)..1, |G α (β : ℝ) v|
      have hcG_pos : 0 < c_G := integral_abs_G_unit_pos α β
      set C_f : ℝ := 2 * C_a * C_e * (4 * (1 / (p + 1) + 2))
      set C_g : ℝ := 1 / c_G
      refine ⟨C_f, C_g, by positivity, by positivity, fun lam hlam t ht => ?_⟩
      have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
      have hbr_t_pos : 0 < bracket (‖lam‖ * t) := bracket_pos (ne_of_gt (mul_pos hlam_pos ht))
      have hbr_t_le : bracket (‖lam‖ * t) ≤ 1 := bracket_le_one _
      have hbt : bracket t = t / (1 + t) := by simp [bracket, abs_of_pos ht]
      -- Integrability & bound of `g(s) = fM s * (‖lam‖^p * s^p + 1)` on `(0, t]`
      let g : ℝ → ℝ := fun s => fM s * (‖lam‖ ^ p * s ^ p + 1)
      have hdom : ∀ s ∈ Ioc (0 : ℝ) t,
          ‖2 * deriv (aCoeff α (β : ℝ) (0 + 1)) (s : ℂ) * eBessel (α + ((0 : ℕ) : ℝ)) lam s‖ * bgQ α lam s ≤
            (2 * C_a * C_e / ‖lam‖ ^ (α + ((0 : ℕ) : ℝ) + 1 / 2)) * g s := by
        intro s hs
        have hpts := hpt lam hlam s hs.1
        simp only [ne_eq, hα0, not_false_eq_true, ↓reduceIte] at hpts
        have hbr_le := bracket_rpow_le_rpow_add_one hp_gt hp (mul_pos hlam_pos hs.1)
        rw [Real.mul_rpow (le_of_lt hlam_pos) (le_of_lt hs.1)] at hbr_le
        have hfM_nn : 0 ≤ fM s := by have hs0 : 0 < s := hs.1; dsimp only [fM]; split_ifs <;> positivity
        exact hpts.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbr_le hfM_nn) (by positivity))
      -- Helper: `s^p` is integrable on `Ioc 0 b` for `b > 0` with integral `b^(p+1)/(p+1)`
      have hsp_int : ∀ b : ℝ, 0 < b → IntervalIntegrable (fun s : ℝ => s ^ p) volume 0 b ∧
          ∫ s in (0 : ℝ)..b, s ^ p = b ^ (p + 1) / (p + 1) := fun b hb => by
        refine ⟨intervalIntegral.intervalIntegrable_rpow' hp_gt, ?_⟩
        rw [integral_rpow (Or.inl hp_gt), Real.zero_rpow (by linarith), sub_zero]
      -- Compute `IntegrableOn g (Ioc 0 t)` and bound `∫_0^t g`
      have hg_int_and_bd : IntegrableOn g (Ioc 0 t) volume ∧
          ∫ s in (0 : ℝ)..t, g s ≤
            4 * (1 / (p + 1) + 2) * bracket (‖lam‖ * t) ^ p * bracket t ^ (0 + 1) *
              Real.exp ((C_g / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|) := by
        by_cases ht1 : t ≤ 1
        · have hcongr : ∀ s ∈ Ioc (0 : ℝ) t, g s = ‖lam‖ ^ p * s ^ p + 1 := fun s hs => by
            simp [g, fM, hs.2.trans ht1]
          have hint_rhs : IntervalIntegrable (fun s : ℝ => ‖lam‖ ^ p * s ^ p + 1) volume 0 t :=
            ((hsp_int t ht).1.const_mul _).add intervalIntegrable_const
          have hint_g : IntervalIntegrable g volume 0 t :=
            hint_rhs.congr fun s hs => by
              rw [Set.uIoc_of_le (le_of_lt ht)] at hs; exact (hcongr s hs).symm
          refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht)).mp hint_g, ?_⟩
          have heq : ∫ s in (0 : ℝ)..t, g s = ∫ s in (0 : ℝ)..t, (‖lam‖ ^ p * s ^ p + 1) :=
            intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs =>
              hcongr s (by rwa [Set.uIoc_of_le (le_of_lt ht)] at hs))
          rw [heq, intervalIntegral.integral_add ((hsp_int t ht).1.const_mul _) intervalIntegrable_const,
            intervalIntegral.integral_const_mul, (hsp_int t ht).2, intervalIntegral.integral_const,
            sub_zero, smul_eq_mul, mul_one]
          have ht_le : t ≤ 2 * bracket t := by
            rw [hbt, mul_div_assoc', le_div_iff₀ (by linarith : (0 : ℝ) < 1 + t)]; nlinarith
          have hblt1 : 1 ≤ bracket (‖lam‖ * t) ^ p :=
            Real.one_le_rpow_of_pos_of_le_one_of_nonpos hbr_t_pos hbr_t_le (le_of_lt hp)
          have hblt2 : (‖lam‖ * t) ^ p ≤ bracket (‖lam‖ * t) ^ p := by
            have : bracket (‖lam‖ * t) ≤ ‖lam‖ * t := by
              simp only [bracket, abs_of_pos (mul_pos hlam_pos ht)]
              exact div_le_self (le_of_lt (mul_pos hlam_pos ht)) (by linarith [mul_pos hlam_pos ht])
            exact Real.rpow_le_rpow_of_nonpos hbr_t_pos this (le_of_lt hp)
          have hexp_ge : 1 ≤ Real.exp ((C_g / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|) := by
            refine Real.one_le_exp (mul_nonneg (by positivity) ?_)
            exact intervalIntegral.integral_nonneg (le_of_lt ht) fun _ _ => abs_nonneg _
          have htp : t ^ (p + 1) = t * t ^ p := by
            rw [Real.rpow_add ht, Real.rpow_one]; ring
          rw [htp]
          have hmul : ‖lam‖ ^ p * (t * t ^ p / (p + 1)) = t * ((‖lam‖ * t) ^ p / (p + 1)) := by
            rw [Real.mul_rpow (le_of_lt hlam_pos) (le_of_lt ht)]; ring
          rw [hmul]
          have hbr_nn : 0 ≤ bracket (‖lam‖ * t) ^ p := Real.rpow_nonneg (le_of_lt hbr_t_pos) p
          calc t * ((‖lam‖ * t) ^ p / (p + 1)) + t
              ≤ t * (bracket (‖lam‖ * t) ^ p / (p + 1)) + t * bracket (‖lam‖ * t) ^ p := by
                have h1 : t * ((‖lam‖ * t) ^ p / (p + 1)) ≤ t * (bracket (‖lam‖ * t) ^ p / (p + 1)) := by gcongr
                have h2 : t ≤ t * bracket (‖lam‖ * t) ^ p := le_mul_of_one_le_right (le_of_lt ht) hblt1
                linarith
            _ = (t * (1 / (p + 1) + 1)) * bracket (‖lam‖ * t) ^ p := by ring
            _ ≤ ((2 * bracket t) * (1 / (p + 1) + 2)) * bracket (‖lam‖ * t) ^ p := by
                refine mul_le_mul_of_nonneg_right ?_ hbr_nn
                have : 0 < 1 / (p + 1) := by positivity
                nlinarith [bracket_nonneg t]
            _ ≤ (4 * (1 / (p + 1) + 2) * bracket (‖lam‖ * t) ^ p * bracket t ^ (0 + 1)) * 1 := by
                simp only [zero_add, pow_one, mul_one]
                have h1 : 2 * bracket t * (1 / (p + 1) + 2) ≤ 4 * (1 / (p + 1) + 2) * bracket t := by
                  have : 0 ≤ 1 / (p + 1) + 2 := by positivity
                  nlinarith [bracket_nonneg t]
                have := mul_le_mul_of_nonneg_right h1 hbr_nn
                linarith
            _ ≤ _ := mul_le_mul_of_nonneg_left hexp_ge
                (mul_nonneg (mul_nonneg (by positivity) hbr_nn) (pow_nonneg (bracket_nonneg _) _))
        · push Not at ht1
          have hcongr1 : ∀ s ∈ Set.uIoc (0 : ℝ) 1, g s = ‖lam‖ ^ p * s ^ p + 1 := fun s hs => by
            rw [Set.uIoc_of_le zero_le_one] at hs; simp [g, fM, hs.2]
          have hcongr2 : ∀ s ∈ Set.uIoc (1 : ℝ) t, g s = (1 / s ^ 2) * (‖lam‖ ^ p * s ^ p + 1) := fun s hs => by
            rw [Set.uIoc_of_le (le_of_lt ht1)] at hs; simp [g, fM, not_le.mpr hs.1]
          have hint1_r : IntervalIntegrable (fun s : ℝ => ‖lam‖ ^ p * s ^ p + 1) volume 0 1 :=
            ((hsp_int 1 one_pos).1.const_mul _).add intervalIntegrable_const
          have hint1 : IntervalIntegrable g volume 0 1 := hint1_r.congr fun s hs => (hcongr1 s hs).symm
          have hint2_r : IntervalIntegrable (fun s : ℝ => (1 / s ^ 2) * (‖lam‖ ^ p * s ^ p + 1)) volume 1 t := by
            refine ContinuousOn.intervalIntegrable_of_Icc (le_of_lt ht1) ?_
            exact (continuousOn_const.div (continuousOn_id.pow 2) fun s hs => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le zero_lt_one hs.1))).mul
              ((continuousOn_const.mul (continuousOn_id.rpow_const fun s hs => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one hs.1)))).add continuousOn_const)
          have hint2 : IntervalIntegrable g volume 1 t := hint2_r.congr fun s hs => (hcongr2 s hs).symm
          have hint_g : IntervalIntegrable g volume 0 t := hint1.trans hint2
          refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht)).mp hint_g, ?_⟩
          rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
          have hI1 : ∫ s in (0 : ℝ)..1, g s = ‖lam‖ ^ p / (p + 1) + 1 := by
            rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => hcongr1 s hs),
              intervalIntegral.integral_add ((hsp_int 1 one_pos).1.const_mul _) intervalIntegrable_const,
              intervalIntegral.integral_const_mul, (hsp_int 1 one_pos).2, Real.one_rpow,
              intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
            ring
          have hI2 : ∫ s in (1 : ℝ)..t, g s ≤ ‖lam‖ ^ p + 1 := by
            rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => hcongr2 s hs)]
            have hint_maj : IntervalIntegrable (fun s : ℝ => (‖lam‖ ^ p + 1) * (1 / s ^ 2)) volume 1 t :=
              ((continuousOn_const.div (continuousOn_id.pow 2) fun s hs => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le zero_lt_one hs.1))).intervalIntegrable_of_Icc (le_of_lt ht1)).const_mul _
            have hle2 : ∫ s in (1 : ℝ)..t, (1 / s ^ 2) * (‖lam‖ ^ p * s ^ p + 1) ≤
                ∫ s in (1 : ℝ)..t, (‖lam‖ ^ p + 1) * (1 / s ^ 2) := by
              refine intervalIntegral.integral_mono_on (le_of_lt ht1) hint2_r hint_maj fun s hs => ?_
              have hsp_le : s ^ p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs.1 (le_of_lt hp)
              have h1 : ‖lam‖ ^ p * s ^ p + 1 ≤ ‖lam‖ ^ p + 1 := by
                have := mul_le_mul_of_nonneg_left hsp_le (Real.rpow_nonneg (le_of_lt hlam_pos) p)
                linarith
              calc (1 / s ^ 2) * (‖lam‖ ^ p * s ^ p + 1)
                  ≤ (1 / s ^ 2) * (‖lam‖ ^ p + 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = (‖lam‖ ^ p + 1) * (1 / s ^ 2) := by ring
            have hinv : ∫ s in (1 : ℝ)..t, (1 / s ^ 2 : ℝ) ≤ 1 := by
              have hhas : ∀ s ∈ Set.uIcc (1 : ℝ) t, HasDerivAt (fun x : ℝ => -x⁻¹) (1 / s ^ 2) s := fun s hs => by
                rw [Set.uIcc_of_le (le_of_lt ht1)] at hs
                simpa [div_eq_mul_inv, Pi.neg_def] using (hasDerivAt_inv (ne_of_gt (lt_of_lt_of_le zero_lt_one hs.1))).neg
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhas
                ((continuousOn_const.div (continuousOn_id.pow 2) fun s hs => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le zero_lt_one hs.1))).intervalIntegrable_of_Icc (le_of_lt ht1))]
              linarith [inv_nonneg.mpr (le_of_lt ht)]
            rw [intervalIntegral.integral_const_mul] at hle2
            exact hle2.trans (mul_le_of_le_one_right (by positivity) hinv)
          -- Now absorb `‖lam‖^p + 1` into `2 * exp((C_g / ‖lam‖) * ∫_0^t |G|)`!
          have hG_ge : c_G ≤ ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v| := by
            have hG_cont : ContinuousOn (fun v : ℝ => |G α (β : ℝ) v|) (Icc 0 t) := by
              have hc : ContinuousOn (fun v : ℝ => Gc α (β : ℝ) (v : ℂ)) (Icc 0 t) :=
                (differentiableOn_Gc α (β : ℝ)).continuousOn.comp Complex.continuous_ofReal.continuousOn fun v _ => mem_strip_of_real v
              exact (continuous_norm.comp_continuousOn hc).congr fun v _ => by
                simp only [Function.comp_apply, Gc_ofReal, Complex.norm_real, Real.norm_eq_abs]
            simp only [c_G, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le (le_of_lt ht)]
            exact setIntegral_mono_set (hG_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall (Ioc_subset_Ioc_right (le_of_lt ht1)))
          have hlam_p_le : ‖lam‖ ^ p ≤ Real.exp ((C_g / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|) := by
            by_cases hlam1 : 1 ≤ ‖lam‖
            · exact (Real.rpow_le_one_of_one_le_of_nonpos hlam1 (le_of_lt hp)).trans
                (Real.one_le_exp (mul_nonneg (by positivity) (le_trans (le_of_lt hcG_pos) hG_ge)))
            · push Not at hlam1
              have h1 : ‖lam‖ ^ p ≤ ‖lam‖⁻¹ := by
                rw [← Real.rpow_neg_one ‖lam‖]
                exact Real.rpow_le_rpow_of_exponent_ge hlam_pos (le_of_lt hlam1) (le_of_lt hp_gt)
              have h2 : ‖lam‖⁻¹ ≤ (C_g / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v| := by
                have : ‖lam‖⁻¹ = (C_g / ‖lam‖) * c_G := by simp only [C_g]; field_simp [ne_of_gt hcG_pos, ne_of_gt hlam_pos]
                rw [this]
                exact mul_le_mul_of_nonneg_left hG_ge (by positivity)
              exact h1.trans (h2.trans (by linarith [Real.add_one_le_exp ((C_g / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|)]))
          have hexp_ge1 : 1 ≤ Real.exp ((C_g / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|) :=
            Real.one_le_exp (mul_nonneg (by positivity) (le_trans (le_of_lt hcG_pos) hG_ge))
          have hblt_ge1 : 1 ≤ bracket (‖lam‖ * t) ^ p :=
            Real.one_le_rpow_of_pos_of_le_one_of_nonpos hbr_t_pos hbr_t_le (le_of_lt hp)
          have hbt_ge : (1 / 2 : ℝ) ≤ bracket t := by
            rw [hbt, le_div_iff₀ (by linarith : (0 : ℝ) < 1 + t)]; linarith
          simp only [zero_add, pow_one]
          calc (∫ s in (0 : ℝ)..1, g s) + (∫ s in (1 : ℝ)..t, g s)
              ≤ (‖lam‖ ^ p / (p + 1) + 1) + (‖lam‖ ^ p + 1) := by linarith
            _ ≤ (1 / (p + 1) + 2) * (‖lam‖ ^ p + 1) := by
                have hlp_nn : 0 ≤ ‖lam‖ ^ p := Real.rpow_nonneg (le_of_lt hlam_pos) p
                have hdiv : ‖lam‖ ^ p / (p + 1) = (1 / (p + 1)) * ‖lam‖ ^ p := by ring
                have : 0 < 1 / (p + 1) := by positivity
                linarith [mul_nonneg (le_of_lt this) zero_le_one]
            _ ≤ (1 / (p + 1) + 2) * (2 * Real.exp ((C_g / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|)) := by
                have : 0 ≤ 1 / (p + 1) + 2 := by positivity
                nlinarith
            _ = (2 * (1 / (p + 1) + 2)) * Real.exp ((C_g / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|) := by ring
            _ ≤ (4 * (1 / (p + 1) + 2) * (bracket (‖lam‖ * t) ^ p * bracket t)) *
                Real.exp ((C_g / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|) := by
                have hprod : (1 / 2 : ℝ) ≤ bracket (‖lam‖ * t) ^ p * bracket t := by nlinarith
                have hexp_nn : 0 ≤ Real.exp ((C_g / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|) :=
                  le_of_lt (Real.exp_pos _)
                have hc_nn : 0 ≤ 1 / (p + 1) + 2 := by positivity
                refine mul_le_mul_of_nonneg_right ?_ hexp_nn
                nlinarith
            _ = _ := by ring
      have hint : IntegrableOn (fun s : ℝ => ‖2 * deriv (aCoeff α (β : ℝ) (0 + 1)) (s : ℂ) *
          eBessel (α + ((0 : ℕ) : ℝ)) lam s‖ * bgQ α lam s) (Ioc 0 t) volume := by
        refine (hg_int_and_bd.1.const_mul (2 * C_a * C_e / ‖lam‖ ^ (α + ((0 : ℕ) : ℝ) + 1 / 2))).mono'
          (((hh_cont lam hlam).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
        rw [ae_restrict_iff' measurableSet_Ioc]
        refine ae_of_all _ fun s hs => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (le_of_lt (bgQ_pos hlam hs.1)))]
        exact hdom s hs
      refine ⟨hint, ?_⟩
      simp only [ne_eq, hα0, not_false_eq_true, ↓reduceIte]
      have hle : ∫ s in (0 : ℝ)..t, ‖2 * deriv (aCoeff α (β : ℝ) (0 + 1)) (s : ℂ) *
          eBessel (α + ((0 : ℕ) : ℝ)) lam s‖ * bgQ α lam s ≤
          ∫ s in (0 : ℝ)..t, (2 * C_a * C_e / ‖lam‖ ^ (α + ((0 : ℕ) : ℝ) + 1 / 2)) * g s := by
        rw [intervalIntegral.integral_of_le (le_of_lt ht), intervalIntegral.integral_of_le (le_of_lt ht)]
        exact setIntegral_mono_on hint (hg_int_and_bd.1.const_mul _) measurableSet_Ioc hdom
      rw [intervalIntegral.integral_const_mul] at hle
      exact hle.trans ((mul_le_mul_of_nonneg_left hg_int_and_bd.2 (by positivity)).trans_eq
        (by simp only [C_f, p]; ring))

/-- Existence of the `M`-th remainder `R_M` satisfying the Brandolini–Gigante ODE (1.3)
and the exact uniform bounds on `R_M` and `R'_M` for all `α > -1`, `β : ℤ`, `M : ℕ`. -/
lemma exists_remainder_sol {α : ℝ} (hα : -1 < α) (β : ℤ) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℂ), lam ≠ 0 →
      ∃ R R' : ℝ → ℂ,
        (∀ t : ℝ, 0 < t → HasDerivAt R (R' t) t) ∧
        (∀ t : ℝ, 0 < t → HasDerivAt R' ((((α ^ 2 - 1 / 4 : ℝ) : ℂ) / (t : ℂ) ^ 2 - lam ^ 2) * R t +
          Gc α (β : ℝ) (t : ℂ) * R t +
          2 * deriv (aCoeff α (β : ℝ) (M + 1)) (t : ℂ) * eBessel (α + (M : ℝ)) lam t) t) ∧
        (∀ t : ℝ, 0 < t →
          let Θ := Real.exp ((C / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|)
          let blt := bracket (‖lam‖ * t)
          let bt := bracket t
          if α ≠ 0 then
            ‖R t‖ ≤ C * (blt ^ (α + (M : ℝ) + 3 / 2) * bt ^ (M + 1) /
                ‖lam‖ ^ (α + 3 / 2 + (M : ℝ))) * Real.exp (|lam.im| * t) * Θ ∧
            ‖R' t‖ ≤ C * (blt ^ (α + (M : ℝ) + 1 / 2) * bt ^ (M + 1) /
                ‖lam‖ ^ (α + 1 / 2 + (M : ℝ))) * Real.exp (|lam.im| * t) * Θ
          else
            ‖R t‖ ≤ C * (blt ^ ((M : ℝ) + 3 / 2) * bt ^ (M + 1) * Real.log (2 / blt) /
                ‖lam‖ ^ ((3 / 2 : ℝ) + (M : ℝ))) * Real.exp (|lam.im| * t) * Θ ∧
            ‖R' t‖ ≤ C * (blt ^ ((M : ℝ) + 1 / 2) * bt ^ (M + 1) * Real.log (2 / blt) /
                ‖lam‖ ^ ((1 / 2 : ℝ) + (M : ℝ))) * Real.exp (|lam.im| * t) * Θ) := by
  obtain ⟨C_k, hCk_pos, hG⟩ := exists_besselGreen hα
  obtain ⟨C_f, C_g, hCf_pos, hCg_nn, hF⟩ := forcing_integral_bound hα β M
  set C := max (C_k * C_f) (2 * C_k + C_g)
  have hC_pos : 0 < C := lt_of_lt_of_le (mul_pos hCk_pos hCf_pos) (le_max_left _ _)
  refine ⟨C, hC_pos, fun lam hlam => ?_⟩
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  obtain ⟨u₂, u₂', hu₂_d1, hu₂_d2, hW, hk_bd⟩ := hG lam hlam
  let ψ : ℝ → ℂ := fun t => Gc α (β : ℝ) (t : ℂ)
  let h : ℝ → ℂ := fun s => 2 * deriv (aCoeff α (β : ℝ) (M + 1)) (s : ℂ) * eBessel (α + (M : ℝ)) lam s
  have hψ_cont : ContinuousOn ψ (Ici 0) :=
    (differentiableOn_Gc α (β : ℝ)).continuousOn.comp Complex.continuous_ofReal.continuousOn fun t _ => mem_strip_of_real t
  have hh_cont : ContinuousOn h (Ioi 0) := by
    have hda : ContinuousOn (fun s : ℝ => deriv (aCoeff α (β : ℝ) (M + 1)) (s : ℂ)) (Ioi 0) :=
      ((differentiableOn_aCoeff α (β : ℝ) (M + 1)).deriv isOpen_strip).continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun s _ => mem_strip_of_real s
    have heb : ContinuousOn (eBessel (α + (M : ℝ)) lam) (Ioi 0) := fun s hs =>
      (hasDerivAt_eBessel (by linarith [Nat.cast_nonneg (α := ℝ) M]) lam hs).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul hda).mul heb
  have hh_int : ∀ t : ℝ, 0 < t → IntegrableOn (fun s => ‖h s‖ * bgQ α lam s) (Ioc 0 t) volume :=
    fun t ht => (hF lam hlam t ht).1
  obtain ⟨R, R', hRd1, hRd2, hRbd⟩ :=
    volterra_picard_bessel hα hCk_pos hlam hu₂_d1 hu₂_d2 hW hk_bd hψ_cont hh_cont hh_int
  refine ⟨R, R', hRd1, hRd2, fun t ht => ?_⟩
  have hbr_pos : 0 < bracket (‖lam‖ * t) := bracket_pos (ne_of_gt (mul_pos hlam_pos ht))
  have hΨ_eq : (∫ v in (0 : ℝ)..t, ‖ψ v‖) = ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v| :=
    intervalIntegral.integral_congr fun v _ => by
      dsimp only [ψ]; rw [Gc_ofReal, Complex.norm_real, Real.norm_eq_abs]
  have hΨ_nn : 0 ≤ ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v| :=
    intervalIntegral.integral_nonneg (le_of_lt ht) fun _ _ => abs_nonneg _
  have hF_t := (hF lam hlam t ht).2
  obtain ⟨hR0, hR1⟩ := hRbd t ht
  rw [hΨ_eq] at hR0 hR1
  have hCkCf : C_k * C_f ≤ C := le_max_left _ _
  have hCexp : 2 * C_k + C_g ≤ C := le_max_right _ _
  split_ifs with hα0
  · simp only [ne_eq, hα0, not_false_eq_true, ↓reduceIte] at hF_t
    have hpow0 : bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * bracket (‖lam‖ * t) ^ (α - |α| + (M : ℝ) + 1) =
        bracket (‖lam‖ * t) ^ (α + (M : ℝ) + 3 / 2) := by
      rw [← Real.rpow_add hbr_pos]; congr 1; ring
    have hpow1 : bracket (‖lam‖ * t) ^ (|α| - 1 / 2) * bracket (‖lam‖ * t) ^ (α - |α| + (M : ℝ) + 1) =
        bracket (‖lam‖ * t) ^ (α + (M : ℝ) + 1 / 2) := by
      rw [← Real.rpow_add hbr_pos]; congr 1; ring
    have hlam0 : ‖lam‖ * ‖lam‖ ^ (α + (M : ℝ) + 1 / 2) = ‖lam‖ ^ (α + 3 / 2 + (M : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one ‖lam‖]
      rw [← Real.rpow_add hlam_pos]; congr 1; ring
    have hlam1 : ‖lam‖ ^ (α + (M : ℝ) + 1 / 2) = ‖lam‖ ^ (α + 1 / 2 + (M : ℝ)) := by congr 1; ring
    have hexp_le : Real.exp ((C_g / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|) *
        Real.exp ((2 * C_k / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|) ≤
        Real.exp ((C / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have : (C_g / ‖lam‖) * (∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|) +
          (2 * C_k / ‖lam‖) * (∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|) =
          ((2 * C_k + C_g) / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v| := by ring
      rw [this]; gcongr
    constructor
    · calc ‖R t‖ ≤ ((C_k / ‖lam‖) * bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * Real.exp (|lam.im| * t)) *
              ((C_f / ‖lam‖ ^ (α + (M : ℝ) + 1 / 2)) * bracket (‖lam‖ * t) ^ (α - |α| + (M : ℝ) + 1) *
                bracket t ^ (M + 1) * Real.exp ((C_g / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|)) *
              Real.exp ((2 * C_k / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|) := by
            refine hR0.trans ?_
            have h1 : 0 ≤ (C_k / ‖lam‖) * bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * Real.exp (|lam.im| * t) :=
              mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hbr_pos) _)) (le_of_lt (Real.exp_pos _))
            have h2 : 0 ≤ Real.exp ((2 * C_k / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|) := le_of_lt (Real.exp_pos _)
            gcongr
        _ = (C_k * C_f) * ((bracket (‖lam‖ * t) ^ (|α| + 1 / 2) * bracket (‖lam‖ * t) ^ (α - |α| + (M : ℝ) + 1)) *
              bracket t ^ (M + 1) / (‖lam‖ * ‖lam‖ ^ (α + (M : ℝ) + 1 / 2))) *
              Real.exp (|lam.im| * t) *
              (Real.exp ((C_g / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|) *
               Real.exp ((2 * C_k / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|)) := by ring
        _ = (C_k * C_f) * (bracket (‖lam‖ * t) ^ (α + (M : ℝ) + 3 / 2) * bracket t ^ (M + 1) /
              ‖lam‖ ^ (α + 3 / 2 + (M : ℝ))) * Real.exp (|lam.im| * t) *
              (Real.exp ((C_g / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|) *
               Real.exp ((2 * C_k / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|)) := by rw [hpow0, hlam0]
        _ ≤ _ := by
            have : 0 ≤ bracket (‖lam‖ * t) ^ (α + (M : ℝ) + 3 / 2) * bracket t ^ (M + 1) /
                ‖lam‖ ^ (α + 3 / 2 + (M : ℝ)) := by
              exact div_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hbr_pos) _) (pow_nonneg (bracket_nonneg _) _))
                (Real.rpow_nonneg (le_of_lt hlam_pos) _)
            gcongr
    · calc ‖R' t‖ ≤ (C_k * bracket (‖lam‖ * t) ^ (|α| - 1 / 2) * Real.exp (|lam.im| * t)) *
              ((C_f / ‖lam‖ ^ (α + (M : ℝ) + 1 / 2)) * bracket (‖lam‖ * t) ^ (α - |α| + (M : ℝ) + 1) *
                bracket t ^ (M + 1) * Real.exp ((C_g / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|)) *
              Real.exp ((2 * C_k / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|) := by
            refine hR1.trans ?_
            have h1 : 0 ≤ C_k * bracket (‖lam‖ * t) ^ (|α| - 1 / 2) * Real.exp (|lam.im| * t) :=
              mul_nonneg (mul_nonneg (le_of_lt hCk_pos) (Real.rpow_nonneg (le_of_lt hbr_pos) _)) (le_of_lt (Real.exp_pos _))
            have h2 : 0 ≤ Real.exp ((2 * C_k / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|) := le_of_lt (Real.exp_pos _)
            gcongr
        _ = (C_k * C_f) * ((bracket (‖lam‖ * t) ^ (|α| - 1 / 2) * bracket (‖lam‖ * t) ^ (α - |α| + (M : ℝ) + 1)) *
              bracket t ^ (M + 1) / ‖lam‖ ^ (α + (M : ℝ) + 1 / 2)) *
              Real.exp (|lam.im| * t) *
              (Real.exp ((C_g / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|) *
               Real.exp ((2 * C_k / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|)) := by ring
        _ = (C_k * C_f) * (bracket (‖lam‖ * t) ^ (α + (M : ℝ) + 1 / 2) * bracket t ^ (M + 1) /
              ‖lam‖ ^ (α + 1 / 2 + (M : ℝ))) * Real.exp (|lam.im| * t) *
              (Real.exp ((C_g / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|) *
               Real.exp ((2 * C_k / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|)) := by rw [hpow1, hlam1]
        _ ≤ _ := by
            have : 0 ≤ bracket (‖lam‖ * t) ^ (α + (M : ℝ) + 1 / 2) * bracket t ^ (M + 1) /
                ‖lam‖ ^ (α + 1 / 2 + (M : ℝ)) := by
              exact div_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hbr_pos) _) (pow_nonneg (bracket_nonneg _) _))
                (Real.rpow_nonneg (le_of_lt hlam_pos) _)
            gcongr
  · push Not at hα0; subst hα0
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, abs_zero, zero_add, zero_sub] at hF_t hR0 hR1 ⊢
    have hpow0 : bracket (‖lam‖ * t) ^ (1 / 2 : ℝ) * bracket (‖lam‖ * t) ^ ((M : ℝ) + 1) =
        bracket (‖lam‖ * t) ^ ((M : ℝ) + 3 / 2) := by
      rw [← Real.rpow_add hbr_pos]; congr 1; ring
    have hpow1 : bracket (‖lam‖ * t) ^ (-(1 / 2 : ℝ)) * bracket (‖lam‖ * t) ^ ((M : ℝ) + 1) =
        bracket (‖lam‖ * t) ^ ((M : ℝ) + 1 / 2) := by
      rw [← Real.rpow_add hbr_pos]; congr 1; ring
    have hlam0 : ‖lam‖ * ‖lam‖ ^ ((M : ℝ) + 1 / 2) = ‖lam‖ ^ ((3 / 2 : ℝ) + (M : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one ‖lam‖]
      rw [← Real.rpow_add hlam_pos]; congr 1; ring
    have hlam1 : ‖lam‖ ^ ((M : ℝ) + 1 / 2) = ‖lam‖ ^ ((1 / 2 : ℝ) + (M : ℝ)) := by congr 1; ring
    have hF_t' : ∫ s in (0 : ℝ)..t, ‖h s‖ * bgQ 0 lam s ≤
        (C_f / ‖lam‖ ^ ((M : ℝ) + 1 / 2)) * bracket (‖lam‖ * t) ^ ((M : ℝ) + 1) *
          bracket t ^ (M + 1) * Real.log (2 / bracket (‖lam‖ * t)) := by
      simpa only [h, zero_add] using hF_t
    have hlog_nn : 0 ≤ Real.log (2 / bracket (‖lam‖ * t)) :=
      Real.log_nonneg (by rw [le_div_iff₀ hbr_pos]; linarith [bracket_le_one (‖lam‖ * t)])
    have hexp_le : Real.exp ((2 * C_k / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G 0 (β : ℝ) v|) ≤
        Real.exp ((C / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G 0 (β : ℝ) v|) := by
      refine Real.exp_le_exp.mpr ?_
      have : 2 * C_k ≤ C := by linarith
      gcongr
    constructor
    · calc ‖R t‖ ≤ ((C_k / ‖lam‖) * bracket (‖lam‖ * t) ^ (1 / 2 : ℝ) * Real.exp (|lam.im| * t)) *
              ((C_f / ‖lam‖ ^ ((M : ℝ) + 1 / 2)) * bracket (‖lam‖ * t) ^ ((M : ℝ) + 1) *
                bracket t ^ (M + 1) * Real.log (2 / bracket (‖lam‖ * t))) *
              Real.exp ((2 * C_k / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G 0 (β : ℝ) v|) := by
            refine hR0.trans ?_
            have h1 : 0 ≤ (C_k / ‖lam‖) * bracket (‖lam‖ * t) ^ (1 / 2 : ℝ) * Real.exp (|lam.im| * t) :=
              mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hbr_pos) _)) (le_of_lt (Real.exp_pos _))
            have h2 : 0 ≤ Real.exp ((2 * C_k / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G 0 (β : ℝ) v|) := le_of_lt (Real.exp_pos _)
            gcongr
        _ = (C_k * C_f) * ((bracket (‖lam‖ * t) ^ (1 / 2 : ℝ) * bracket (‖lam‖ * t) ^ ((M : ℝ) + 1)) *
              bracket t ^ (M + 1) * Real.log (2 / bracket (‖lam‖ * t)) / (‖lam‖ * ‖lam‖ ^ ((M : ℝ) + 1 / 2))) *
              Real.exp (|lam.im| * t) * Real.exp ((2 * C_k / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G 0 (β : ℝ) v|) := by ring
        _ = (C_k * C_f) * (bracket (‖lam‖ * t) ^ ((M : ℝ) + 3 / 2) * bracket t ^ (M + 1) *
              Real.log (2 / bracket (‖lam‖ * t)) / ‖lam‖ ^ ((3 / 2 : ℝ) + (M : ℝ))) *
              Real.exp (|lam.im| * t) * Real.exp ((2 * C_k / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G 0 (β : ℝ) v|) := by
            rw [hpow0, hlam0]
        _ ≤ _ := by
            have : 0 ≤ bracket (‖lam‖ * t) ^ ((M : ℝ) + 3 / 2) * bracket t ^ (M + 1) *
                Real.log (2 / bracket (‖lam‖ * t)) / ‖lam‖ ^ ((3 / 2 : ℝ) + (M : ℝ)) :=
              div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hbr_pos) _)
                (pow_nonneg (bracket_nonneg _) _)) hlog_nn) (Real.rpow_nonneg (le_of_lt hlam_pos) _)
            gcongr
    · calc ‖R' t‖ ≤ (C_k * bracket (‖lam‖ * t) ^ (-(1 / 2 : ℝ)) * Real.exp (|lam.im| * t)) *
              ((C_f / ‖lam‖ ^ ((M : ℝ) + 1 / 2)) * bracket (‖lam‖ * t) ^ ((M : ℝ) + 1) *
                bracket t ^ (M + 1) * Real.log (2 / bracket (‖lam‖ * t))) *
              Real.exp ((2 * C_k / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G 0 (β : ℝ) v|) := by
            refine hR1.trans ?_
            have h1 : 0 ≤ C_k * bracket (‖lam‖ * t) ^ (-(1 / 2 : ℝ)) * Real.exp (|lam.im| * t) :=
              mul_nonneg (mul_nonneg (le_of_lt hCk_pos) (Real.rpow_nonneg (le_of_lt hbr_pos) _)) (le_of_lt (Real.exp_pos _))
            have h2 : 0 ≤ Real.exp ((2 * C_k / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G 0 (β : ℝ) v|) := le_of_lt (Real.exp_pos _)
            gcongr
        _ = (C_k * C_f) * ((bracket (‖lam‖ * t) ^ (-(1 / 2 : ℝ)) * bracket (‖lam‖ * t) ^ ((M : ℝ) + 1)) *
              bracket t ^ (M + 1) * Real.log (2 / bracket (‖lam‖ * t)) / ‖lam‖ ^ ((M : ℝ) + 1 / 2)) *
              Real.exp (|lam.im| * t) * Real.exp ((2 * C_k / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G 0 (β : ℝ) v|) := by ring
        _ = (C_k * C_f) * (bracket (‖lam‖ * t) ^ ((M : ℝ) + 1 / 2) * bracket t ^ (M + 1) *
              Real.log (2 / bracket (‖lam‖ * t)) / ‖lam‖ ^ ((1 / 2 : ℝ) + (M : ℝ))) *
              Real.exp (|lam.im| * t) * Real.exp ((2 * C_k / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G 0 (β : ℝ) v|) := by
            rw [hpow1, hlam1]
        _ ≤ _ := by
            have : 0 ≤ bracket (‖lam‖ * t) ^ ((M : ℝ) + 1 / 2) * bracket t ^ (M + 1) *
                Real.log (2 / bracket (‖lam‖ * t)) / ‖lam‖ ^ ((1 / 2 : ℝ) + (M : ℝ)) :=
              div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hbr_pos) _)
                (pow_nonneg (bracket_nonneg _) _)) hlog_nn) (Real.rpow_nonneg (le_of_lt hlam_pos) _)
            gcongr

/-! ## Section 7: Liouville transformation, Jacobi function existence/uniqueness, and main theorem -/

/-- The `M`-th Bessel asymptotic partial sum `v_M(t) = ∑_{m=0}^M a_m(t) eBessel (α+m) lam t`. -/
noncomputable def vSum (α β : ℝ) (M : ℕ) (lam : ℂ) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (M + 1), aCoeff α β m (t : ℂ) * eBessel (α + (m : ℝ)) lam t

lemma vSum_eq_sum_calJ (α β : ℝ) (M : ℕ) {lam : ℂ} (hlam : lam ≠ 0) {t : ℝ} (ht : 0 < t) :
    vSum α β M lam t =
      ∑ m ∈ Finset.range (M + 1),
        aCoeff α β m (t : ℂ) * (calJ (α + (m : ℝ)) (lam * (t : ℂ)) / lam ^ ((m : ℂ) + (α : ℂ) + 1 / 2)) := by
  unfold vSum
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 := calJ_div_cpow_eq_eBessel (α + (m : ℝ)) hlam ht
  have hexp : ((α + (m : ℝ) : ℝ) : ℂ) + 1 / 2 = (m : ℂ) + (α : ℂ) + 1 / 2 := by push_cast; ring
  rw [hexp] at h1
  rw [h1]

/-- The partial sum `v_M` satisfies the inhomogeneous Bessel–Liouville ODE
`v_M'' + (λ² - (α² - 1/4)/t² - G(t)) v_M = -2 a'_{M+1}(t) eBessel (α+M) lam t` on `(0, ∞)`. -/
lemma vSum_ode {α : ℝ} (hα : -1 < α) (β : ℝ) (M : ℕ) (lam : ℂ) :
    (∀ t : ℝ, 0 < t → HasDerivAt (vSum α β M lam) (deriv (vSum α β M lam) t) t) ∧
    (∀ t : ℝ, 0 < t → HasDerivAt (deriv (vSum α β M lam))
      ((((α ^ 2 - 1 / 4 : ℝ) : ℂ) / (t : ℂ) ^ 2 - lam ^ 2 + Gc α β (t : ℂ)) * vSum α β M lam t -
        2 * deriv (aCoeff α β (M + 1)) (t : ℂ) * eBessel (α + (M : ℝ)) lam t) t) := by
  let u : ℕ → ℝ → ℂ := fun m t => aCoeff α β m (t : ℂ) * eBessel (α + (m : ℝ)) lam t
  let u' : ℕ → ℝ → ℂ := fun m t =>
    deriv (aCoeff α β m) (t : ℂ) * eBessel (α + (m : ℝ)) lam t +
    aCoeff α β m (t : ℂ) * deriv (eBessel (α + (m : ℝ)) lam) t
  have ha_d1 : ∀ (m : ℕ) (t : ℝ), HasDerivAt (fun x : ℝ => aCoeff α β m (x : ℂ))
      (deriv (aCoeff α β m) (t : ℂ)) t := fun m t =>
    ((differentiableOn_aCoeff α β m).differentiableAt
      (isOpen_strip.mem_nhds (mem_strip_of_real t))).hasDerivAt.comp_ofReal
  have ha_d2 : ∀ (m : ℕ) (t : ℝ), HasDerivAt (fun x : ℝ => deriv (aCoeff α β m) (x : ℂ))
      (deriv (deriv (aCoeff α β m)) (t : ℂ)) t := fun m t =>
    (((differentiableOn_aCoeff α β m).deriv isOpen_strip).differentiableAt
      (isOpen_strip.mem_nhds (mem_strip_of_real t))).hasDerivAt.comp_ofReal
  have hu_d1 : ∀ (m : ℕ) (t : ℝ), 0 < t → HasDerivAt (u m) (u' m t) t := fun m t ht =>
    (ha_d1 m t).mul (hasDerivAt_eBessel (by linarith [Nat.cast_nonneg (α := ℝ) m]) lam ht).differentiableAt.hasDerivAt
  have hv_d1 : ∀ t : ℝ, 0 < t → HasDerivAt (vSum α β M lam) (∑ m ∈ Finset.range (M + 1), u' m t) t :=
    fun t ht => HasDerivAt.fun_sum fun m _ => hu_d1 m t ht
  refine ⟨fun t ht => (hv_d1 t ht).differentiableAt.hasDerivAt, fun t ht => ?_⟩
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  have hev : deriv (vSum α β M lam) =ᶠ[𝓝 t] fun x => ∑ m ∈ Finset.range (M + 1), u' m x := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact (hv_d1 x hx).deriv
  have hu_d2 : ∀ m : ℕ, HasDerivAt (u' m)
      (((((α ^ 2 - 1 / 4 : ℝ) : ℂ) / (t : ℂ) ^ 2 - lam ^ 2 + Gc α β (t : ℂ)) * u m t) +
        (if m = 0 then 0 else 2 * deriv (aCoeff α β m) (t : ℂ) * eBessel (α + ((m - 1 : ℕ) : ℝ)) lam t) -
        2 * deriv (aCoeff α β (m + 1)) (t : ℂ) * eBessel (α + (m : ℝ)) lam t) t := by
    intro m
    have hαm : -1 < α + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have he1 := (hasDerivAt_eBessel hαm lam ht).differentiableAt.hasDerivAt
    have he2 := hasDerivAt_deriv_eBessel hαm lam ht
    have hprod := ((ha_d2 m t).mul he1).add ((ha_d1 m t).mul he2)
    refine hprod.congr_deriv ?_
    have hrec := aCoeff_recurrence α β m ht
    have hsq : (((α + (m : ℝ)) ^ 2 - 1 / 4 : ℝ) : ℂ) =
        ((α ^ 2 - 1 / 4 : ℝ) : ℂ) + (2 * (α : ℂ) * (m : ℂ) + (m : ℂ) ^ 2) := by push_cast; ring
    rcases m with _ | m
    · have ha0_d : deriv (aCoeff α β 0) (t : ℂ) = 0 := by
        have : aCoeff α β 0 = fun _ => ((2 ^ α * Real.Gamma (α + 1) : ℝ) : ℂ) := by
          ext z; exact aCoeff_zero α β z
        rw [this, deriv_const]
      simp only [↓reduceIte, Nat.cast_zero, add_zero, ha0_d, zero_mul, mul_zero, sub_zero, zero_add] at hrec ⊢
      dsimp only [u]
      simp only [Nat.cast_zero, add_zero]
      linear_combination eBessel α lam t * hrec
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have he_succ : deriv (eBessel (α + ((m + 1 : ℕ) : ℝ)) lam) t =
          ((1 / 2 - (α + ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) / (t : ℂ) * eBessel (α + ((m + 1 : ℕ) : ℝ)) lam t +
            eBessel (α + (m : ℝ)) lam t := by
        have h1 := (hasDerivAt_eBessel_succ (ν := α + (m : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) m]) lam ht).deriv
        have hidx : α + (m : ℝ) + 1 = α + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hidx] at h1
        exact h1
      rw [he_succ, hsq]
      dsimp only [u]
      have hcoef : (2 : ℂ) * (((1 / 2 - (α + ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) / (t : ℂ)) =
          (1 - 2 * (α : ℂ) - 2 * ((m + 1 : ℕ) : ℂ)) / (t : ℂ) := by push_cast; ring
      linear_combination eBessel (α + ((m + 1 : ℕ) : ℝ)) lam t * hrec +
        deriv (aCoeff α β (m + 1)) (t : ℂ) * eBessel (α + ((m + 1 : ℕ) : ℝ)) lam t * hcoef
  have hsum_d := (HasDerivAt.fun_sum (u := Finset.range (M + 1)) fun m _ => hu_d2 m).congr_of_eventuallyEq hev
  refine hsum_d.congr_deriv ?_
  let g : ℕ → ℂ := fun m =>
    if m = 0 then 0 else 2 * deriv (aCoeff α β m) (t : ℂ) * eBessel (α + ((m - 1 : ℕ) : ℝ)) lam t
  have htele : ∑ m ∈ Finset.range (M + 1),
      ((if m = 0 then 0 else 2 * deriv (aCoeff α β m) (t : ℂ) * eBessel (α + ((m - 1 : ℕ) : ℝ)) lam t) -
        2 * deriv (aCoeff α β (m + 1)) (t : ℂ) * eBessel (α + (m : ℝ)) lam t) =
      -2 * deriv (aCoeff α β (M + 1)) (t : ℂ) * eBessel (α + (M : ℝ)) lam t := by
    have h1 : ∀ m : ℕ,
        (if m = 0 then 0 else 2 * deriv (aCoeff α β m) (t : ℂ) * eBessel (α + ((m - 1 : ℕ) : ℝ)) lam t) -
          2 * deriv (aCoeff α β (m + 1)) (t : ℂ) * eBessel (α + (m : ℝ)) lam t =
        g m - g (m + 1) := fun m => by simp [g]
    simp_rw [h1, Finset.sum_range_sub' g (M + 1)]
    simp [g]
  have hsplit : ∀ m : ℕ,
      ((((α ^ 2 - 1 / 4 : ℝ) : ℂ) / (t : ℂ) ^ 2 - lam ^ 2 + Gc α β (t : ℂ)) * u m t +
        (if m = 0 then 0 else 2 * deriv (aCoeff α β m) (t : ℂ) * eBessel (α + ((m - 1 : ℕ) : ℝ)) lam t) -
        2 * deriv (aCoeff α β (m + 1)) (t : ℂ) * eBessel (α + (m : ℝ)) lam t) =
      ((((α ^ 2 - 1 / 4 : ℝ) : ℂ) / (t : ℂ) ^ 2 - lam ^ 2 + Gc α β (t : ℂ)) * u m t) +
      ((if m = 0 then 0 else 2 * deriv (aCoeff α β m) (t : ℂ) * eBessel (α + ((m - 1 : ℕ) : ℝ)) lam t) -
        2 * deriv (aCoeff α β (m + 1)) (t : ℂ) * eBessel (α + (m : ℝ)) lam t) := fun _ => by ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, htele]
  change _ = _
  dsimp only [vSum, u]
  ring

lemma A_pos (α β : ℝ) {t : ℝ} (ht : 0 < t) : 0 < A α β t := by
  unfold A
  exact mul_pos (Real.rpow_pos_of_pos (Real.sinh_pos_iff.mpr ht) _)
    (Real.rpow_pos_of_pos (Real.cosh_pos t) _)

lemma hasDerivAt_A (α β : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (A α β)
      (((2 * α + 1) * (Real.cosh t / Real.sinh t) + (2 * β + 1) * (Real.sinh t / Real.cosh t)) * A α β t) t := by
  have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hch : 0 < Real.cosh t := Real.cosh_pos t
  have h1 := (Real.hasDerivAt_sinh t).rpow_const (p := 2 * α + 1) (Or.inl (ne_of_gt hsh))
  have h2 := (Real.hasDerivAt_cosh t).rpow_const (p := 2 * β + 1) (Or.inl (ne_of_gt hch))
  refine (h1.mul h2).congr_deriv ?_
  unfold A
  have hs1 : Real.sinh t ^ (2 * α + 1 - 1) * Real.sinh t = Real.sinh t ^ (2 * α + 1) := by
    conv_rhs => rw [show 2 * α + 1 = (2 * α + 1 - 1) + 1 by ring, Real.rpow_add hsh, Real.rpow_one]
  have hc1 : Real.cosh t ^ (2 * β + 1 - 1) * Real.cosh t = Real.cosh t ^ (2 * β + 1) := by
    conv_rhs => rw [show 2 * β + 1 = (2 * β + 1 - 1) + 1 by ring, Real.rpow_add hch, Real.rpow_one]
  field_simp [ne_of_gt hsh, ne_of_gt hch]
  rw [← hs1, ← hc1]; ring

lemma hasDerivAt_sqrt_A (α β : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => Real.sqrt (A α β x))
      (((α + 1 / 2) * (Real.cosh t / Real.sinh t) + (β + 1 / 2) * (Real.sinh t / Real.cosh t)) *
        Real.sqrt (A α β t)) t := by
  have hA := A_pos α β ht
  have hsA : 0 < Real.sqrt (A α β t) := Real.sqrt_pos.mpr hA
  have hcomp := (Real.hasDerivAt_sqrt (ne_of_gt hA)).comp t (hasDerivAt_A α β ht)
  refine hcomp.congr_deriv ?_
  have hsq : Real.sqrt (A α β t) ^ 2 = A α β t := Real.sq_sqrt (le_of_lt hA)
  field_simp [ne_of_gt hsA]
  rw [← hsq, Real.sqrt_sq (le_of_lt hsA)]; ring

lemma hasDerivAt_deriv_sqrt_A (α β : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (fun x => Real.sqrt (A α β x)))
      (((α ^ 2 - 1 / 4) / t ^ 2 + G α β t + (α + β + 1) ^ 2) * Real.sqrt (A α β t)) t := by
  have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hch : 0 < Real.cosh t := Real.cosh_pos t
  have hev : deriv (fun x => Real.sqrt (A α β x)) =ᶠ[𝓝 t] fun x =>
      ((α + 1 / 2) * (Real.cosh x / Real.sinh x) + (β + 1 / 2) * (Real.sinh x / Real.cosh x)) *
        Real.sqrt (A α β x) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact (hasDerivAt_sqrt_A α β hx).deriv
  have hcoth : HasDerivAt (fun x => Real.cosh x / Real.sinh x) (-1 / Real.sinh t ^ 2) t := by
    refine ((Real.hasDerivAt_cosh t).div (Real.hasDerivAt_sinh t) (ne_of_gt hsh)).congr_deriv ?_
    have h1 := Real.cosh_sq_sub_sinh_sq t
    field_simp [ne_of_gt hsh]; nlinarith
  have htanh : HasDerivAt (fun x => Real.sinh x / Real.cosh x) (1 / Real.cosh t ^ 2) t := by
    refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (ne_of_gt hch)).congr_deriv ?_
    have h1 := Real.cosh_sq_sub_sinh_sq t
    field_simp [ne_of_gt hch]; nlinarith
  have hprod := (((hcoth.const_mul (α + 1 / 2)).add (htanh.const_mul (β + 1 / 2))).mul
    (hasDerivAt_sqrt_A α β ht)).congr_of_eventuallyEq hev
  refine hprod.congr_deriv ?_
  have hG : G α β t = (α ^ 2 - 1 / 4) * (1 / Real.sinh t ^ 2 - 1 / t ^ 2) -
      (β ^ 2 - 1 / 4) / Real.cosh t ^ 2 := by simp [G, ne_of_gt ht]
  rw [hG]
  simp only [Pi.add_apply]
  have hch2 : Real.cosh t ^ 2 = Real.sinh t ^ 2 + 1 := by linarith [Real.cosh_sq_sub_sinh_sq t]
  field_simp [ne_of_gt hsh, ne_of_gt hch, ne_of_gt ht]
  rw [hch2]; ring

/-- Liouville transformation on `(0, ∞)`: if `v` satisfies
`v'' + (λ² - (α² - 1/4)/t² - G(t)) v = 0` and `φ = v / √A` on `(0, ∞)`, then `φ` is `C²`
on `(0, ∞)` and satisfies `φ'' + (A'/A) φ' = -(λ² + (α + β + 1)²) φ`. -/
lemma liouville_ode_of_v {α β : ℝ} {lam : ℂ} {v v' φ : ℝ → ℂ}
    (hv1 : ∀ t : ℝ, 0 < t → HasDerivAt v (v' t) t)
    (hv2 : ∀ t : ℝ, 0 < t → HasDerivAt v'
      ((((α ^ 2 - 1 / 4 : ℝ) : ℂ) / (t : ℂ) ^ 2 - lam ^ 2 + Gc α β (t : ℂ)) * v t) t)
    (hφ_eq : ∀ t : ℝ, 0 < t → φ t = v t / ((Real.sqrt (A α β t) : ℝ) : ℂ)) :
    ∀ t : ℝ, 0 < t →
      DifferentiableAt ℝ φ t ∧
      DifferentiableAt ℝ (deriv φ) t ∧
      deriv (deriv φ) t + ((deriv (A α β) t / A α β t : ℝ) : ℂ) * deriv φ t =
        -(lam ^ 2 + ((α + β + 1 : ℝ) : ℂ) ^ 2) * φ t := by
  intro t ht
  have hsA_pos : ∀ x : ℝ, 0 < x → 0 < Real.sqrt (A α β x) := fun x hx => Real.sqrt_pos.mpr (A_pos α β hx)
  have hsA_ne : ∀ x : ℝ, 0 < x → ((Real.sqrt (A α β x) : ℝ) : ℂ) ≠ 0 := fun x hx =>
    Complex.ofReal_ne_zero.mpr (ne_of_gt (hsA_pos x hx))
  have hsA_d1 : ∀ x : ℝ, 0 < x → HasDerivAt (fun y : ℝ => ((Real.sqrt (A α β y) : ℝ) : ℂ))
      ((deriv (fun y => Real.sqrt (A α β y)) x : ℝ) : ℂ) x := fun x hx => by
    rw [(hasDerivAt_sqrt_A α β hx).deriv]
    exact (hasDerivAt_sqrt_A α β hx).ofReal_comp
  have hφ_d1 : ∀ x : ℝ, 0 < x → HasDerivAt φ
      ((v' x * ((Real.sqrt (A α β x) : ℝ) : ℂ) -
          v x * ((deriv (fun y => Real.sqrt (A α β y)) x : ℝ) : ℂ)) /
        ((Real.sqrt (A α β x) : ℝ) : ℂ) ^ 2) x := fun x hx => by
    have hev : φ =ᶠ[𝓝 x] fun y => v y / ((Real.sqrt (A α β y) : ℝ) : ℂ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy; exact hφ_eq y hy
    exact ((hv1 x hx).div (hsA_d1 x hx) (hsA_ne x hx)).congr_of_eventuallyEq hev
  have hφ_d2 : DifferentiableAt ℝ (deriv φ) t := by
    have hev : deriv φ =ᶠ[𝓝 t] fun x =>
        (v' x * ((Real.sqrt (A α β x) : ℝ) : ℂ) -
            v x * ((deriv (fun y => Real.sqrt (A α β y)) x : ℝ) : ℂ)) /
          ((Real.sqrt (A α β x) : ℝ) : ℂ) ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with x hx; exact (hφ_d1 x hx).deriv
    have hnum : DifferentiableAt ℝ (fun x => v' x * ((Real.sqrt (A α β x) : ℝ) : ℂ) -
        v x * ((deriv (fun y => Real.sqrt (A α β y)) x : ℝ) : ℂ)) t :=
      ((hv2 t ht).differentiableAt.mul (hsA_d1 t ht).differentiableAt).sub
        ((hv1 t ht).differentiableAt.mul (hasDerivAt_deriv_sqrt_A α β ht).ofReal_comp.differentiableAt)
    have hden : DifferentiableAt ℝ (fun x => ((Real.sqrt (A α β x) : ℝ) : ℂ) ^ 2) t :=
      (hsA_d1 t ht).differentiableAt.pow 2
    exact (hnum.div hden (pow_ne_zero 2 (hsA_ne t ht))).congr_of_eventuallyEq hev
  refine ⟨(hφ_d1 t ht).differentiableAt, hφ_d2, ?_⟩
  -- Differentiate `v x = sA x * φ x` twice at `t`!
  have hv_eq : v =ᶠ[𝓝 t] fun x => ((Real.sqrt (A α β x) : ℝ) : ℂ) * φ x := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    rw [hφ_eq x hx, mul_div_cancel₀ _ (hsA_ne x hx)]
  have hv'_eq : v' =ᶠ[𝓝 t] fun x =>
      ((deriv (fun y => Real.sqrt (A α β y)) x : ℝ) : ℂ) * φ x +
      ((Real.sqrt (A α β x) : ℝ) : ℂ) * deriv φ x := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    have h1 := ((hsA_d1 x hx).fun_mul (hφ_d1 x hx).differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hx] with y hy; rw [hφ_eq y hy, mul_div_cancel₀ _ (hsA_ne y hy)])
    exact (hv1 x hx).unique h1
  have hv''_from_prod :=
    ((((hasDerivAt_deriv_sqrt_A α β ht).ofReal_comp).fun_mul (hφ_d1 t ht).differentiableAt.hasDerivAt).fun_add
      ((hsA_d1 t ht).fun_mul hφ_d2.hasDerivAt)).congr_of_eventuallyEq hv'_eq
  have hv''_eq := (hv2 t ht).unique hv''_from_prod
  have hvt : v t = ((Real.sqrt (A α β t) : ℝ) : ℂ) * φ t := hv_eq.self_of_nhds
  rw [hvt, Gc_ofReal] at hv''_eq
  have hA_ratio : ((deriv (A α β) t / A α β t : ℝ) : ℂ) * ((Real.sqrt (A α β t) : ℝ) : ℂ) =
      2 * ((deriv (fun y => Real.sqrt (A α β y)) t : ℝ) : ℂ) := by
    rw [(hasDerivAt_A α β ht).deriv, (hasDerivAt_sqrt_A α β ht).deriv]
    have hA_ne : A α β t ≠ 0 := ne_of_gt (A_pos α β ht)
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hA_ne]
  have hcancel : ((Real.sqrt (A α β t) : ℝ) : ℂ) *
      (deriv (deriv φ) t + ((deriv (A α β) t / A α β t : ℝ) : ℂ) * deriv φ t +
        (lam ^ 2 + ((α + β + 1 : ℝ) : ℂ) ^ 2) * φ t) = 0 := by
    push_cast at hv''_eq hA_ratio ⊢
    linear_combination -hv''_eq + deriv φ t * hA_ratio
  have h0 := (mul_eq_zero.mp hcancel).resolve_left (hsA_ne t ht)
  linear_combination h0

lemma tendsto_sinh_div_zero : Tendsto (fun t : ℝ => Real.sinh t / t) (𝓝[>] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
  simpa [Real.sinh_zero, Real.cosh_zero, div_eq_inv_mul] using h

/-- For `α > -1` and `φ` continuous on `[0, 1]`, `(∫_0^t A(s) φ(s) ds) / (t * A(t)) → φ(0) / (2α + 2)`
as `t → 0⁺`. -/
lemma integral_A_div_t_A_tendsto {α : ℝ} (hα : -1 < α) (β : ℝ) {φ : ℝ → ℂ}
    (hφ_cont : ContinuousOn φ (Icc 0 1)) :
    (∀ t : ℝ, 0 < t → t ≤ 1 → IntegrableOn (fun s => ((A α β s : ℝ) : ℂ) * φ s) (Ioc 0 t) volume) ∧
    Tendsto (fun t : ℝ => (∫ s in (0 : ℝ)..t, ((A α β s : ℝ) : ℂ) * φ s) / (((t * A α β t : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 (φ 0 / ((2 * α + 2 : ℝ) : ℂ))) := by
  have h2α1 : -1 < 2 * α + 1 := by linarith
  have h2α2 : 0 < 2 * α + 2 := by linarith
  let w : ℝ → ℝ := fun s => if s = 0 then 1 else (Real.sinh s / s) ^ (2 * α + 1) * Real.cosh s ^ (2 * β + 1)
  have hw_cont : ContinuousOn w (Icc 0 1) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      have htend : Tendsto w (𝓝[>] 0) (𝓝 1) := by
        have h1 : Tendsto (fun x : ℝ => (Real.sinh x / x) ^ (2 * α + 1) * Real.cosh x ^ (2 * β + 1)) (𝓝[>] 0) (𝓝 1) := by
          have := (tendsto_sinh_div_zero.rpow_const (p := 2 * α + 1) (Or.inl one_ne_zero)).mul
            (((Real.continuous_cosh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).rpow_const (p := 2 * β + 1)
              (Or.inl (by simp [Real.cosh_zero]))))
          simpa [Real.cosh_zero] using this
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp [w, ne_of_gt (mem_Ioi.mp hx)]
      rw [ContinuousWithinAt, show w 0 = 1 by simp [w], Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε
      refine ⟨δ, hδ_pos, fun x hx hxd => ?_⟩
      rcases eq_or_lt_of_le hx.1 with rfl | hx0
      · simpa [w] using hε
      · exact hδ hx0 hxd
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hev : w =ᶠ[𝓝 s] fun x => (Real.sinh x / x) ^ (2 * α + 1) * Real.cosh x ^ (2 * β + 1) := by
        filter_upwards [Ioi_mem_nhds hs_pos] with x hx; simp [w, ne_of_gt (mem_Ioi.mp hx)]
      have hc : ContinuousAt (fun x => (Real.sinh x / x) ^ (2 * α + 1) * Real.cosh x ^ (2 * β + 1)) s :=
        (((Real.continuous_sinh.continuousAt.div continuousAt_id (ne_of_gt hs_pos)).rpow_const (p := 2 * α + 1)
          (Or.inl (ne_of_gt (div_pos (Real.sinh_pos_iff.mpr hs_pos) hs_pos)))).mul
          (Real.continuous_cosh.continuousAt.rpow_const (p := 2 * β + 1) (Or.inl (ne_of_gt (Real.cosh_pos s)))))
      exact (hc.congr hev.symm).continuousWithinAt
  have hA_eq : ∀ s : ℝ, 0 < s → A α β s = s ^ (2 * α + 1) * w s := fun s hs => by
    simp only [A, w, ne_of_gt hs, ↓reduceIte]
    rw [Real.div_rpow (le_of_lt (Real.sinh_pos_iff.mpr hs)) (le_of_lt hs)]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hs (2 * α + 1))]
  let g : ℝ → ℂ := fun s => ((w s : ℝ) : ℂ) * φ s
  have hg_cont : ContinuousOn g (Icc 0 1) := (Complex.continuous_ofReal.comp_continuousOn hw_cont).mul hφ_cont
  have hg0 : g 0 = φ 0 := by simp [g, w]
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hint : ∀ t : ℝ, 0 < t → t ≤ 1 → IntegrableOn (fun s => ((A α β s : ℝ) : ℂ) * φ s) (Ioc 0 t) volume := by
    intro t ht ht1
    have hsp : IntegrableOn (fun s : ℝ => s ^ (2 * α + 1)) (Ioc 0 t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht)).mp (intervalIntegral.intervalIntegrable_rpow' h2α1)
    refine (hsp.const_mul (max Mg 0)).mono' ?_ ?_
    · have hc : ContinuousOn (fun s => ((A α β s : ℝ) : ℂ) * φ s) (Ioc 0 t) := by
        refine ((Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id.rpow_const (p := 2 * α + 1) fun s hs => Or.inl (ne_of_gt hs.1)).mul
          (hw_cont.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht1))))).mul
          (hφ_cont.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht1)))).congr fun s hs => ?_
        simp only [Pi.mul_apply, Function.comp_apply, id_eq]
        rw [hA_eq s hs.1]
      exact hc.aestronglyMeasurable measurableSet_Ioc
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun s hs => ?_
      rw [hA_eq s hs.1, Complex.ofReal_mul, mul_assoc, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
      have hgs : ‖g s‖ ≤ max Mg 0 := (hMg s ⟨le_of_lt hs.1, hs.2.trans ht1⟩).trans (le_max_left Mg 0)
      exact (mul_le_mul_of_nonneg_left hgs (le_of_lt (Real.rpow_pos_of_pos hs.1 _))).trans_eq (mul_comm _ _)
  refine ⟨hint, ?_⟩
  -- Step 1: `(∫_0^t A(s) φ(s) ds) / t^(2α+2) → φ(0) / (2α + 2)`
  have hlim1 : Tendsto (fun t : ℝ => (∫ s in (0 : ℝ)..t, ((A α β s : ℝ) : ℂ) * φ s) /
      (((t ^ (2 * α + 2) : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 (φ 0 / ((2 * α + 2 : ℝ) : ℂ))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hg_at0 : ContinuousWithinAt g (Icc 0 1) 0 := hg_cont 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hg_at0 (ε * (2 * α + 2) / 2) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ_pos one_pos)] with t ht
    have ht0 : 0 < t := ht.1
    have ht_lt_δ : t < δ := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have ht_le1 : t ≤ 1 := le_of_lt (lt_of_lt_of_le ht.2 (min_le_right _ _))
    have hsp_int : IntervalIntegrable (fun s : ℝ => s ^ (2 * α + 1)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' h2α1
    have hsp_val : ∫ s in (0 : ℝ)..t, s ^ (2 * α + 1) = t ^ (2 * α + 2) / (2 * α + 2) := by
      rw [integral_rpow (Or.inl h2α1), Real.zero_rpow (by linarith), sub_zero]
      congr 1 <;> ring
    have hsp_c : ∫ s in (0 : ℝ)..t, (((s ^ (2 * α + 1) : ℝ) : ℂ) * φ 0) =
        (((t ^ (2 * α + 2) / (2 * α + 2) : ℝ) : ℂ)) * φ 0 := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, hsp_val]
    have hdiff_eq : (∫ s in (0 : ℝ)..t, ((A α β s : ℝ) : ℂ) * φ s) -
        (((t ^ (2 * α + 2) / (2 * α + 2) : ℝ) : ℂ)) * φ 0 =
        ∫ s in (0 : ℝ)..t, (((s ^ (2 * α + 1) : ℝ) : ℂ) * (g s - φ 0)) := by
      have hsp_c_int : IntervalIntegrable (fun s : ℝ => ((s ^ (2 * α + 1) : ℝ) : ℂ)) volume 0 t :=
        intervalIntegrable_of_Ioc (le_of_lt ht0)
          (Complex.ofRealCLM.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht0)).mp hsp_int))
      rw [← hsp_c, ← intervalIntegral.integral_sub (intervalIntegrable_of_Ioc (le_of_lt ht0) (hint t ht0 ht_le1))
        (hsp_c_int.mul_const (φ 0))]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
      rw [Set.uIoc_of_le (le_of_lt ht0)] at hs
      rw [hA_eq s hs.1, Complex.ofReal_mul]; simp only [g]; ring
    have hnorm_diff : ‖(∫ s in (0 : ℝ)..t, ((A α β s : ℝ) : ℂ) * φ s) -
        (((t ^ (2 * α + 2) / (2 * α + 2) : ℝ) : ℂ)) * φ 0‖ ≤
        (ε * (2 * α + 2) / 2) * (t ^ (2 * α + 2) / (2 * α + 2)) := by
      rw [hdiff_eq]
      have hle : ‖∫ s in (0 : ℝ)..t, (((s ^ (2 * α + 1) : ℝ) : ℂ) * (g s - φ 0))‖ ≤
          ∫ s in (0 : ℝ)..t, (ε * (2 * α + 2) / 2) * s ^ (2 * α + 1) := by
        refine intervalIntegral.norm_integral_le_of_norm_le (le_of_lt ht0)
          (ae_of_all _ fun s hs => ?_) (hsp_int.const_mul _)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
        have hgs_close : ‖g s - φ 0‖ ≤ ε * (2 * α + 2) / 2 := by
          have := hδ ⟨le_of_lt hs.1, hs.2.trans ht_le1⟩ (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2])
          rw [dist_eq_norm, hg0] at this; exact le_of_lt this
        exact (mul_le_mul_of_nonneg_left hgs_close (le_of_lt (Real.rpow_pos_of_pos hs.1 _))).trans_eq (mul_comm _ _)
      rwa [intervalIntegral.integral_const_mul, hsp_val] at hle
    rw [dist_eq_norm]
    have ht_pow_pos : 0 < t ^ (2 * α + 2) := Real.rpow_pos_of_pos ht0 _
    have hdiv_eq : (∫ s in (0 : ℝ)..t, ((A α β s : ℝ) : ℂ) * φ s) / (((t ^ (2 * α + 2) : ℝ) : ℂ)) -
        φ 0 / ((2 * α + 2 : ℝ) : ℂ) =
        ((∫ s in (0 : ℝ)..t, ((A α β s : ℝ) : ℂ) * φ s) -
          (((t ^ (2 * α + 2) / (2 * α + 2) : ℝ) : ℂ)) * φ 0) / (((t ^ (2 * α + 2) : ℝ) : ℂ)) := by
      have h1 : ((t ^ (2 * α + 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht_pow_pos)
      have hterm : (((t ^ (2 * α + 2) / (2 * α + 2) : ℝ) : ℂ) * φ 0) / (((t ^ (2 * α + 2) : ℝ) : ℂ)) =
          φ 0 / ((2 * α + 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_div, div_mul_eq_mul_div, div_div, mul_comm ((2 * α + 2 : ℝ) : ℂ), ← div_div,
          mul_div_cancel_left₀ _ h1]
      rw [sub_div, hterm]
    rw [hdiv_eq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pow_pos]
    calc _ ≤ ((ε * (2 * α + 2) / 2) * (t ^ (2 * α + 2) / (2 * α + 2))) / t ^ (2 * α + 2) :=
          div_le_div_of_nonneg_right hnorm_diff (le_of_lt ht_pow_pos)
      _ = ε / 2 := by
          rw [mul_div_assoc', div_right_comm, mul_div_cancel_right₀ _ (ne_of_gt ht_pow_pos),
            div_right_comm, mul_div_cancel_right₀ _ (ne_of_gt h2α2)]
      _ < ε := half_lt_self hε
  -- Step 2: `w(t) → 1` on `𝓝[>] 0`, and `t * A(t) = t^(2α+2) * w(t)`
  have hw_lim : Tendsto (fun t : ℝ => ((w t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto w (𝓝[>] 0) (𝓝 1) := by
      have h2 := (tendsto_sinh_div_zero.rpow_const (p := 2 * α + 1) (Or.inl one_ne_zero)).mul
        (((Real.continuous_cosh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).rpow_const (p := 2 * β + 1)
          (Or.inl (by simp [Real.cosh_zero]))))
      have h2' : Tendsto (fun x : ℝ => (Real.sinh x / x) ^ (2 * α + 1) * Real.cosh x ^ (2 * β + 1)) (𝓝[>] 0) (𝓝 1) := by
        simpa [Real.cosh_zero] using h2
      refine h2'.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [w, ne_of_gt (mem_Ioi.mp hx)]
    simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp h1)
  have hquot := hlim1.div hw_lim one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  have h1 : t * A α β t = t ^ (2 * α + 2) * w t := by
    rw [hA_eq t ht0, ← mul_assoc]
    congr 1
    conv_lhs => arg 1; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht0]; congr 1; ring
  dsimp only [Pi.div_apply]
  rw [h1, Complex.ofReal_mul, ← div_div]

/-- From an even function `φ` satisfying the Jacobi ODE on `(0, ∞)` with `φ(0⁺) = 1` and
`A(t) φ'(t) → 0` as `t → 0⁺`, deduce `IsJacobiFun α β lam φ` (including `C²` regularity at `0`). -/
lemma isJacobiFun_of_even_ode {α : ℝ} (hα : -1 < α) (β : ℝ) (lam : ℂ) {φ : ℝ → ℂ}
    (heven : ∀ t : ℝ, φ (-t) = φ t) (hφ0 : φ 0 = 1)
    (hφ_lim : Tendsto φ (𝓝[>] 0) (𝓝 1))
    (hode : ∀ t : ℝ, 0 < t →
      DifferentiableAt ℝ φ t ∧ DifferentiableAt ℝ (deriv φ) t ∧
      deriv (deriv φ) t + ((deriv (A α β) t / A α β t : ℝ) : ℂ) * deriv φ t =
        -(lam ^ 2 + ((α + β + 1 : ℝ) : ℂ) ^ 2) * φ t)
    (hAφ'_lim : Tendsto (fun t : ℝ => ((A α β t : ℝ) : ℂ) * deriv φ t) (𝓝[>] 0) (𝓝 0)) :
    IsJacobiFun α β lam φ := by
  set c : ℂ := lam ^ 2 + ((α + β + 1 : ℝ) : ℂ) ^ 2
  have h2α2 : 0 < 2 * α + 2 := by linarith
  -- Step 1: Continuity of `φ` on `ℝ` (and `[0, 1]`)
  have hφ_cont0 : ContinuousAt φ 0 := by
    rw [Metric.continuousAt_iff, hφ0]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hφ_lim ε hε
    refine ⟨δ, hδ_pos, fun x hx => ?_⟩
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · rw [← heven x]
      exact hδ (neg_pos.mpr hx_neg) (by simpa [Real.dist_eq, abs_neg] using hx)
    · simpa [hφ0] using hε
    · exact hδ hx_pos hx
  have hφ_cont_Icc : ContinuousOn φ (Icc 0 1) := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hφ_cont0.continuousWithinAt
    · exact (hode t ht0).1.continuousAt.continuousWithinAt
  obtain ⟨hAφ_int, hAφ_lim⟩ := integral_A_div_t_A_tendsto hα β hφ_cont_Icc
  -- Step 2: Integral identity `A(t) * φ'(t) = -c * ∫_0^t A(s) φ(s) ds` for `t ∈ (0, 1]`
  have hAφ'_eq : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ((A α β t : ℝ) : ℂ) * deriv φ t = -c * ∫ s in (0 : ℝ)..t, ((A α β s : ℝ) : ℂ) * φ s := by
    intro t ht ht1
    have hderiv : ∀ s : ℝ, 0 < s → HasDerivAt (fun x => ((A α β x : ℝ) : ℂ) * deriv φ x)
        (-c * (((A α β s : ℝ) : ℂ) * φ s)) s := fun s hs => by
      have hA_d : HasDerivAt (fun x => ((A α β x : ℝ) : ℂ)) ((deriv (A α β) s : ℝ) : ℂ) s := by
        rw [(hasDerivAt_A α β hs).deriv]; exact (hasDerivAt_A α β hs).ofReal_comp
      refine (hA_d.mul (hode s hs).2.1.hasDerivAt).congr_deriv ?_
      have hode_s := (hode s hs).2.2
      have hAs_ne : ((A α β s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (A_pos α β hs))
      have h1 : ((A α β s : ℝ) : ℂ) * (deriv (deriv φ) s + ((deriv (A α β) s / A α β s : ℝ) : ℂ) * deriv φ s) =
          ((A α β s : ℝ) : ℂ) * (-c * φ s) := congrArg (((A α β s : ℝ) : ℂ) * ·) hode_s
      push_cast at h1 ⊢
      field_simp [hAs_ne] at h1
      linear_combination h1
    have hftc : ∀ ε : ℝ, 0 < ε → ε < t →
        ((A α β t : ℝ) : ℂ) * deriv φ t - ((A α β ε : ℝ) : ℂ) * deriv φ ε =
          -c * ∫ s in ε..t, ((A α β s : ℝ) : ℂ) * φ s := by
      intro ε hε hεt
      have hint_εt : IntervalIntegrable (fun s => -c * (((A α β s : ℝ) : ℂ) * φ s)) volume ε t :=
        (intervalIntegrable_of_Ioc (le_of_lt hεt) ((hAφ_int t ht ht1).mono_set (Ioc_subset_Ioc_left (le_of_lt hε)))).const_mul (-c)
      rw [← intervalIntegral.integral_const_mul]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hderiv s (by rw [Set.uIcc_of_le (le_of_lt hεt)] at hs; linarith [hs.1])) hint_εt).symm
    have hlim_l : Tendsto (fun ε : ℝ => ((A α β t : ℝ) : ℂ) * deriv φ t - ((A α β ε : ℝ) : ℂ) * deriv φ ε)
        (𝓝[>] 0) (𝓝 (((A α β t : ℝ) : ℂ) * deriv φ t)) := by
      simpa using tendsto_const_nhds.sub hAφ'_lim
    have hlim_r : Tendsto (fun ε : ℝ => -c * ∫ s in ε..t, ((A α β s : ℝ) : ℂ) * φ s)
        (𝓝[>] 0) (𝓝 (-c * ∫ s in (0 : ℝ)..t, ((A α β s : ℝ) : ℂ) * φ s)) := by
      have hi_u : IntegrableOn (fun s => ((A α β s : ℝ) : ℂ) * φ s) (Set.uIcc 0 t) volume := by
        rw [Set.uIcc_of_le (le_of_lt ht), integrableOn_Icc_iff_integrableOn_Ioc]; exact hAφ_int t ht ht1
      have hc := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t) hi_u
      rw [Set.uIcc_of_le (le_of_lt ht)] at hc
      have h0 : Tendsto (fun ε : ℝ => ∫ s in (0 : ℝ)..ε, ((A α β s : ℝ) : ℂ) * φ s) (𝓝[>] 0) (𝓝 0) := by
        have h1 := (hc 0 ⟨le_rfl, le_of_lt ht⟩).mono_left (nhdsWithin_mono 0 (s := Ioo 0 t) fun x hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
        rw [nhdsWithin_Ioo_eq_nhdsGT ht] at h1
        simpa using h1
      have hsub : Tendsto (fun ε : ℝ => ∫ s in ε..t, ((A α β s : ℝ) : ℂ) * φ s) (𝓝[>] 0)
          (𝓝 (∫ s in (0 : ℝ)..t, ((A α β s : ℝ) : ℂ) * φ s)) := by
        have h1 := tendsto_const_nhds (x := ∫ s in (0 : ℝ)..t, ((A α β s : ℝ) : ℂ) * φ s) |>.sub h0
        rw [sub_zero] at h1
        refine h1.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
        have hi0ε : IntervalIntegrable (fun s => ((A α β s : ℝ) : ℂ) * φ s) volume 0 ε :=
          intervalIntegrable_of_Ioc (le_of_lt hε.1) ((hAφ_int t ht ht1).mono_set (Ioc_subset_Ioc_right (le_of_lt hε.2)))
        have hiεt : IntervalIntegrable (fun s => ((A α β s : ℝ) : ℂ) * φ s) volume ε t :=
          intervalIntegrable_of_Ioc (le_of_lt hε.2) ((hAφ_int t ht ht1).mono_set (Ioc_subset_Ioc_left (le_of_lt hε.1)))
        linear_combination -(intervalIntegral.integral_add_adjacent_intervals hi0ε hiεt)
      exact tendsto_const_nhds.mul hsub
    have hev : (fun ε : ℝ => ((A α β t : ℝ) : ℂ) * deriv φ t - ((A α β ε : ℝ) : ℂ) * deriv φ ε) =ᶠ[𝓝[>] 0]
        (fun ε : ℝ => -c * ∫ s in ε..t, ((A α β s : ℝ) : ℂ) * φ s) := by
      filter_upwards [Ioo_mem_nhdsGT ht] with ε hε; exact hftc ε hε.1 hε.2
    exact tendsto_nhds_unique hlim_l (hlim_r.congr' hev.symm)
  -- Step 3: `deriv φ t / t → -c / (2α + 2)` as `t → 0⁺`
  have hslope_pos : Tendsto (fun t : ℝ => deriv φ t / (t : ℂ)) (𝓝[>] 0) (𝓝 (-c / ((2 * α + 2 : ℝ) : ℂ))) := by
    have h1 := (tendsto_const_nhds (x := -c)).mul hAφ_lim
    rw [hφ0] at h1
    have h2 : -c * (1 / ((2 * α + 2 : ℝ) : ℂ)) = -c / ((2 * α + 2 : ℝ) : ℂ) := by ring
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hAt_ne : ((A α β t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (A_pos α β ht.1))
    have htc_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)
    have heq := hAφ'_eq t ht.1 (le_of_lt ht.2)
    rw [Complex.ofReal_mul, ← mul_div_assoc, ← heq]
    field_simp [hAt_ne, htc_ne]
  have hφ'_lim_pos : Tendsto (deriv φ) (𝓝[>] 0) (𝓝 0) := by
    have h1 := hslope_pos.mul (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simp only [Complex.ofReal_zero, mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (mem_Ioi.mp ht)))
  -- Step 4: Evenness gives `φ` differentiable on `ℝ \ {0}` with `deriv φ (-t) = -deriv φ t` and `deriv² φ (-t) = deriv² φ t`
  have hφ_d1_neg : ∀ t : ℝ, t < 0 → HasDerivAt φ (-deriv φ (-t)) t := fun t ht => by
    have h1 := ((hode (-t) (neg_pos.mpr ht)).1.hasDerivAt.scomp t (hasDerivAt_neg t))
    have heq : φ ∘ (fun x : ℝ => -x) = φ := funext heven
    rw [heq] at h1
    simpa using h1
  have hφ'_odd : ∀ t : ℝ, t ≠ 0 → deriv φ (-t) = -deriv φ t := fun t ht => by
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · have := (hφ_d1_neg t hneg).deriv; linear_combination this
    · exact (hφ_d1_neg (-t) (neg_lt_zero.mpr hpos)).deriv.trans (by simp)
  have hφ_d2_neg : ∀ t : ℝ, t < 0 → HasDerivAt (deriv φ) (deriv (deriv φ) (-t)) t := fun t ht => by
    have h1 := ((hode (-t) (neg_pos.mpr ht)).2.1.hasDerivAt.scomp t (hasDerivAt_neg t)).neg
    have hev : deriv φ =ᶠ[𝓝 t] -(deriv φ ∘ fun x : ℝ => -x) := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      simp only [Pi.neg_apply, Function.comp_apply]
      rw [hφ'_odd x (ne_of_lt hx), neg_neg]
    exact (h1.congr_of_eventuallyEq hev).congr_deriv (by simp)
  -- Step 5: `HasDerivAt φ 0 0` (so `deriv φ 0 = 0`)
  have hφ_d0 : HasDerivAt φ 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hφ'_lim_pos (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun t ht_ne ht_lt => ?_⟩
    rw [Real.dist_eq, sub_zero] at ht_lt
    have hbd_pos : ∀ x : ℝ, 0 < x → x < δ → ‖φ x - φ 0‖ ≤ (ε / 2) * x := by
      intro x hx0 hxδ
      have hlim_a : Tendsto (fun a : ℝ => ‖φ x - φ a‖) (𝓝[>] 0) (𝓝 ‖φ x - φ 0‖) :=
        ((tendsto_const_nhds.sub hφ_cont0.tendsto).norm).mono_left nhdsWithin_le_nhds
      have hlim_r : Tendsto (fun a : ℝ => (ε / 2) * (x - a)) (𝓝[>] 0) (𝓝 ((ε / 2) * x)) := by
        have hid : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
          (continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        have h := (tendsto_const_nhds (x := ε / 2)).mul ((tendsto_const_nhds (x := x)).sub hid)
        simpa [sub_zero] using h
      refine le_of_tendsto_of_tendsto hlim_a hlim_r ?_
      filter_upwards [Ioo_mem_nhdsGT hx0] with a ha
      have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ) (f' := deriv φ) (C := ε / 2)
        (fun y hy => (hode y (lt_of_lt_of_le ha.1 hy.1)).1.hasDerivAt.hasDerivWithinAt)
        (fun y hy => by
          have hy0 : 0 < y := lt_of_lt_of_le ha.1 hy.1
          have hyδ : dist y 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hy0]; linarith [hy.2]
          simpa [dist_zero_right] using le_of_lt (hδ hy0 hyδ))
        (convex_Icc a x) ⟨le_rfl, le_of_lt ha.2⟩ ⟨le_of_lt ha.2, le_rfl⟩
      simpa [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ha.2)] using hle
    have hbd_all : ‖φ t - φ 0‖ ≤ (ε / 2) * |t| := by
      rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp ht_ne) with ht_neg | ht_pos
      · rw [← heven t, abs_of_neg ht_neg]
        exact hbd_pos (-t) (neg_pos.mpr ht_neg) (by rwa [abs_of_neg ht_neg] at ht_lt)
      · rw [abs_of_pos ht_pos]
        exact hbd_pos t ht_pos (by rwa [abs_of_pos ht_pos] at ht_lt)
    rw [dist_zero_right, zero_add, norm_smul, Real.norm_eq_abs, abs_inv]
    have ht_abs_pos : 0 < |t| := abs_pos.mpr (mem_compl_singleton_iff.mp ht_ne)
    calc |t|⁻¹ * ‖φ t - φ 0‖ ≤ |t|⁻¹ * ((ε / 2) * |t|) := mul_le_mul_of_nonneg_left hbd_all (by positivity)
      _ = ε / 2 := by field_simp [ne_of_gt ht_abs_pos]
      _ < ε := half_lt_self hε
  have hφ'_0 : deriv φ 0 = 0 := hφ_d0.deriv
  -- Step 6: `HasDerivAt (deriv φ) (-c / (2α + 2)) 0`
  have hφ''_0 : HasDerivAt (deriv φ) (-c / ((2 * α + 2 : ℝ) : ℂ)) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope_pos ε hε
    refine ⟨δ, hδ_pos, fun t ht_ne ht_lt => ?_⟩
    rw [zero_add, hφ'_0, sub_zero]
    have hsmul : t⁻¹ • deriv φ t = deriv φ t / (t : ℂ) := by
      rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
    rw [hsmul]
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp ht_ne) with ht_neg | ht_pos
    · have heq : deriv φ t / (t : ℂ) = deriv φ (-t) / ((-t : ℝ) : ℂ) := by
        rw [hφ'_odd t (ne_of_lt ht_neg), Complex.ofReal_neg, neg_div_neg_eq]
      rw [heq]
      exact hδ (neg_pos.mpr ht_neg) (by simpa [Real.dist_eq, abs_neg] using ht_lt)
    · exact hδ ht_pos ht_lt
  -- Step 7: Continuity of `deriv (deriv φ)` on `ℝ`
  have hφ''_lim_pos : Tendsto (deriv (deriv φ)) (𝓝[>] 0) (𝓝 (-c / ((2 * α + 2 : ℝ) : ℂ))) := by
    have htA_lim : Tendsto (fun t : ℝ => t * (deriv (A α β) t / A α β t)) (𝓝[>] 0) (𝓝 (2 * α + 1)) := by
      have h1 : Tendsto (fun t : ℝ => (2 * α + 1) * (Real.cosh t / (Real.sinh t / t)) +
          (2 * β + 1) * (t * (Real.sinh t / Real.cosh t))) (𝓝[>] 0) (𝓝 (2 * α + 1)) := by
        have ha := (tendsto_const_nhds (x := (2 * α + 1 : ℝ))).mul
          ((Real.continuous_cosh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div tendsto_sinh_div_zero one_ne_zero)
        have hb : Tendsto (fun t : ℝ => (2 * β + 1) * (t * (Real.sinh t / Real.cosh t))) (𝓝[>] 0) (𝓝 0) := by
          have h := (tendsto_const_nhds (x := (2 * β + 1 : ℝ))).mul
            (((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).mul
              (((Real.continuous_sinh.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).div
                ((Real.continuous_cosh.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) (by simp [Real.cosh_zero])))
          simpa [Real.cosh_zero, Real.sinh_zero] using h
        simpa [Real.cosh_zero, Real.sinh_zero] using ha.add hb
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      rw [(hasDerivAt_A α β ht0).deriv, mul_div_cancel_right₀ _ (ne_of_gt (A_pos α β ht0))]
      field_simp [ne_of_gt ht0, ne_of_gt (Real.sinh_pos_iff.mpr ht0), ne_of_gt (Real.cosh_pos t)]
    have hcomb := ((tendsto_const_nhds (x := -c)).mul hφ_lim).sub
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp htA_lim).mul hslope_pos)
    have hval : -c * 1 - ((2 * α + 1 : ℝ) : ℂ) * (-c / ((2 * α + 2 : ℝ) : ℂ)) = -c / ((2 * α + 2 : ℝ) : ℂ) := by
      have hne : ((2 * α + 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h2α2)
      rw [eq_div_iff hne, sub_mul, mul_assoc ((2 * α + 1 : ℝ) : ℂ), div_mul_cancel₀ _ hne]
      push_cast; ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hode_t := (hode t ht0).2.2
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
    dsimp only [Function.comp_apply]
    have hmul : (((t * (deriv (A α β) t / A α β t) : ℝ) : ℂ)) * (deriv φ t / (t : ℂ)) =
        ((deriv (A α β) t / A α β t : ℝ) : ℂ) * deriv φ t := by
      rw [Complex.ofReal_mul]; field_simp [htc]
    rw [hmul]; linear_combination -hode_t
  have hφ''_cont_pos : ContinuousOn (deriv (deriv φ)) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hA_ratio_cont : ContinuousAt (fun x : ℝ => ((deriv (A α β) x / A α β x : ℝ) : ℂ)) t := by
      have hev : (fun x : ℝ => deriv (A α β) x / A α β x) =ᶠ[𝓝 t]
          fun x => (2 * α + 1) * (Real.cosh x / Real.sinh x) + (2 * β + 1) * (Real.sinh x / Real.cosh x) := by
        filter_upwards [Ioi_mem_nhds ht0] with x hx
        rw [(hasDerivAt_A α β hx).deriv, mul_div_cancel_right₀ _ (ne_of_gt (A_pos α β hx))]
      have hc : ContinuousAt (fun x => (2 * α + 1) * (Real.cosh x / Real.sinh x) +
          (2 * β + 1) * (Real.sinh x / Real.cosh x)) t :=
        (continuousAt_const.mul (Real.continuous_cosh.continuousAt.div Real.continuous_sinh.continuousAt
          (ne_of_gt (Real.sinh_pos_iff.mpr ht0)))).add
        (continuousAt_const.mul (Real.continuous_sinh.continuousAt.div Real.continuous_cosh.continuousAt
          (ne_of_gt (Real.cosh_pos t))))
      exact Complex.continuous_ofReal.continuousAt.comp (hc.congr hev.symm)
    have hev : deriv (deriv φ) =ᶠ[𝓝 t] fun x => -c * φ x - ((deriv (A α β) x / A α β x : ℝ) : ℂ) * deriv φ x := by
      filter_upwards [Ioi_mem_nhds ht0] with x hx
      linear_combination (hode x hx).2.2
    exact (((continuousAt_const.mul (hode t ht0).1.continuousAt).sub
      (hA_ratio_cont.mul (hode t ht0).2.1.continuousAt)).congr hev.symm).continuousWithinAt
  have hφ''_cont : Continuous (deriv (deriv φ)) := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have hev : deriv (deriv φ) =ᶠ[𝓝 t] fun x => deriv (deriv φ) (-x) := by
        filter_upwards [Iio_mem_nhds ht_neg] with x hx
        exact (hφ_d2_neg x hx).deriv
      exact ((hφ''_cont_pos.continuousAt (Ioi_mem_nhds (neg_pos.mpr ht_neg))).comp continuous_neg.continuousAt).congr hev.symm
    · rw [Metric.continuousAt_iff, hφ''_0.deriv]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hφ''_lim_pos ε hε
      refine ⟨δ, hδ_pos, fun x hx => ?_⟩
      rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
      · rw [(hφ_d2_neg x hx_neg).deriv]
        exact hδ (neg_pos.mpr hx_neg) (by simpa [Real.dist_eq, abs_neg] using hx)
      · simpa [hφ''_0.deriv] using hε
      · exact hδ hx_pos hx
    · exact hφ''_cont_pos.continuousAt (Ioi_mem_nhds ht_pos)
  -- Step 8: Assemble `ContDiff ℝ 2 φ` and `IsJacobiFun α β lam φ`
  have hφ_diff : Differentiable ℝ φ := fun t => by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact (hφ_d1_neg t ht).differentiableAt
    · exact hφ_d0.differentiableAt
    · exact (hode t ht).1
  have hφ'_diff : Differentiable ℝ (deriv φ) := fun t => by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact (hφ_d2_neg t ht).differentiableAt
    · exact hφ''_0.differentiableAt
    · exact (hode t ht).2.1
  have hcd2 : ContDiff ℝ 2 φ := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨hφ_diff, fun h => by simp at h, ?_⟩
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
    exact ⟨hφ'_diff, fun h => by simp at h, contDiff_zero.mpr hφ''_cont⟩
  exact ⟨hcd2, heven, hφ0, hφ'_0, fun t ht => (hode t ht).2.2⟩

/-- Small-`t` vanishing limits for a Brandolini–Gigante remainder `R, R'`. -/
lemma remainder_small_t_limits {α : ℝ} (hα : -1 < α) (β : ℤ) (M : ℕ) {lam : ℂ} (hlam : lam ≠ 0)
    {C : ℝ} (hC_pos : 0 < C) {R R' : ℝ → ℂ}
    (hRbd : ∀ t : ℝ, 0 < t →
      let Θ := Real.exp ((C / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|)
      let blt := bracket (‖lam‖ * t)
      let bt := bracket t
      if α ≠ 0 then
        ‖R t‖ ≤ C * (blt ^ (α + (M : ℝ) + 3 / 2) * bt ^ (M + 1) /
            ‖lam‖ ^ (α + 3 / 2 + (M : ℝ))) * Real.exp (|lam.im| * t) * Θ ∧
        ‖R' t‖ ≤ C * (blt ^ (α + (M : ℝ) + 1 / 2) * bt ^ (M + 1) /
            ‖lam‖ ^ (α + 1 / 2 + (M : ℝ))) * Real.exp (|lam.im| * t) * Θ
      else
        ‖R t‖ ≤ C * (blt ^ ((M : ℝ) + 3 / 2) * bt ^ (M + 1) * Real.log (2 / blt) /
            ‖lam‖ ^ ((3 / 2 : ℝ) + (M : ℝ))) * Real.exp (|lam.im| * t) * Θ ∧
        ‖R' t‖ ≤ C * (blt ^ ((M : ℝ) + 1 / 2) * bt ^ (M + 1) * Real.log (2 / blt) /
            ‖lam‖ ^ ((1 / 2 : ℝ) + (M : ℝ))) * Real.exp (|lam.im| * t) * Θ) :
    Tendsto (fun t : ℝ => R t / ((t ^ (α + 1 / 2) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t : ℝ => ((t ^ (α + 1 / 2) : ℝ) : ℂ) * R' t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t : ℝ => ((t ^ (α - 1 / 2) : ℝ) : ℂ) * R t) (𝓝[>] 0) (𝓝 0) := by
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  have hΘ_bd : ∃ KΘ : ℝ, 0 < KΘ ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      Real.exp (|lam.im| * t) * Real.exp ((C / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|) ≤ KΘ := by
    have hG_cont : ContinuousOn (fun v : ℝ => |G α (β : ℝ) v|) (Icc 0 1) := by
      have hc : ContinuousOn (fun v : ℝ => Gc α (β : ℝ) (v : ℂ)) (Icc 0 1) :=
        (differentiableOn_Gc α (β : ℝ)).continuousOn.comp Complex.continuous_ofReal.continuousOn fun v _ => mem_strip_of_real v
      exact (continuous_norm.comp_continuousOn hc).congr fun v _ => by
        simp only [Function.comp_apply, Gc_ofReal, Complex.norm_real, Real.norm_eq_abs]
    refine ⟨Real.exp (|lam.im|) * Real.exp ((C / ‖lam‖) * ∫ v in (0 : ℝ)..1, |G α (β : ℝ) v|), by positivity, fun t ht ht1 => ?_⟩
    have h1 : |lam.im| * t ≤ |lam.im| := by nlinarith [abs_nonneg lam.im]
    have h2 : ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v| ≤ ∫ v in (0 : ℝ)..1, |G α (β : ℝ) v| := by
      rw [intervalIntegral.integral_of_le (le_of_lt ht), intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_mono_set (hG_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall (Ioc_subset_Ioc_right ht1))
    exact mul_le_mul (Real.exp_le_exp.mpr h1) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 (by positivity)))
      (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
  obtain ⟨KΘ, hKΘ_pos, hKΘ⟩ := hΘ_bd
  have hlog_bd : ∀ x : ℝ, 0 < x → Real.log (2 / x) ≤ 2 * (2 / x) ^ (1 / 2 : ℝ) := fun x hx => by
    have h1 : Real.log ((2 / x) ^ (1 / 2 : ℝ)) ≤ (2 / x) ^ (1 / 2 : ℝ) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (div_pos two_pos hx) _)).trans (by linarith)
    rw [Real.log_rpow (div_pos two_pos hx)] at h1; linarith
  have hbr_le_self : ∀ x : ℝ, 0 < x → bracket x ≤ x := fun x hx => by
    simp only [bracket, abs_of_pos hx]; exact div_le_self (le_of_lt hx) (by linarith)
  have hbr_ge_half : ∀ x : ℝ, 0 < x → x ≤ 1 → x / 2 ≤ bracket x := fun x hx hx1 => by
    simp only [bracket, abs_of_pos hx]; rw [div_le_div_iff₀ two_pos (by linarith)]; nlinarith
  have htend_rpow : ∀ q : ℝ, 0 < q → Tendsto (fun t : ℝ => t ^ q) (𝓝[>] 0) (𝓝 0) := fun q hq => by
    simpa [Real.zero_rpow (ne_of_gt hq)] using
      (Real.continuousAt_rpow_const 0 q (Or.inr (le_of_lt hq))).tendsto.mono_left nhdsWithin_le_nhds
  have h3 : ∀ (eR : ℝ) (heR_pos : 0 < eR + α + (M : ℝ) + 3 / 2 + (M : ℝ) + 1)
      (heR0 : α = 0 → 0 < eR + (M : ℝ) + 3 / 2 + (M : ℝ) + 1 - 1 / 2),
      Tendsto (fun t : ℝ => ((t ^ eR : ℝ) : ℂ) * R t) (𝓝[>] 0) (𝓝 0) := by
      intro eR heR_pos heR0
      by_cases hα0 : α ≠ 0
      · set q : ℝ := eR + α + (M : ℝ) + 3 / 2 + (M : ℝ) + 1
        set K : ℝ := C * (‖lam‖ ^ (α + (M : ℝ) + 3 / 2) / ‖lam‖ ^ (α + 3 / 2 + (M : ℝ))) * KΘ
        refine squeeze_zero_norm' (a := fun t => K * t ^ q) ?_ (by simpa using (tendsto_const_nhds (x := K)).mul (htend_rpow q heR_pos))
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have hbd := (hRbd t ht.1); simp only [ne_eq, hα0, not_false_eq_true, ↓reduceIte] at hbd
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
        have h1 : bracket (‖lam‖ * t) ^ (α + (M : ℝ) + 3 / 2) ≤ (‖lam‖ * t) ^ (α + (M : ℝ) + 3 / 2) :=
          Real.rpow_le_rpow (bracket_nonneg _) (hbr_le_self _ (mul_pos hlam_pos ht.1)) (by linarith [Nat.cast_nonneg (α := ℝ) M])
        have h2 : bracket t ^ (M + 1) ≤ t ^ (M + 1) :=
          pow_le_pow_left₀ (bracket_nonneg _) (hbr_le_self t ht.1) _
        have h3' := hKΘ t ht.1 (le_of_lt ht.2)
        have hpow : t ^ eR * (t ^ (α + (M : ℝ) + 3 / 2) * t ^ (M + 1)) = t ^ q := by
          rw [← Real.rpow_natCast t (M + 1), ← Real.rpow_add ht.1, ← Real.rpow_add ht.1]
          congr 1; simp only [q]; push_cast; ring
        calc t ^ eR * ‖R t‖
            ≤ t ^ eR * (C * ((‖lam‖ * t) ^ (α + (M : ℝ) + 3 / 2) * t ^ (M + 1) /
                ‖lam‖ ^ (α + 3 / 2 + (M : ℝ))) * KΘ) := by
              have hRt := hbd.1
              have hnn1 : 0 ≤ C * (bracket (‖lam‖ * t) ^ (α + (M : ℝ) + 3 / 2) * bracket t ^ (M + 1) /
                  ‖lam‖ ^ (α + 3 / 2 + (M : ℝ))) :=
                mul_nonneg (le_of_lt hC_pos) (div_nonneg (mul_nonneg (Real.rpow_nonneg (bracket_nonneg _) _)
                  (pow_nonneg (bracket_nonneg _) _)) (Real.rpow_nonneg (le_of_lt hlam_pos) _))
              have hstep1 : ‖R t‖ ≤ C * (bracket (‖lam‖ * t) ^ (α + (M : ℝ) + 3 / 2) * bracket t ^ (M + 1) /
                  ‖lam‖ ^ (α + 3 / 2 + (M : ℝ))) * KΘ := by
                refine hRt.trans ?_
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left h3' hnn1
              have hstep2 : C * (bracket (‖lam‖ * t) ^ (α + (M : ℝ) + 3 / 2) * bracket t ^ (M + 1) /
                  ‖lam‖ ^ (α + 3 / 2 + (M : ℝ))) * KΘ ≤
                  C * ((‖lam‖ * t) ^ (α + (M : ℝ) + 3 / 2) * t ^ (M + 1) /
                  ‖lam‖ ^ (α + 3 / 2 + (M : ℝ))) * KΘ := by
                have hprod : bracket (‖lam‖ * t) ^ (α + (M : ℝ) + 3 / 2) * bracket t ^ (M + 1) ≤
                    (‖lam‖ * t) ^ (α + (M : ℝ) + 3 / 2) * t ^ (M + 1) :=
                  mul_le_mul h1 h2 (pow_nonneg (bracket_nonneg _) _) (Real.rpow_nonneg (le_of_lt (mul_pos hlam_pos ht.1)) _)
                have hdiv := div_le_div_of_nonneg_right hprod (Real.rpow_nonneg (le_of_lt hlam_pos) (α + 3 / 2 + (M : ℝ)))
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (le_of_lt hC_pos)) (le_of_lt hKΘ_pos)
              exact mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (Real.rpow_nonneg (le_of_lt ht.1) _)
          _ = K * (t ^ eR * (t ^ (α + (M : ℝ) + 3 / 2) * t ^ (M + 1))) := by
              rw [Real.mul_rpow (le_of_lt hlam_pos) (le_of_lt ht.1)]; simp only [K]; ring
          _ = K * t ^ q := by rw [hpow]
      · push Not at hα0; subst hα0
        set q : ℝ := eR + (M : ℝ) + 3 / 2 + (M : ℝ) + 1 - 1 / 2
        have hq_pos : 0 < q := heR0 rfl
        set K : ℝ := C * (‖lam‖ ^ ((M : ℝ) + 3 / 2) * (2 * (4 / ‖lam‖) ^ (1 / 2 : ℝ)) /
            ‖lam‖ ^ ((3 / 2 : ℝ) + (M : ℝ))) * KΘ
        refine squeeze_zero_norm' (a := fun t => K * t ^ q) ?_ (by simpa using (tendsto_const_nhds (x := K)).mul (htend_rpow q hq_pos))
        filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (inv_pos.mpr hlam_pos))] with t ht
        have ht1 : t ≤ 1 := le_of_lt (lt_of_lt_of_le ht.2 (min_le_left _ _))
        have hlt1 : ‖lam‖ * t ≤ 1 := by
          have := lt_of_lt_of_le ht.2 (min_le_right _ _)
          rw [← mul_inv_cancel₀ (ne_of_gt hlam_pos)]
          exact mul_le_mul_of_nonneg_left (le_of_lt this) (le_of_lt hlam_pos)
        have hbd := (hRbd t ht.1); simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hbd
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
        have h1 : bracket (‖lam‖ * t) ^ ((M : ℝ) + 3 / 2) ≤ (‖lam‖ * t) ^ ((M : ℝ) + 3 / 2) :=
          Real.rpow_le_rpow (bracket_nonneg _) (hbr_le_self _ (mul_pos hlam_pos ht.1)) (by positivity)
        have h2 : bracket t ^ (M + 1) ≤ t ^ (M + 1) :=
          pow_le_pow_left₀ (bracket_nonneg _) (hbr_le_self t ht.1) _
        have hlog : Real.log (2 / bracket (‖lam‖ * t)) ≤ 2 * (4 / ‖lam‖) ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by
          have ht0 : 0 < t := ht.1
          have hbr_ge := hbr_ge_half (‖lam‖ * t) (mul_pos hlam_pos ht0) hlt1
          have hdiv : 2 / bracket (‖lam‖ * t) ≤ (4 / ‖lam‖) * t⁻¹ := by
            rw [div_le_iff₀ (bracket_pos (ne_of_gt (mul_pos hlam_pos ht0)))]
            calc (2 : ℝ) = (4 / ‖lam‖) * t⁻¹ * (‖lam‖ * t / 2) := by field_simp [ne_of_gt hlam_pos, ne_of_gt ht0]; ring
              _ ≤ (4 / ‖lam‖) * t⁻¹ * bracket (‖lam‖ * t) := mul_le_mul_of_nonneg_left hbr_ge (by positivity)
          calc Real.log (2 / bracket (‖lam‖ * t))
              ≤ 2 * (2 / bracket (‖lam‖ * t)) ^ (1 / 2 : ℝ) := hlog_bd _ (bracket_pos (ne_of_gt (mul_pos hlam_pos ht.1)))
            _ ≤ 2 * ((4 / ‖lam‖) * t⁻¹) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (le_of_lt (div_pos two_pos (bracket_pos (ne_of_gt (mul_pos hlam_pos ht.1))))) hdiv (by norm_num)) zero_le_two
            _ = 2 * (4 / ‖lam‖) ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by
                have h4lam : 0 ≤ 4 / ‖lam‖ := by positivity
                have ht_inv_nn : 0 ≤ t⁻¹ := inv_nonneg.mpr (le_of_lt ht.1)
                rw [Real.mul_rpow h4lam ht_inv_nn, Real.inv_rpow (le_of_lt ht.1),
                  ← Real.rpow_neg (le_of_lt ht.1)]; ring
        have h3' := hKΘ t ht.1 ht1
        have hlog_nn : 0 ≤ Real.log (2 / bracket (‖lam‖ * t)) :=
          Real.log_nonneg (by rw [le_div_iff₀ (bracket_pos (ne_of_gt (mul_pos hlam_pos ht.1)))]; linarith [bracket_le_one (‖lam‖ * t)])
        have hpow : t ^ eR * (t ^ ((M : ℝ) + 3 / 2) * t ^ (M + 1) * t ^ (-(1 / 2 : ℝ))) = t ^ q := by
          rw [← Real.rpow_natCast t (M + 1), ← Real.rpow_add ht.1, ← Real.rpow_add ht.1, ← Real.rpow_add ht.1]
          congr 1; simp only [q]; push_cast; ring
        calc t ^ eR * ‖R t‖
            ≤ t ^ eR * (C * ((‖lam‖ * t) ^ ((M : ℝ) + 3 / 2) * t ^ (M + 1) *
                (2 * (4 / ‖lam‖) ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) /
                ‖lam‖ ^ ((3 / 2 : ℝ) + (M : ℝ))) * KΘ) := by
              have hRt := hbd.1
              have hstep1 : ‖R t‖ ≤ C * (bracket (‖lam‖ * t) ^ ((M : ℝ) + 3 / 2) * bracket t ^ (M + 1) *
                  Real.log (2 / bracket (‖lam‖ * t)) / ‖lam‖ ^ ((3 / 2 : ℝ) + (M : ℝ))) * KΘ := by
                refine hRt.trans ?_
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left h3' (mul_nonneg (le_of_lt hC_pos)
                  (div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (bracket_nonneg _) _)
                    (pow_nonneg (bracket_nonneg _) _)) hlog_nn) (Real.rpow_nonneg (le_of_lt hlam_pos) _)))
              have hstep2 : C * (bracket (‖lam‖ * t) ^ ((M : ℝ) + 3 / 2) * bracket t ^ (M + 1) *
                  Real.log (2 / bracket (‖lam‖ * t)) / ‖lam‖ ^ ((3 / 2 : ℝ) + (M : ℝ))) * KΘ ≤
                  C * ((‖lam‖ * t) ^ ((M : ℝ) + 3 / 2) * t ^ (M + 1) *
                  (2 * (4 / ‖lam‖) ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) / ‖lam‖ ^ ((3 / 2 : ℝ) + (M : ℝ))) * KΘ := by
                have hp1 := mul_le_mul h1 h2 (pow_nonneg (bracket_nonneg _) _) (Real.rpow_nonneg (le_of_lt (mul_pos hlam_pos ht.1)) _)
                have hp2 := mul_le_mul hp1 hlog hlog_nn (mul_nonneg (Real.rpow_nonneg (le_of_lt (mul_pos hlam_pos ht.1)) _) (pow_nonneg (le_of_lt ht.1) _))
                have hdiv := div_le_div_of_nonneg_right hp2 (Real.rpow_nonneg (le_of_lt hlam_pos) ((3 / 2 : ℝ) + (M : ℝ)))
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (le_of_lt hC_pos)) (le_of_lt hKΘ_pos)
              exact mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (Real.rpow_nonneg (le_of_lt ht.1) _)
          _ = K * (t ^ eR * (t ^ ((M : ℝ) + 3 / 2) * t ^ (M + 1) * t ^ (-(1 / 2 : ℝ)))) := by
              rw [Real.mul_rpow (le_of_lt hlam_pos) (le_of_lt ht.1)]; simp only [K]; ring
          _ = K * t ^ q := by rw [hpow]
  have hR'_tend : Tendsto (fun t : ℝ => ((t ^ (α + 1 / 2) : ℝ) : ℂ) * R' t) (𝓝[>] 0) (𝓝 0) := by
    by_cases hα0 : α ≠ 0
    · set q : ℝ := 2 * α + 2 * (M : ℝ) + 2
      have hq_pos : 0 < q := by linarith [Nat.cast_nonneg (α := ℝ) M]
      have hbr_bd : ∀ t : ℝ, 0 < t → ‖lam‖ * t ≤ 1 →
          bracket (‖lam‖ * t) ^ (α + (M : ℝ) + 1 / 2) ≤ max 1 (2 ^ (-(α + (M : ℝ) + 1 / 2))) * (‖lam‖ * t) ^ (α + (M : ℝ) + 1 / 2) := by
        intro t ht hlt1
        by_cases hexp : 0 ≤ α + (M : ℝ) + 1 / 2
        · exact (Real.rpow_le_rpow (bracket_nonneg _) (hbr_le_self _ (mul_pos hlam_pos ht)) hexp).trans
            (le_mul_of_one_le_left (Real.rpow_nonneg (le_of_lt (mul_pos hlam_pos ht)) _) (le_max_left _ _))
        · push Not at hexp
          have h1 := Real.rpow_le_rpow_of_nonpos (div_pos (mul_pos hlam_pos ht) two_pos)
            (hbr_ge_half _ (mul_pos hlam_pos ht) hlt1) (le_of_lt hexp)
          have hdiv_eq : (‖lam‖ * t / 2) ^ (α + (M : ℝ) + 1 / 2) =
              2 ^ (-(α + (M : ℝ) + 1 / 2)) * (‖lam‖ * t) ^ (α + (M : ℝ) + 1 / 2) := by
            rw [Real.div_rpow (le_of_lt (mul_pos hlam_pos ht)) zero_le_two,
              Real.rpow_neg zero_le_two, inv_mul_eq_div]
          rw [hdiv_eq] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg (le_of_lt (mul_pos hlam_pos ht)) _))
      set K : ℝ := C * (max 1 (2 ^ (-(α + (M : ℝ) + 1 / 2))) * ‖lam‖ ^ (α + (M : ℝ) + 1 / 2) /
          ‖lam‖ ^ (α + 1 / 2 + (M : ℝ))) * KΘ
      refine squeeze_zero_norm' (a := fun t => K * t ^ q) ?_ (by simpa using (tendsto_const_nhds (x := K)).mul (htend_rpow q hq_pos))
      filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (inv_pos.mpr hlam_pos))] with t ht
      have ht1 : t ≤ 1 := le_of_lt (lt_of_lt_of_le ht.2 (min_le_left _ _))
      have hlt1 : ‖lam‖ * t ≤ 1 := by
        have := lt_of_lt_of_le ht.2 (min_le_right _ _)
        rw [← mul_inv_cancel₀ (ne_of_gt hlam_pos)]
        exact mul_le_mul_of_nonneg_left (le_of_lt this) (le_of_lt hlam_pos)
      have hbd := (hRbd t ht.1); simp only [ne_eq, hα0, not_false_eq_true, ↓reduceIte] at hbd
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
      have h1 := hbr_bd t ht.1 hlt1
      have h2 : bracket t ^ (M + 1) ≤ t ^ (M + 1) := pow_le_pow_left₀ (bracket_nonneg _) (hbr_le_self t ht.1) _
      have h3' := hKΘ t ht.1 ht1
      have hpow : t ^ (α + 1 / 2) * (t ^ (α + (M : ℝ) + 1 / 2) * t ^ (M + 1)) = t ^ q := by
        rw [← Real.rpow_natCast t (M + 1), ← Real.rpow_add ht.1, ← Real.rpow_add ht.1]
        congr 1; simp only [q]; push_cast; ring
      calc t ^ (α + 1 / 2) * ‖R' t‖
          ≤ t ^ (α + 1 / 2) * (C * ((max 1 (2 ^ (-(α + (M : ℝ) + 1 / 2))) * (‖lam‖ * t) ^ (α + (M : ℝ) + 1 / 2)) *
              t ^ (M + 1) / ‖lam‖ ^ (α + 1 / 2 + (M : ℝ))) * KΘ) := by
            have hstep1 : ‖R' t‖ ≤ C * (bracket (‖lam‖ * t) ^ (α + (M : ℝ) + 1 / 2) * bracket t ^ (M + 1) /
                ‖lam‖ ^ (α + 1 / 2 + (M : ℝ))) * KΘ := by
              refine hbd.2.trans ?_
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left h3' (mul_nonneg (le_of_lt hC_pos)
                (div_nonneg (mul_nonneg (Real.rpow_nonneg (bracket_nonneg _) _)
                  (pow_nonneg (bracket_nonneg _) _)) (Real.rpow_nonneg (le_of_lt hlam_pos) _)))
            have hstep2 : C * (bracket (‖lam‖ * t) ^ (α + (M : ℝ) + 1 / 2) * bracket t ^ (M + 1) /
                ‖lam‖ ^ (α + 1 / 2 + (M : ℝ))) * KΘ ≤
                C * ((max 1 (2 ^ (-(α + (M : ℝ) + 1 / 2))) * (‖lam‖ * t) ^ (α + (M : ℝ) + 1 / 2)) *
                t ^ (M + 1) / ‖lam‖ ^ (α + 1 / 2 + (M : ℝ))) * KΘ := by
              have hnn1 : 0 ≤ bracket (‖lam‖ * t) ^ (α + (M : ℝ) + 1 / 2) := Real.rpow_nonneg (bracket_nonneg _) _
              have hnn2 : 0 ≤ max 1 (2 ^ (-(α + (M : ℝ) + 1 / 2))) * (‖lam‖ * t) ^ (α + (M : ℝ) + 1 / 2) :=
                mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg (le_of_lt (mul_pos hlam_pos ht.1)) _)
              have hprod : bracket (‖lam‖ * t) ^ (α + (M : ℝ) + 1 / 2) * bracket t ^ (M + 1) ≤
                  (max 1 (2 ^ (-(α + (M : ℝ) + 1 / 2))) * (‖lam‖ * t) ^ (α + (M : ℝ) + 1 / 2)) * t ^ (M + 1) :=
                mul_le_mul h1 h2 (pow_nonneg (bracket_nonneg _) _) hnn2
              have hdiv : bracket (‖lam‖ * t) ^ (α + (M : ℝ) + 1 / 2) * bracket t ^ (M + 1) / ‖lam‖ ^ (α + 1 / 2 + (M : ℝ)) ≤
                  (max 1 (2 ^ (-(α + (M : ℝ) + 1 / 2))) * (‖lam‖ * t) ^ (α + (M : ℝ) + 1 / 2)) * t ^ (M + 1) / ‖lam‖ ^ (α + 1 / 2 + (M : ℝ)) :=
                div_le_div_of_nonneg_right hprod (Real.rpow_nonneg (le_of_lt hlam_pos) _)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (le_of_lt hC_pos)) (le_of_lt hKΘ_pos)
            exact mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (Real.rpow_nonneg (le_of_lt ht.1) _)
        _ = K * (t ^ (α + 1 / 2) * (t ^ (α + (M : ℝ) + 1 / 2) * t ^ (M + 1))) := by
            rw [Real.mul_rpow (le_of_lt hlam_pos) (le_of_lt ht.1)]; simp only [K]; ring
        _ = K * t ^ q := by rw [hpow]
    · push Not at hα0; subst hα0
      set q : ℝ := 2 * (M : ℝ) + 3 / 2
      have hq_pos : 0 < q := by dsimp only [q]; positivity
      set K : ℝ := C * (‖lam‖ ^ ((M : ℝ) + 1 / 2) * (2 * (4 / ‖lam‖) ^ (1 / 2 : ℝ)) /
          ‖lam‖ ^ ((1 / 2 : ℝ) + (M : ℝ))) * KΘ
      refine squeeze_zero_norm' (a := fun t => K * t ^ q) ?_ (by simpa using (tendsto_const_nhds (x := K)).mul (htend_rpow q hq_pos))
      filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (inv_pos.mpr hlam_pos))] with t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t ≤ 1 := le_of_lt (lt_of_lt_of_le ht.2 (min_le_left _ _))
      have hlt1 : ‖lam‖ * t ≤ 1 := by
        have := lt_of_lt_of_le ht.2 (min_le_right _ _)
        rw [← mul_inv_cancel₀ (ne_of_gt hlam_pos)]
        exact mul_le_mul_of_nonneg_left (le_of_lt this) (le_of_lt hlam_pos)
      have hbd := (hRbd t ht.1); simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hbd
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
      have h1 : bracket (‖lam‖ * t) ^ ((M : ℝ) + 1 / 2) ≤ (‖lam‖ * t) ^ ((M : ℝ) + 1 / 2) :=
        Real.rpow_le_rpow (bracket_nonneg _) (hbr_le_self _ (mul_pos hlam_pos ht.1)) (by positivity)
      have h2 : bracket t ^ (M + 1) ≤ t ^ (M + 1) := pow_le_pow_left₀ (bracket_nonneg _) (hbr_le_self t ht.1) _
      have hlog : Real.log (2 / bracket (‖lam‖ * t)) ≤ 2 * (4 / ‖lam‖) ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by
        have hbr_ge := hbr_ge_half (‖lam‖ * t) (mul_pos hlam_pos ht0) hlt1
        have hdiv : 2 / bracket (‖lam‖ * t) ≤ (4 / ‖lam‖) * t⁻¹ := by
          rw [div_le_iff₀ (bracket_pos (ne_of_gt (mul_pos hlam_pos ht0)))]
          calc (2 : ℝ) = (4 / ‖lam‖) * t⁻¹ * (‖lam‖ * t / 2) := by field_simp [ne_of_gt hlam_pos, ne_of_gt ht0]; ring
            _ ≤ (4 / ‖lam‖) * t⁻¹ * bracket (‖lam‖ * t) := mul_le_mul_of_nonneg_left hbr_ge (by positivity)
        calc Real.log (2 / bracket (‖lam‖ * t))
            ≤ 2 * (2 / bracket (‖lam‖ * t)) ^ (1 / 2 : ℝ) := hlog_bd _ (bracket_pos (ne_of_gt (mul_pos hlam_pos ht.1)))
          _ ≤ 2 * ((4 / ‖lam‖) * t⁻¹) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (le_of_lt (div_pos two_pos (bracket_pos (ne_of_gt (mul_pos hlam_pos ht.1))))) hdiv (by norm_num)) zero_le_two
          _ = 2 * (4 / ‖lam‖) ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by
              have h4lam : 0 ≤ 4 / ‖lam‖ := by positivity
              have ht_inv_nn : 0 ≤ t⁻¹ := inv_nonneg.mpr (le_of_lt ht.1)
              rw [Real.mul_rpow h4lam ht_inv_nn, Real.inv_rpow (le_of_lt ht.1),
                ← Real.rpow_neg (le_of_lt ht.1)]; ring
      have h3' := hKΘ t ht.1 ht1
      have hlog_nn : 0 ≤ Real.log (2 / bracket (‖lam‖ * t)) :=
        Real.log_nonneg (by rw [le_div_iff₀ (bracket_pos (ne_of_gt (mul_pos hlam_pos ht.1)))]; linarith [bracket_le_one (‖lam‖ * t)])
      have hpow : t ^ ((0 : ℝ) + 1 / 2) * (t ^ ((M : ℝ) + 1 / 2) * t ^ (M + 1) * t ^ (-(1 / 2 : ℝ))) = t ^ q := by
        rw [← Real.rpow_natCast t (M + 1), ← Real.rpow_add ht.1, ← Real.rpow_add ht.1, ← Real.rpow_add ht.1]
        congr 1; simp only [q]; push_cast; ring
      calc t ^ ((0 : ℝ) + 1 / 2) * ‖R' t‖
          ≤ t ^ ((0 : ℝ) + 1 / 2) * (C * ((‖lam‖ * t) ^ ((M : ℝ) + 1 / 2) * t ^ (M + 1) *
              (2 * (4 / ‖lam‖) ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) /
              ‖lam‖ ^ ((1 / 2 : ℝ) + (M : ℝ))) * KΘ) := by
            have hstep1 : ‖R' t‖ ≤ C * (bracket (‖lam‖ * t) ^ ((M : ℝ) + 1 / 2) * bracket t ^ (M + 1) *
                Real.log (2 / bracket (‖lam‖ * t)) / ‖lam‖ ^ ((1 / 2 : ℝ) + (M : ℝ))) * KΘ := by
              refine hbd.2.trans ?_
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left h3' (mul_nonneg (le_of_lt hC_pos)
                (div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (bracket_nonneg _) _)
                  (pow_nonneg (bracket_nonneg _) _)) hlog_nn) (Real.rpow_nonneg (le_of_lt hlam_pos) _)))
            have hstep2 : C * (bracket (‖lam‖ * t) ^ ((M : ℝ) + 1 / 2) * bracket t ^ (M + 1) *
                Real.log (2 / bracket (‖lam‖ * t)) / ‖lam‖ ^ ((1 / 2 : ℝ) + (M : ℝ))) * KΘ ≤
                C * ((‖lam‖ * t) ^ ((M : ℝ) + 1 / 2) * t ^ (M + 1) *
                (2 * (4 / ‖lam‖) ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) / ‖lam‖ ^ ((1 / 2 : ℝ) + (M : ℝ))) * KΘ := by
              have hp1 := mul_le_mul h1 h2 (pow_nonneg (bracket_nonneg _) _) (Real.rpow_nonneg (le_of_lt (mul_pos hlam_pos ht.1)) _)
              have hp2 := mul_le_mul hp1 hlog hlog_nn (mul_nonneg (Real.rpow_nonneg (le_of_lt (mul_pos hlam_pos ht.1)) _) (pow_nonneg (le_of_lt ht.1) _))
              have hdiv := div_le_div_of_nonneg_right hp2 (Real.rpow_nonneg (le_of_lt hlam_pos) ((1 / 2 : ℝ) + (M : ℝ)))
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (le_of_lt hC_pos)) (le_of_lt hKΘ_pos)
            exact mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (Real.rpow_nonneg (le_of_lt ht.1) _)
        _ = K * (t ^ ((0 : ℝ) + 1 / 2) * (t ^ ((M : ℝ) + 1 / 2) * t ^ (M + 1) * t ^ (-(1 / 2 : ℝ)))) := by
            rw [Real.mul_rpow (le_of_lt hlam_pos) (le_of_lt ht.1)]; simp only [K]; ring
        _ = K * t ^ q := by rw [hpow]
  refine ⟨?_, hR'_tend, h3 (α - 1 / 2) (by linarith [Nat.cast_nonneg (α := ℝ) M]) (fun h => by subst h; linarith [Nat.cast_nonneg (α := ℝ) M])⟩
  have hneg := h3 (-(α + 1 / 2)) (by linarith [Nat.cast_nonneg (α := ℝ) M]) (fun h => by subst h; linarith [Nat.cast_nonneg (α := ℝ) M])
  refine hneg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.rpow_neg (le_of_lt (mem_Ioi.mp ht)), Complex.ofReal_inv, inv_mul_eq_div]

/-- From `exists_remainder_sol`, construct a Jacobi function `φ` whose `M`-th remainder on `(0, ∞)`
equals `R`. -/
lemma exists_jacobiFun_of_remainder {α : ℝ} (hα : -1 < α) (β : ℤ) (M : ℕ) {lam : ℂ} (hlam : lam ≠ 0)
    {C : ℝ} (hC_pos : 0 < C) {R R' : ℝ → ℂ}
    (hRd1 : ∀ t : ℝ, 0 < t → HasDerivAt R (R' t) t)
    (hRd2 : ∀ t : ℝ, 0 < t → HasDerivAt R'
      ((((α ^ 2 - 1 / 4 : ℝ) : ℂ) / (t : ℂ) ^ 2 - lam ^ 2) * R t +
        Gc α (β : ℝ) (t : ℂ) * R t +
        2 * deriv (aCoeff α (β : ℝ) (M + 1)) (t : ℂ) * eBessel (α + (M : ℝ)) lam t) t)
    (hRbd : ∀ t : ℝ, 0 < t →
      let Θ := Real.exp ((C / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|)
      let blt := bracket (‖lam‖ * t)
      let bt := bracket t
      if α ≠ 0 then
        ‖R t‖ ≤ C * (blt ^ (α + (M : ℝ) + 3 / 2) * bt ^ (M + 1) /
            ‖lam‖ ^ (α + 3 / 2 + (M : ℝ))) * Real.exp (|lam.im| * t) * Θ ∧
        ‖R' t‖ ≤ C * (blt ^ (α + (M : ℝ) + 1 / 2) * bt ^ (M + 1) /
            ‖lam‖ ^ (α + 1 / 2 + (M : ℝ))) * Real.exp (|lam.im| * t) * Θ
      else
        ‖R t‖ ≤ C * (blt ^ ((M : ℝ) + 3 / 2) * bt ^ (M + 1) * Real.log (2 / blt) /
            ‖lam‖ ^ ((3 / 2 : ℝ) + (M : ℝ))) * Real.exp (|lam.im| * t) * Θ ∧
        ‖R' t‖ ≤ C * (blt ^ ((M : ℝ) + 1 / 2) * bt ^ (M + 1) * Real.log (2 / blt) /
            ‖lam‖ ^ ((1 / 2 : ℝ) + (M : ℝ))) * Real.exp (|lam.im| * t) * Θ) :
    ∃ φ : ℝ → ℂ, IsJacobiFun α (β : ℝ) lam φ ∧
      ∀ t : ℝ, 0 < t → remainder α (β : ℝ) (aCoeff α (β : ℝ)) M lam φ t = R t := by
  let v : ℝ → ℂ := fun t => vSum α (β : ℝ) M lam t + R t
  let v' : ℝ → ℂ := fun t => deriv (vSum α (β : ℝ) M lam) t + R' t
  let φ : ℝ → ℂ := fun t => if t = 0 then 1 else v |t| / ((Real.sqrt (A α (β : ℝ) |t|) : ℝ) : ℂ)
  obtain ⟨hvS1, hvS2⟩ := vSum_ode hα (β : ℝ) M lam
  have hv1 : ∀ t : ℝ, 0 < t → HasDerivAt v (v' t) t := fun t ht => (hvS1 t ht).add (hRd1 t ht)
  have hv2 : ∀ t : ℝ, 0 < t → HasDerivAt v'
      ((((α ^ 2 - 1 / 4 : ℝ) : ℂ) / (t : ℂ) ^ 2 - lam ^ 2 + Gc α (β : ℝ) (t : ℂ)) * v t) t := fun t ht => by
    refine ((hvS2 t ht).add (hRd2 t ht)).congr_deriv ?_
    dsimp only [v]; ring
  have hφ_eq : ∀ t : ℝ, 0 < t → φ t = v t / ((Real.sqrt (A α (β : ℝ) t) : ℝ) : ℂ) := fun t ht => by
    simp [φ, ne_of_gt ht, abs_of_pos ht]
  have hode := liouville_ode_of_v hv1 hv2 hφ_eq
  have hsA_ratio : Tendsto (fun t : ℝ => Real.sqrt (A α (β : ℝ) t) / t ^ (α + 1 / 2)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ => (Real.sinh t / t) ^ (α + 1 / 2) * Real.cosh t ^ ((β : ℝ) + 1 / 2)) (𝓝[>] 0) (𝓝 1) := by
      have := (tendsto_sinh_div_zero.rpow_const (p := α + 1 / 2) (Or.inl one_ne_zero)).mul
        ((Real.continuous_cosh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).rpow_const (p := (β : ℝ) + 1 / 2)
          (Or.inl (by simp [Real.cosh_zero])))
      simpa [Real.cosh_zero] using this
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht0
    have hch : 0 < Real.cosh t := Real.cosh_pos t
    have hsq : Real.sqrt (A α (β : ℝ) t) = Real.sinh t ^ (α + 1 / 2) * Real.cosh t ^ ((β : ℝ) + 1 / 2) := by
      unfold A
      rw [Real.sqrt_mul (Real.rpow_nonneg (le_of_lt hsh) _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (le_of_lt hsh), ← Real.rpow_mul (le_of_lt hch)]
      congr 2 <;> ring
    rw [hsq, Real.div_rpow (le_of_lt hsh) (le_of_lt ht0)]; ring
  have hR_small := remainder_small_t_limits hα β M hlam hC_pos hRbd
  -- Helper: `besselSeries ν (lam * t) → 1 / Γ(ν + 1)` as `t → 0⁺`
  have hbser_lim : ∀ ν : ℝ, -1 < ν →
      Tendsto (fun t : ℝ => besselSeries ν (lam * (t : ℂ))) (𝓝[>] 0) (𝓝 ((Complex.Gamma ((ν : ℂ) + 1))⁻¹)) := fun ν hν => by
    have hcont : ContinuousAt (besselSeries ν) 0 := (hasDerivAt_besselSeries hν 0).continuousAt
    have h0 : besselSeries ν 0 = (Complex.Gamma ((ν : ℂ) + 1))⁻¹ := by
      unfold besselSeries besselTerm
      rw [tsum_eq_single 0]
      · simp
      · intro k hk; simp [zero_div, zero_pow (by omega : 2 * k ≠ 0)]
    have hmul0 : Tendsto (fun t : ℝ => lam * (t : ℂ)) (𝓝 0) (𝓝 0) := by
      have h := (tendsto_const_nhds (x := lam)).mul (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
      simpa using h
    rw [← h0]
    exact (hcont.tendsto.comp hmul0).mono_left nhdsWithin_le_nhds
  -- Limit 1: `φ(t) → 1` as `t → 0⁺`
  have hφ_lim : Tendsto φ (𝓝[>] 0) (𝓝 1) := by
    have hv_lim : Tendsto (fun t : ℝ => v t / ((t ^ (α + 1 / 2) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      have hterm : ∀ m : ℕ, Tendsto (fun t : ℝ => aCoeff α (β : ℝ) m (t : ℂ) * eBessel (α + (m : ℝ)) lam t /
          ((t ^ (α + 1 / 2) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (if m = 0 then 1 else 0)) := by
        intro m
        rcases m with _ | m
        · simp only [↓reduceIte, Nat.cast_zero, add_zero]
          have hΓ_ne : Complex.Gamma ((α : ℂ) + 1) ≠ 0 := by
            have := Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)
            rw [show ((α : ℂ) + 1) = ((α + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
            exact Complex.ofReal_ne_zero.mpr (ne_of_gt this)
          have h1 := (tendsto_const_nhds (x := ((Real.Gamma (α + 1) : ℝ) : ℂ))).mul (hbser_lim α hα)
          have hval : ((Real.Gamma (α + 1) : ℝ) : ℂ) * (Complex.Gamma ((α : ℂ) + 1))⁻¹ = 1 := by
            rw [show ((α : ℂ) + 1) = ((α + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
            exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.Gamma_pos_of_pos (by linarith))))
          rw [hval] at h1
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht0 : 0 < t := mem_Ioi.mp ht
          rw [aCoeff_zero, eBessel]
          have h2ne : ((2 ^ α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos two_pos α))
          have htne : ((t ^ (α + 1 / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos ht0 _))
          rw [Complex.ofReal_mul, Complex.ofReal_div]
          have hcancel : ((2 ^ α : ℝ) : ℂ) * ((Real.Gamma (α + 1) : ℝ) : ℂ) *
              (((t ^ (α + 1 / 2) : ℝ) : ℂ) / ((2 ^ α : ℝ) : ℂ) * besselSeries α (lam * (t : ℂ))) /
              ((t ^ (α + 1 / 2) : ℝ) : ℂ) =
              ((Real.Gamma (α + 1) : ℝ) : ℂ) * besselSeries α (lam * (t : ℂ)) := by
            calc ((2 ^ α : ℝ) : ℂ) * ((Real.Gamma (α + 1) : ℝ) : ℂ) *
                (((t ^ (α + 1 / 2) : ℝ) : ℂ) / ((2 ^ α : ℝ) : ℂ) * besselSeries α (lam * (t : ℂ))) /
                ((t ^ (α + 1 / 2) : ℝ) : ℂ)
                = ((Real.Gamma (α + 1) : ℝ) : ℂ) * besselSeries α (lam * (t : ℂ)) *
                  (((2 ^ α : ℝ) : ℂ) / ((2 ^ α : ℝ) : ℂ)) *
                  (((t ^ (α + 1 / 2) : ℝ) : ℂ) / ((t ^ (α + 1 / 2) : ℝ) : ℂ)) := by ring
              _ = ((Real.Gamma (α + 1) : ℝ) : ℂ) * besselSeries α (lam * (t : ℂ)) := by
                  rw [div_self h2ne, div_self htne, mul_one, mul_one]
          exact hcancel.symm
        · simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hαm : -1 < α + ((m + 1 : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
          have hb_cont : ContinuousAt (fun t : ℝ => bCoeff α (β : ℝ) (m + 1) (t : ℂ)) 0 :=
            ((differentiableOn_bCoeff α (β : ℝ) (m + 1)).continuousOn.continuousAt
              (isOpen_strip.mem_nhds (mem_strip_of_real 0))).comp Complex.continuous_ofReal.continuousAt
          have hpow0 : Tendsto (fun t : ℝ => ((t ^ (2 * m + 2) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
            have h1 : Tendsto (fun t : ℝ => t ^ (2 * m + 2)) (𝓝[>] 0) (𝓝 0) := by
              simpa [zero_pow (by omega : 2 * m + 2 ≠ 0)] using
                ((continuous_pow (2 * m + 2)).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
            simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp h1
          have h1 := ((hpow0.mul (hb_cont.tendsto.mono_left nhdsWithin_le_nhds)).mul
            (tendsto_const_nhds (x := (((2 ^ (α + ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ))⁻¹))).mul (hbser_lim _ hαm)
          simp only [zero_mul] at h1
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht0 : 0 < t := mem_Ioi.mp ht
          rw [aCoeff, eBessel]
          have htne : ((t ^ (α + 1 / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos ht0 _))
          have hpow_eq : t ^ (m + 1) * t ^ (α + ((m + 1 : ℕ) : ℝ) + 1 / 2) / t ^ (α + 1 / 2) = t ^ (2 * m + 2) := by
            rw [← Real.rpow_natCast t (m + 1), ← Real.rpow_add ht0, ← Real.rpow_sub ht0, ← Real.rpow_natCast t (2 * m + 2)]
            congr 1; push_cast; ring
          have hpow_c : ((t : ℂ) ^ (m + 1)) * ((t ^ (α + ((m + 1 : ℕ) : ℝ) + 1 / 2) : ℝ) : ℂ) / ((t ^ (α + 1 / 2) : ℝ) : ℂ) =
              ((t ^ (2 * m + 2) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div, hpow_eq]
          rw [Complex.ofReal_div, ← hpow_c]; ring
      have hsum_lim : Tendsto (fun t : ℝ => vSum α (β : ℝ) M lam t / ((t ^ (α + 1 / 2) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
        have h1 := tendsto_finset_sum (Finset.range (M + 1)) fun m _ => hterm m
        have hsum_val : ∑ m ∈ Finset.range (M + 1), (if m = 0 then (1 : ℂ) else 0) = 1 := by
          rw [Finset.sum_ite_eq']; simp
        rw [hsum_val] at h1
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        dsimp only [vSum]; rw [Finset.sum_div]
      have htot := hsum_lim.add hR_small.1
      rw [add_zero] at htot
      refine htot.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      dsimp only [v]; rw [add_div]
    have hsA_c : Tendsto (fun t : ℝ => ((Real.sqrt (A α (β : ℝ) t) / t ^ (α + 1 / 2) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.comp hsA_ratio
    have hq := hv_lim.div hsA_c one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    dsimp only [Pi.div_apply]
    rw [hφ_eq t ht0, Complex.ofReal_div, div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos ht0 _)))]
  -- Limit 2: `A(t) * deriv φ t → 0` as `t → 0⁺`
  have hAφ'_lim : Tendsto (fun t : ℝ => ((A α (β : ℝ) t : ℝ) : ℂ) * deriv φ t) (𝓝[>] 0) (𝓝 0) := by
    have hcoth_diff : Tendsto (fun t : ℝ => Real.cosh t / Real.sinh t - 1 / t) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => (t * Real.cosh t - Real.sinh t) / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have hlim_sh : Tendsto (fun t : ℝ => Real.sinh t) (𝓝[>] 0) (𝓝 0) := by
          simpa [Real.sinh_zero] using (Real.continuous_sinh.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        refine squeeze_zero_norm' (a := fun t => Real.sinh t) ?_ hlim_sh
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have hftc : t * Real.cosh t - Real.sinh t = ∫ s in (0 : ℝ)..t, s * Real.sinh s := by
          have hhas : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun x => x * Real.cosh x - Real.sinh x) (s * Real.sinh s) s := fun s _ => by
            refine (((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)).congr_deriv ?_; simp only [id_eq]; ring
          have hint : IntervalIntegrable (fun s : ℝ => s * Real.sinh s) volume 0 t :=
            (continuous_id.mul Real.continuous_sinh).intervalIntegrable 0 t
          simpa [Real.sinh_zero] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hhas hint).symm
        have hnn : 0 ≤ t * Real.cosh t - Real.sinh t := by
          rw [hftc]; exact intervalIntegral.integral_nonneg (le_of_lt ht.1) fun s hs =>
            mul_nonneg hs.1 (Real.sinh_nonneg_iff.mpr hs.1)
        have hle : t * Real.cosh t - Real.sinh t ≤ t ^ 2 * Real.sinh t := by
          rw [hftc]
          have h1 := intervalIntegral.integral_mono_on (le_of_lt ht.1)
            (show IntervalIntegrable (fun s : ℝ => s * Real.sinh s) volume 0 t from (continuous_id.mul Real.continuous_sinh).intervalIntegrable 0 t)
            intervalIntegrable_const fun s hs =>
              mul_le_mul hs.2 (Real.sinh_le_sinh.mpr hs.2) (Real.sinh_nonneg_iff.mpr hs.1) (le_of_lt ht.1)
          simpa [sub_zero, smul_eq_mul, sq, mul_assoc] using h1
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn (sq_nonneg t)), div_le_iff₀ (sq_pos_of_pos ht.1)]
        linarith
      have h2 := h1.div tendsto_sinh_div_zero one_ne_zero
      rw [zero_div] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      dsimp only [Pi.div_apply]
      field_simp [ne_of_gt ht0, ne_of_gt (Real.sinh_pos_iff.mpr ht0)]
    have hsA'_sub : Tendsto (fun t : ℝ => deriv (fun x => Real.sqrt (A α (β : ℝ) x)) t / Real.sqrt (A α (β : ℝ) t) -
        (α + 1 / 2) / t) (𝓝[>] 0) (𝓝 0) := by
      have h1 := ((tendsto_const_nhds (x := α + 1 / 2)).mul hcoth_diff).add
        ((tendsto_const_nhds (x := (β : ℝ) + 1 / 2)).mul
          ((Real.continuous_sinh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div
            (Real.continuous_cosh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (by simp [Real.cosh_zero])))
      simp only [Real.sinh_zero, Real.cosh_zero, zero_div, mul_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      dsimp only [Pi.div_apply]
      rw [(hasDerivAt_sqrt_A α (β : ℝ) ht0).deriv, mul_div_cancel_right₀ _ (ne_of_gt (Real.sqrt_pos.mpr (A_pos α (β : ℝ) ht0)))]
      ring
    have ht_sA'_lim : Tendsto (fun t : ℝ => t * (deriv (fun x => Real.sqrt (A α (β : ℝ) x)) t / Real.sqrt (A α (β : ℝ) t)))
        (𝓝[>] 0) (𝓝 (α + 1 / 2)) := by
      have h1 := ((continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hsA'_sub).add (tendsto_const_nhds (x := α + 1 / 2))
      simp only [id_eq, zero_mul, zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [id_eq, mul_sub, mul_div_cancel₀ _ (ne_of_gt (mem_Ioi.mp ht)), sub_add_cancel]
    -- Bound `|(sA'(t)/sA(t) - (α+1/2)/t) / t| ≤ K_A` on `(0, 1]`
    have hKA : ∃ K_A : ℝ, 0 ≤ K_A ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        |deriv (fun x => Real.sqrt (A α (β : ℝ) x)) t / Real.sqrt (A α (β : ℝ) t) - (α + 1 / 2) / t| ≤ K_A * t := by
      set K_A := (|α + 1 / 2| + |(β : ℝ) + 1 / 2|) * Real.cosh 1
      refine ⟨K_A, by positivity, fun t ht ht1 => ?_⟩
      have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
      have hch : 0 < Real.cosh t := Real.cosh_pos t
      have hcosh_int : ∀ u : ℝ, IntervalIntegrable Real.cosh volume 0 u := fun u => Real.continuous_cosh.intervalIntegrable 0 u
      have hss_int : IntervalIntegrable (fun s : ℝ => s * Real.sinh s) volume 0 t :=
        (continuous_id.mul Real.continuous_sinh).intervalIntegrable 0 t
      have hsh_ge_t : t ≤ Real.sinh t := by
        have hftc : Real.sinh t = ∫ s in (0 : ℝ)..t, Real.cosh s := by
          simpa [Real.sinh_zero] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ => Real.hasDerivAt_sinh s) (hcosh_int t)).symm
        rw [hftc]
        have hle := intervalIntegral.integral_mono_on (le_of_lt ht) intervalIntegrable_const
          (hcosh_int t) fun s _ => Real.one_le_cosh s
        simpa using hle
      have hsh_le : Real.sinh t ≤ t * Real.cosh 1 := by
        have hftc : Real.sinh t = ∫ s in (0 : ℝ)..t, Real.cosh s := by
          simpa [Real.sinh_zero] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ => Real.hasDerivAt_sinh s) (hcosh_int t)).symm
        rw [hftc]
        have hle := intervalIntegral.integral_mono_on (le_of_lt ht) (hcosh_int t)
          intervalIntegrable_const fun s hs => by
            have : |s| ≤ |1| := by rw [abs_of_nonneg hs.1, abs_one]; linarith [hs.2]
            exact Real.cosh_le_cosh.mpr this
        simpa using hle
      have hdiff_le : |Real.cosh t / Real.sinh t - 1 / t| ≤ Real.cosh 1 * t := by
        have hftc : t * Real.cosh t - Real.sinh t = ∫ s in (0 : ℝ)..t, s * Real.sinh s := by
          have hhas : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun x => x * Real.cosh x - Real.sinh x) (s * Real.sinh s) s := fun s _ => by
            refine (((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)).congr_deriv ?_; simp only [id_eq]; ring
          simpa [Real.sinh_zero] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hhas hss_int).symm
        have hnn : 0 ≤ t * Real.cosh t - Real.sinh t := by
          rw [hftc]; exact intervalIntegral.integral_nonneg (le_of_lt ht) fun s hs =>
            mul_nonneg hs.1 (Real.sinh_nonneg_iff.mpr hs.1)
        have hle : t * Real.cosh t - Real.sinh t ≤ Real.cosh 1 * t ^ 3 := by
          rw [hftc]
          have h1 := intervalIntegral.integral_mono_on (le_of_lt ht) hss_int
            intervalIntegrable_const fun s hs => by
              have hs_le : Real.sinh s ≤ s * Real.cosh 1 := by
                have hf : Real.sinh s = ∫ u in (0 : ℝ)..s, Real.cosh u := by
                  simpa [Real.sinh_zero] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
                    (fun u _ => Real.hasDerivAt_sinh u) (hcosh_int s)).symm
                rw [hf]
                have hle_u := intervalIntegral.integral_mono_on hs.1 (hcosh_int s)
                  intervalIntegrable_const fun u hu => Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hu.1, abs_one]; linarith [hu.2, hs.2])
                simpa [sub_zero, smul_eq_mul] using hle_u
              have h2 : s * Real.sinh s ≤ s * (s * Real.cosh 1) := mul_le_mul_of_nonneg_left hs_le hs.1
              have h3 : s * (s * Real.cosh 1) ≤ t * (t * Real.cosh 1) :=
                mul_le_mul hs.2 (mul_le_mul_of_nonneg_right hs.2 (le_of_lt (Real.cosh_pos 1)))
                  (mul_nonneg hs.1 (le_of_lt (Real.cosh_pos 1))) (le_of_lt ht)
              exact h2.trans h3
          have hpow3 : t * (t * (t * Real.cosh 1)) = Real.cosh 1 * t ^ 3 := by ring
          simpa [sub_zero, smul_eq_mul, hpow3] using h1
        have heq : Real.cosh t / Real.sinh t - 1 / t = (t * Real.cosh t - Real.sinh t) / (t * Real.sinh t) := by
          field_simp [ne_of_gt ht, ne_of_gt hsh]
        rw [heq, abs_of_nonneg (div_nonneg hnn (mul_nonneg (le_of_lt ht) (le_of_lt hsh))),
          div_le_iff₀ (mul_pos ht hsh)]
        have hts : t ^ 2 ≤ t * Real.sinh t := by nlinarith
        calc t * Real.cosh t - Real.sinh t ≤ Real.cosh 1 * t ^ 3 := hle
          _ = Real.cosh 1 * t * t ^ 2 := by ring
          _ ≤ Real.cosh 1 * t * (t * Real.sinh t) := mul_le_mul_of_nonneg_left hts (by positivity)
      have htanh_le : |Real.sinh t / Real.cosh t| ≤ Real.cosh 1 * t := by
        rw [abs_of_pos (div_pos hsh hch), div_le_iff₀ hch]
        calc Real.sinh t ≤ t * Real.cosh 1 := hsh_le
          _ ≤ Real.cosh 1 * t * Real.cosh t := by
              have := Real.one_le_cosh t; have := Real.cosh_pos 1; nlinarith
      rw [(hasDerivAt_sqrt_A α (β : ℝ) ht).deriv, mul_div_cancel_right₀ _ (ne_of_gt (Real.sqrt_pos.mpr (A_pos α (β : ℝ) ht)))]
      have hsplit : ((α + 1 / 2) * (Real.cosh t / Real.sinh t) + ((β : ℝ) + 1 / 2) * (Real.sinh t / Real.cosh t)) -
          (α + 1 / 2) / t = (α + 1 / 2) * (Real.cosh t / Real.sinh t - 1 / t) + ((β : ℝ) + 1 / 2) * (Real.sinh t / Real.cosh t) := by ring
      rw [hsplit]
      calc |(α + 1 / 2) * (Real.cosh t / Real.sinh t - 1 / t) + ((β : ℝ) + 1 / 2) * (Real.sinh t / Real.cosh t)|
          ≤ |(α + 1 / 2) * (Real.cosh t / Real.sinh t - 1 / t)| + |((β : ℝ) + 1 / 2) * (Real.sinh t / Real.cosh t)| := abs_add_le _ _
        _ = |α + 1 / 2| * |Real.cosh t / Real.sinh t - 1 / t| + |(β : ℝ) + 1 / 2| * |Real.sinh t / Real.cosh t| := by rw [abs_mul, abs_mul]
        _ ≤ |α + 1 / 2| * (Real.cosh 1 * t) + |(β : ℝ) + 1 / 2| * (Real.cosh 1 * t) := by gcongr
        _ = K_A * t := by simp only [K_A]; ring
    obtain ⟨K_A, hKA_nn, hKA_bd⟩ := hKA
    have h2α2_lim : Tendsto (fun t : ℝ => t ^ (2 * α + 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : 2 * α + 2 ≠ 0)] using
        (Real.continuousAt_rpow_const 0 (2 * α + 2) (Or.inr (by linarith : 0 ≤ 2 * α + 2))).tendsto.mono_left nhdsWithin_le_nhds
    have h2α2_c : Tendsto (fun t : ℝ => ((t ^ (2 * α + 2) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp h2α2_lim
    -- Each term `m ∈ range (M+1)` of `t^(α+1/2) * (u'_m - (sA'/sA) u_m)` tends to `0`!
    have hterm_d : ∀ m : ℕ, Tendsto (fun t : ℝ => ((t ^ (α + 1 / 2) : ℝ) : ℂ) *
        ((deriv (aCoeff α (β : ℝ) m) (t : ℂ) * eBessel (α + (m : ℝ)) lam t +
          aCoeff α (β : ℝ) m (t : ℂ) * deriv (eBessel (α + (m : ℝ)) lam) t) -
          ((deriv (fun x => Real.sqrt (A α (β : ℝ) x)) t / Real.sqrt (A α (β : ℝ) t) : ℝ) : ℂ) *
            (aCoeff α (β : ℝ) m (t : ℂ) * eBessel (α + (m : ℝ)) lam t))) (𝓝[>] 0) (𝓝 0) := by
      intro m
      rcases m with _ | m
      · -- `m = 0`: `a_0` is constant, `e'_0 = ((α+1/2)/t) e_0 - lam^2 e_1`
        have ha0_d : ∀ t : ℝ, deriv (aCoeff α (β : ℝ) 0) (t : ℂ) = 0 := fun t => by
          have : aCoeff α (β : ℝ) 0 = fun _ => ((2 ^ α * Real.Gamma (α + 1) : ℝ) : ℂ) := by ext z; exact aCoeff_zero α (β : ℝ) z
          rw [this, deriv_const]
        -- Part 1: `t^(α+1/2) * (((α+1/2)/t - sA'/sA) * eBessel α lam t) → 0`
        have hp1 : Tendsto (fun t : ℝ => ((t ^ (α + 1 / 2) : ℝ) : ℂ) *
            ((((α + 1 / 2) / t - deriv (fun x => Real.sqrt (A α (β : ℝ) x)) t / Real.sqrt (A α (β : ℝ) t) : ℝ) : ℂ) *
              eBessel α lam t)) (𝓝[>] 0) (𝓝 0) := by
          have hlim_b := (hbser_lim α hα).norm
          obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim_b 1 one_pos
          set B0 := ‖(Complex.Gamma ((α : ℂ) + 1))⁻¹‖ + 1
          refine squeeze_zero_norm' (a := fun t => (K_A * (2 ^ α)⁻¹ * B0) * t ^ (2 * α + 2)) ?_
            (by simpa using (tendsto_const_nhds (x := K_A * (2 ^ α)⁻¹ * B0)).mul h2α2_lim)
          filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hδ₀_pos)] with t ht
          have ht1 : t ≤ 1 := le_of_lt (lt_of_lt_of_le ht.2 (min_le_left _ _))
          have htd : dist t 0 < δ₀ := by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact lt_of_lt_of_le ht.2 (min_le_right _ _)
          have hb_le : ‖besselSeries α (lam * (t : ℂ))‖ ≤ B0 := by
            have := hδ₀ ht.1 htd; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
          have hdiff : |(α + 1 / 2) / t - deriv (fun x => Real.sqrt (A α (β : ℝ) x)) t / Real.sqrt (A α (β : ℝ) t)| ≤ K_A * t := by
            rw [abs_sub_comm]; exact hKA_bd t ht.1 ht1
          rw [eBessel, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (Real.rpow_pos_of_pos ht.1 _),
            abs_of_pos (div_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos two_pos α))]
          have hpow : t ^ (α + 1 / 2) * (t * t ^ (α + 1 / 2)) = t ^ (2 * α + 2) := by
            conv_lhs => rw [mul_comm t (t ^ (α + 1 / 2)), ← mul_assoc, ← Real.rpow_add ht.1]
            conv_lhs => arg 2; rw [← Real.rpow_one t]
            rw [← Real.rpow_add ht.1]; congr 1; ring
          calc t ^ (α + 1 / 2) * (|(α + 1 / 2) / t - deriv (fun x => Real.sqrt (A α (β : ℝ) x)) t / Real.sqrt (A α (β : ℝ) t)| *
                (t ^ (α + 1 / 2) / 2 ^ α * ‖besselSeries α (lam * (t : ℂ))‖))
              ≤ t ^ (α + 1 / 2) * ((K_A * t) * (t ^ (α + 1 / 2) / 2 ^ α * B0)) := by
                have h2p : 0 ≤ t ^ (α + 1 / 2) / 2 ^ α := div_nonneg (Real.rpow_nonneg (le_of_lt ht.1) _) (Real.rpow_nonneg zero_le_two _)
                have hb_step := mul_le_mul_of_nonneg_left hb_le h2p
                have hm_step := mul_le_mul hdiff hb_step (mul_nonneg h2p (norm_nonneg _)) (mul_nonneg hKA_nn (le_of_lt ht.1))
                exact mul_le_mul_of_nonneg_left hm_step (Real.rpow_nonneg (le_of_lt ht.1) _)
            _ = (K_A * (2 ^ α)⁻¹ * B0) * (t ^ (α + 1 / 2) * (t * t ^ (α + 1 / 2))) := by ring
            _ = (K_A * (2 ^ α)⁻¹ * B0) * t ^ (2 * α + 2) := by rw [hpow]
        -- Part 2: `t^(α+1/2) * (lam^2 * eBessel (α+1) lam t) → 0`
        have hp2 : Tendsto (fun t : ℝ => ((t ^ (α + 1 / 2) : ℝ) : ℂ) * (lam ^ 2 * eBessel (α + 1) lam t)) (𝓝[>] 0) (𝓝 0) := by
          have h1 := ((h2α2_c.mul (tendsto_const_nhds (x := lam ^ 2 * (((2 ^ (α + 1) : ℝ) : ℂ))⁻¹))).mul
            (hbser_lim (α + 1) (by linarith)))
          simp only [zero_mul] at h1
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht0 : 0 < t := mem_Ioi.mp ht
          rw [eBessel]
          have hpow : t ^ (α + 1 / 2) * t ^ (α + 1 + 1 / 2) = t ^ (2 * α + 2) := by
            rw [← Real.rpow_add ht0]; congr 1; ring
          have hpow_c : ((t ^ (α + 1 / 2) : ℝ) : ℂ) * ((t ^ (α + 1 + 1 / 2) : ℝ) : ℂ) = ((t ^ (2 * α + 2) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, hpow]
          rw [Complex.ofReal_div, ← hpow_c]; ring
        have hcomb := (tendsto_const_nhds (x := ((2 ^ α * Real.Gamma (α + 1) : ℝ) : ℂ))).mul (hp1.sub hp2)
        simp only [sub_zero, mul_zero] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : 0 < t := mem_Ioi.mp ht
        simp only [Nat.cast_zero, add_zero, ha0_d, zero_mul, zero_add, aCoeff_zero]
        rw [(hasDerivAt_eBessel hα lam ht0).deriv]
        push_cast; ring
      · -- `m + 1`: `a_{m+1}(t) = t^{m+1} b_{m+1}(t)`, `e'_{m+1} = ((1/2-(α+m+1))/t) e_{m+1} + e_m`
        have hαm : -1 < α + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hαm1 : -1 < α + ((m + 1 : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
        have ha'_cont : ContinuousAt (fun t : ℝ => deriv (aCoeff α (β : ℝ) (m + 1)) (t : ℂ)) 0 :=
          (((differentiableOn_aCoeff α (β : ℝ) (m + 1)).deriv isOpen_strip).continuousOn.continuousAt
            (isOpen_strip.mem_nhds (mem_strip_of_real 0))).comp Complex.continuous_ofReal.continuousAt
        have hb_cont : ContinuousAt (fun t : ℝ => bCoeff α (β : ℝ) (m + 1) (t : ℂ)) 0 :=
          ((differentiableOn_bCoeff α (β : ℝ) (m + 1)).continuousOn.continuousAt
            (isOpen_strip.mem_nhds (mem_strip_of_real 0))).comp Complex.continuous_ofReal.continuousAt
        have hpow_m : ∀ k : ℕ, Tendsto (fun t : ℝ => ((t ^ (2 * α + (k : ℝ) + 2) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := fun k => by
          have h1 : Tendsto (fun t : ℝ => t ^ (2 * α + (k : ℝ) + 2)) (𝓝[>] 0) (𝓝 0) := by
            simpa [Real.zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k] : 2 * α + (k : ℝ) + 2 ≠ 0)] using
              (Real.continuousAt_rpow_const 0 (2 * α + (k : ℝ) + 2)
                (Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) k] : 0 ≤ 2 * α + (k : ℝ) + 2))).tendsto.mono_left nhdsWithin_le_nhds
          simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp h1
        -- Part 1: `t^(α+1/2) * (a'_{m+1}(t) * eBessel (α+m+1) lam t) → 0`
        have hp1 : Tendsto (fun t : ℝ => ((t ^ (α + 1 / 2) : ℝ) : ℂ) *
            (deriv (aCoeff α (β : ℝ) (m + 1)) (t : ℂ) * eBessel (α + ((m + 1 : ℕ) : ℝ)) lam t)) (𝓝[>] 0) (𝓝 0) := by
          have h1 := (((hpow_m m).mul (ha'_cont.tendsto.mono_left nhdsWithin_le_nhds)).mul
            (tendsto_const_nhds (x := (((2 ^ (α + ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ))⁻¹))).mul (hbser_lim _ hαm1)
          simp only [zero_mul] at h1
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht0 : 0 < t := mem_Ioi.mp ht
          rw [eBessel]
          have hpow : t ^ (α + 1 / 2) * t ^ (α + ((m + 1 : ℕ) : ℝ) + 1 / 2) = t ^ (2 * α + (m : ℝ) + 2) := by
            rw [← Real.rpow_add ht0]; congr 1; push_cast; ring
          have hpow_c : ((t ^ (α + 1 / 2) : ℝ) : ℂ) * ((t ^ (α + ((m + 1 : ℕ) : ℝ) + 1 / 2) : ℝ) : ℂ) =
              ((t ^ (2 * α + (m : ℝ) + 2) : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, hpow]
          rw [Complex.ofReal_div, ← hpow_c]; ring
        -- Part 2: `t^(α+1/2) * (a_{m+1}(t) * ((1/2 - (α+m+1))/t - sA'/sA) * e_{m+1}(t)) → 0`
        have hp2 : Tendsto (fun t : ℝ => ((t ^ (α + 1 / 2) : ℝ) : ℂ) *
            (aCoeff α (β : ℝ) (m + 1) (t : ℂ) *
              (((1 / 2 - (α + ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) / (t : ℂ) -
                ((deriv (fun x => Real.sqrt (A α (β : ℝ) x)) t / Real.sqrt (A α (β : ℝ) t) : ℝ) : ℂ)) *
              eBessel (α + ((m + 1 : ℕ) : ℝ)) lam t)) (𝓝[>] 0) (𝓝 0) := by
          have hcoef_lim : Tendsto (fun t : ℝ => ((1 / 2 - (α + ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) -
              ((t * (deriv (fun x => Real.sqrt (A α (β : ℝ) x)) t / Real.sqrt (A α (β : ℝ) t)) : ℝ) : ℂ))
              (𝓝[>] 0) (𝓝 (((1 / 2 - (α + ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) - ((α + 1 / 2 : ℝ) : ℂ))) :=
            tendsto_const_nhds.sub (Complex.continuous_ofReal.continuousAt.tendsto.comp ht_sA'_lim)
          have h1 := ((((hpow_m (2 * m)).mul (hb_cont.tendsto.mono_left nhdsWithin_le_nhds)).mul hcoef_lim).mul
            (tendsto_const_nhds (x := (((2 ^ (α + ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ))⁻¹))).mul (hbser_lim _ hαm1)
          simp only [zero_mul] at h1
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht0 : 0 < t := mem_Ioi.mp ht
          have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
          rw [aCoeff, eBessel]
          have hpow : t ^ (α + 1 / 2) * t ^ m * t ^ (α + ((m + 1 : ℕ) : ℝ) + 1 / 2) = t ^ (2 * α + ((2 * m : ℕ) : ℝ) + 2) := by
            rw [← Real.rpow_natCast t m, ← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; push_cast; ring
          have hpow_c : ((t ^ (α + 1 / 2) : ℝ) : ℂ) * ((t : ℂ) ^ m) * ((t ^ (α + ((m + 1 : ℕ) : ℝ) + 1 / 2) : ℝ) : ℂ) =
              ((t ^ (2 * α + ((2 * m : ℕ) : ℝ) + 2) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hpow]
          rw [← hpow_c, pow_succ]
          simp only [Complex.ofReal_div, Complex.ofReal_mul]
          field_simp [htc]
        -- Part 3: `t^(α+1/2) * (a_{m+1}(t) * e_m(t)) → 0`
        have hp3 : Tendsto (fun t : ℝ => ((t ^ (α + 1 / 2) : ℝ) : ℂ) *
            (aCoeff α (β : ℝ) (m + 1) (t : ℂ) * eBessel (α + (m : ℝ)) lam t)) (𝓝[>] 0) (𝓝 0) := by
          have h1 := (((hpow_m (2 * m)).mul (hb_cont.tendsto.mono_left nhdsWithin_le_nhds)).mul
            (tendsto_const_nhds (x := (((2 ^ (α + (m : ℝ)) : ℝ) : ℂ))⁻¹))).mul (hbser_lim _ hαm)
          simp only [zero_mul] at h1
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht0 : 0 < t := mem_Ioi.mp ht
          rw [aCoeff, eBessel]
          have hpow : t ^ (α + 1 / 2) * t ^ (m + 1) * t ^ (α + (m : ℝ) + 1 / 2) = t ^ (2 * α + ((2 * m : ℕ) : ℝ) + 2) := by
            rw [← Real.rpow_natCast t (m + 1), ← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; push_cast; ring
          have hpow_c : ((t ^ (α + 1 / 2) : ℝ) : ℂ) * ((t : ℂ) ^ (m + 1)) * ((t ^ (α + (m : ℝ) + 1 / 2) : ℝ) : ℂ) =
              ((t ^ (2 * α + ((2 * m : ℕ) : ℝ) + 2) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hpow]
          rw [Complex.ofReal_div, ← hpow_c]; ring
        have hcomb := (hp1.add hp2).add hp3
        simp only [add_zero] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : 0 < t := mem_Ioi.mp ht
        have he_succ : deriv (eBessel (α + ((m + 1 : ℕ) : ℝ)) lam) t =
            ((1 / 2 - (α + ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) / (t : ℂ) * eBessel (α + ((m + 1 : ℕ) : ℝ)) lam t +
              eBessel (α + (m : ℝ)) lam t := by
          have h1 := (hasDerivAt_eBessel_succ (ν := α + (m : ℝ)) hαm lam ht0).deriv
          have hidx : α + (m : ℝ) + 1 = α + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
          rwa [hidx] at h1
        rw [he_succ]; ring
    have hvSum_d_lim : Tendsto (fun t : ℝ => ((t ^ (α + 1 / 2) : ℝ) : ℂ) *
        (deriv (vSum α (β : ℝ) M lam) t -
          ((deriv (fun x => Real.sqrt (A α (β : ℝ) x)) t / Real.sqrt (A α (β : ℝ) t) : ℝ) : ℂ) *
            vSum α (β : ℝ) M lam t)) (𝓝[>] 0) (𝓝 0) := by
      have hsum := tendsto_finset_sum (Finset.range (M + 1)) fun m _ => hterm_d m
      simp only [Finset.sum_const_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hd_vSum : deriv (vSum α (β : ℝ) M lam) t = ∑ m ∈ Finset.range (M + 1),
          (deriv (aCoeff α (β : ℝ) m) (t : ℂ) * eBessel (α + (m : ℝ)) lam t +
            aCoeff α (β : ℝ) m (t : ℂ) * deriv (eBessel (α + (m : ℝ)) lam) t) := by
        have h1 := HasDerivAt.fun_sum (u := Finset.range (M + 1))
          (A := fun m (x : ℝ) => aCoeff α (β : ℝ) m (x : ℂ) * eBessel (α + (m : ℝ)) lam x)
          fun m _ => (((differentiableOn_aCoeff α (β : ℝ) m).differentiableAt
            (isOpen_strip.mem_nhds (mem_strip_of_real t))).hasDerivAt.comp_ofReal).mul
            (hasDerivAt_eBessel (by linarith [Nat.cast_nonneg (α := ℝ) m]) lam ht0).differentiableAt.hasDerivAt
        exact h1.deriv
      rw [hd_vSum]; dsimp only [vSum]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    have hR_d_lim : Tendsto (fun t : ℝ => ((t ^ (α + 1 / 2) : ℝ) : ℂ) *
        (R' t - ((deriv (fun x => Real.sqrt (A α (β : ℝ) x)) t / Real.sqrt (A α (β : ℝ) t) : ℝ) : ℂ) * R t))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 := hR_small.2.1.sub ((Complex.continuous_ofReal.continuousAt.tendsto.comp ht_sA'_lim).mul hR_small.2.2)
      simp only [mul_zero, sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hpow : t * t ^ (α - 1 / 2) = t ^ (α + 1 / 2) := by
        conv_lhs => arg 1; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht0]; congr 1; ring
      have hpow_c : (t : ℂ) * ((t ^ (α - 1 / 2) : ℝ) : ℂ) = ((t ^ (α + 1 / 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hpow]
      dsimp only [Function.comp_apply]
      rw [Complex.ofReal_mul]; linear_combination -((deriv (fun x => Real.sqrt (A α (β : ℝ) x)) t / Real.sqrt (A α (β : ℝ) t) : ℝ) : ℂ) * R t * hpow_c
    have htot := (Complex.continuous_ofReal.continuousAt.tendsto.comp hsA_ratio).mul (hvSum_d_lim.add hR_d_lim)
    simp only [add_zero, mul_zero] at htot
    refine htot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hsA_pos : 0 < Real.sqrt (A α (β : ℝ) t) := Real.sqrt_pos.mpr (A_pos α (β : ℝ) ht0)
    have hsA_ne : ((Real.sqrt (A α (β : ℝ) t) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsA_pos)
    have ht_pow_ne : ((t ^ (α + 1 / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos ht0 _))
    -- Express `deriv φ t` via `(v / sA)'`
    have hφ'_t : deriv φ t = (v' t - ((deriv (fun x => Real.sqrt (A α (β : ℝ) x)) t / Real.sqrt (A α (β : ℝ) t) : ℝ) : ℂ) * v t) /
        ((Real.sqrt (A α (β : ℝ) t) : ℝ) : ℂ) := by
      have hsA_d : HasDerivAt (fun x => ((Real.sqrt (A α (β : ℝ) x) : ℝ) : ℂ))
          ((deriv (fun x => Real.sqrt (A α (β : ℝ) x)) t : ℝ) : ℂ) t := by
        rw [(hasDerivAt_sqrt_A α (β : ℝ) ht0).deriv]
        exact (hasDerivAt_sqrt_A α (β : ℝ) ht0).ofReal_comp
      have hev : φ =ᶠ[𝓝 t] fun x => v x / ((Real.sqrt (A α (β : ℝ) x) : ℝ) : ℂ) := by
        filter_upwards [Ioi_mem_nhds ht0] with x hx; exact hφ_eq x hx
      rw [(((hv1 t ht0).div hsA_d hsA_ne).congr_of_eventuallyEq hev).deriv]
      push_cast; field_simp [hsA_ne]
    have hA_sq : ((A α (β : ℝ) t : ℝ) : ℂ) = ((Real.sqrt (A α (β : ℝ) t) : ℝ) : ℂ) * ((Real.sqrt (A α (β : ℝ) t) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (A_pos α (β : ℝ) ht0))]
    have hmul : (Complex.ofReal ∘ fun x => Real.sqrt (A α (β : ℝ) x) / x ^ (α + 1 / 2)) t *
        ((t ^ (α + 1 / 2) : ℝ) : ℂ) = ((Real.sqrt (A α (β : ℝ) t) : ℝ) : ℂ) := by
      simp only [Function.comp_apply, Complex.ofReal_div]
      exact div_mul_cancel₀ _ ht_pow_ne
    rw [hφ'_t, hA_sq]
    dsimp only [v, v']
    rw [mul_add, ← mul_assoc, ← mul_assoc, hmul]
    field_simp [hsA_ne]; ring
  -- Now invoke `isJacobiFun_of_even_ode`!
  refine ⟨φ, isJacobiFun_of_even_ode hα (β : ℝ) lam (fun t => by simp [φ]) (by simp [φ]) hφ_lim hode hAφ'_lim, fun t ht => ?_⟩
  unfold remainder
  rw [hφ_eq t ht, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (A_pos α (β : ℝ) ht)))),
    ← vSum_eq_sum_calJ α (β : ℝ) M hlam ht]
  dsimp only [v]; ring

/-- Uniqueness of the Jacobi function `IsJacobiFun α β lam φ` for all `α > -1`. -/
lemma isJacobiFun_unique {α : ℝ} (hα : -1 < α) (β : ℝ) (lam : ℂ) {φ₁ φ₂ : ℝ → ℂ}
    (h1 : IsJacobiFun α β lam φ₁) (h2 : IsJacobiFun α β lam φ₂) : φ₁ = φ₂ := by
  set c : ℂ := lam ^ 2 + ((α + β + 1 : ℝ) : ℂ) ^ 2
  let w : ℝ → ℂ := fun t => φ₁ t - φ₂ t
  have hw_cd : ContDiff ℝ 2 w := h1.1.sub h2.1
  have hw_even : ∀ t, w (-t) = w t := fun t => by simp [w, h1.2.1 t, h2.2.1 t]
  have hw0 : w 0 = 0 := by simp [w, h1.2.2.1, h2.2.2.1]
  have hw_d1 : ∀ t, HasDerivAt w (deriv φ₁ t - deriv φ₂ t) t := fun t =>
    (h1.1.differentiable (by norm_num) t).hasDerivAt.sub (h2.1.differentiable (by norm_num) t).hasDerivAt
  have hw'_eq : deriv w = fun t => deriv φ₁ t - deriv φ₂ t := funext fun t => (hw_d1 t).deriv
  have hw'0 : deriv w 0 = 0 := by simp [hw'_eq, h1.2.2.2.1, h2.2.2.2.1]
  have hw_d2 : ∀ t, HasDerivAt (deriv w) (deriv (deriv φ₁) t - deriv (deriv φ₂) t) t := fun t => by
    rw [hw'_eq]
    have hd1 : Differentiable ℝ (deriv φ₁) := ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1 : WithTop ℕ∞) φ₁ from h1.1)).2.2).differentiable (by norm_num)
    have hd2 : Differentiable ℝ (deriv φ₂) := ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1 : WithTop ℕ∞) φ₂ from h2.1)).2.2).differentiable (by norm_num)
    exact (hd1 t).hasDerivAt.sub (hd2 t).hasDerivAt
  have hw_ode : ∀ t : ℝ, 0 < t → deriv (deriv w) t + ((deriv (A α β) t / A α β t : ℝ) : ℂ) * deriv w t = -c * w t := by
    intro t ht
    rw [(hw_d2 t).deriv, hw'_eq]
    dsimp only [w]
    linear_combination h1.2.2.2.2 t ht - h2.2.2.2.2 t ht
  -- Step 1: `A(t) * w'(t) → 0` as `t → 0⁺` (since `w'` is `C¹` with `w'(0) = 0`, so `‖w'(t)‖ ≤ K * t` and `A(t) = O(t^(2α+1))`)
  have hAw'_lim : Tendsto (fun t : ℝ => ((A α β t : ℝ) : ℂ) * deriv w t) (𝓝[>] 0) (𝓝 0) := by
    have hw'_d0 : HasDerivAt (deriv w) (deriv (deriv w) 0) 0 := (hw_d2 0).differentiableAt.hasDerivAt
    have hslope : Tendsto (fun t : ℝ => deriv w t / (t : ℂ)) (𝓝[>] 0) (𝓝 (deriv (deriv w) 0)) := by
      have h := hw'_d0.tendsto_slope_zero_right
      simp only [zero_add, hw'0, sub_zero] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
    have htA_lim : Tendsto (fun t : ℝ => ((t * A α β t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => t ^ (2 * α + 2) * ((Real.sinh t / t) ^ (2 * α + 1) * Real.cosh t ^ (2 * β + 1))) (𝓝[>] 0) (𝓝 0) := by
        have hp : Tendsto (fun t : ℝ => t ^ (2 * α + 2)) (𝓝[>] 0) (𝓝 0) := by
          simpa [Real.zero_rpow (by linarith : 2 * α + 2 ≠ 0)] using
            (Real.continuousAt_rpow_const 0 (2 * α + 2) (Or.inr (by linarith : 0 ≤ 2 * α + 2))).tendsto.mono_left nhdsWithin_le_nhds
        have hw1 := (tendsto_sinh_div_zero.rpow_const (p := 2 * α + 1) (Or.inl one_ne_zero)).mul
          ((Real.continuous_cosh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).rpow_const (p := 2 * β + 1) (Or.inl (by simp [Real.cosh_zero])))
        simpa [Real.cosh_zero] using hp.mul hw1
      have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp h1
      simp only [Complex.ofReal_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hval : t ^ (2 * α + 2) * ((Real.sinh t / t) ^ (2 * α + 1) * Real.cosh t ^ (2 * β + 1)) = t * A α β t := by
        unfold A
        rw [Real.div_rpow (le_of_lt (Real.sinh_pos_iff.mpr ht0)) (le_of_lt ht0)]
        have : t ^ (2 * α + 2) / t ^ (2 * α + 1) = t := by
          rw [← Real.rpow_sub ht0]; ring_nf; exact Real.rpow_one t
        calc t ^ (2 * α + 2) * (Real.sinh t ^ (2 * α + 1) / t ^ (2 * α + 1) * Real.cosh t ^ (2 * β + 1))
            = (t ^ (2 * α + 2) / t ^ (2 * α + 1)) * (Real.sinh t ^ (2 * α + 1) * Real.cosh t ^ (2 * β + 1)) := by ring
          _ = t * (Real.sinh t ^ (2 * α + 1) * Real.cosh t ^ (2 * β + 1)) := by rw [this]
      exact congrArg Complex.ofReal hval
    have hprod := htA_lim.mul hslope
    simp only [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Complex.ofReal_mul]; field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt (mem_Ioi.mp ht))]
  -- Step 2: Integral form on `(0, 1]` and contraction on `[0, δ]`
  obtain ⟨hAw_int, hAw_lim⟩ := integral_A_div_t_A_tendsto hα β (hw_cd.continuous.continuousOn)
  have hAw'_eq : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ((A α β t : ℝ) : ℂ) * deriv w t = -c * ∫ s in (0 : ℝ)..t, ((A α β s : ℝ) : ℂ) * w s := by
    intro t ht ht1
    have hderiv : ∀ s : ℝ, 0 < s → HasDerivAt (fun x => ((A α β x : ℝ) : ℂ) * deriv w x)
        (-c * (((A α β s : ℝ) : ℂ) * w s)) s := fun s hs => by
      have hA_d : HasDerivAt (fun x => ((A α β x : ℝ) : ℂ)) ((deriv (A α β) s : ℝ) : ℂ) s := by
        rw [(hasDerivAt_A α β hs).deriv]; exact (hasDerivAt_A α β hs).ofReal_comp
      refine (hA_d.mul (hw_d2 s).differentiableAt.hasDerivAt).congr_deriv ?_
      have hode_s := hw_ode s hs
      have hAs_ne : ((A α β s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (A_pos α β hs))
      have h1 : ((A α β s : ℝ) : ℂ) * (deriv (deriv w) s + ((deriv (A α β) s / A α β s : ℝ) : ℂ) * deriv w s) =
          ((A α β s : ℝ) : ℂ) * (-c * w s) := congrArg (((A α β s : ℝ) : ℂ) * ·) hode_s
      push_cast at h1 ⊢
      field_simp [hAs_ne] at h1
      linear_combination h1
    have hftc : ∀ ε : ℝ, 0 < ε → ε < t →
        ((A α β t : ℝ) : ℂ) * deriv w t - ((A α β ε : ℝ) : ℂ) * deriv w ε =
          -c * ∫ s in ε..t, ((A α β s : ℝ) : ℂ) * w s := fun ε hε hεt => by
      have hint_εt : IntervalIntegrable (fun s => -c * (((A α β s : ℝ) : ℂ) * w s)) volume ε t :=
        (intervalIntegrable_of_Ioc (le_of_lt hεt) ((hAw_int t ht ht1).mono_set (Ioc_subset_Ioc_left (le_of_lt hε)))).const_mul (-c)
      rw [← intervalIntegral.integral_const_mul]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hderiv s (by rw [Set.uIcc_of_le (le_of_lt hεt)] at hs; linarith [hs.1])) hint_εt).symm
    have hlim_l : Tendsto (fun ε : ℝ => ((A α β t : ℝ) : ℂ) * deriv w t - ((A α β ε : ℝ) : ℂ) * deriv w ε)
        (𝓝[>] 0) (𝓝 (((A α β t : ℝ) : ℂ) * deriv w t)) := by simpa using tendsto_const_nhds.sub hAw'_lim
    have hlim_r : Tendsto (fun ε : ℝ => -c * ∫ s in ε..t, ((A α β s : ℝ) : ℂ) * w s)
        (𝓝[>] 0) (𝓝 (-c * ∫ s in (0 : ℝ)..t, ((A α β s : ℝ) : ℂ) * w s)) := by
      have hi_u : IntegrableOn (fun s => ((A α β s : ℝ) : ℂ) * w s) (Set.uIcc 0 t) volume := by
        rw [Set.uIcc_of_le (le_of_lt ht), integrableOn_Icc_iff_integrableOn_Ioc]; exact hAw_int t ht ht1
      have hc := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t) hi_u
      rw [Set.uIcc_of_le (le_of_lt ht)] at hc
      have h0 : Tendsto (fun ε : ℝ => ∫ s in (0 : ℝ)..ε, ((A α β s : ℝ) : ℂ) * w s) (𝓝[>] 0) (𝓝 0) := by
        have h1 := (hc 0 ⟨le_rfl, le_of_lt ht⟩).mono_left (nhdsWithin_mono 0 (s := Ioo 0 t) fun x hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
        rw [nhdsWithin_Ioo_eq_nhdsGT ht] at h1
        simpa using h1
      have hsub : Tendsto (fun ε : ℝ => ∫ s in ε..t, ((A α β s : ℝ) : ℂ) * w s) (𝓝[>] 0)
          (𝓝 (∫ s in (0 : ℝ)..t, ((A α β s : ℝ) : ℂ) * w s)) := by
        have h1 := tendsto_const_nhds (x := ∫ s in (0 : ℝ)..t, ((A α β s : ℝ) : ℂ) * w s) |>.sub h0
        rw [sub_zero] at h1
        refine h1.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
        have hi0ε : IntervalIntegrable (fun s => ((A α β s : ℝ) : ℂ) * w s) volume 0 ε :=
          intervalIntegrable_of_Ioc (le_of_lt hε.1) ((hAw_int t ht ht1).mono_set (Ioc_subset_Ioc_right (le_of_lt hε.2)))
        have hiεt : IntervalIntegrable (fun s => ((A α β s : ℝ) : ℂ) * w s) volume ε t :=
          intervalIntegrable_of_Ioc (le_of_lt hε.2) ((hAw_int t ht ht1).mono_set (Ioc_subset_Ioc_left (le_of_lt hε.1)))
        linear_combination -(intervalIntegral.integral_add_adjacent_intervals hi0ε hiεt)
      exact tendsto_const_nhds.mul hsub
    have hev : (fun ε : ℝ => ((A α β t : ℝ) : ℂ) * deriv w t - ((A α β ε : ℝ) : ℂ) * deriv w ε) =ᶠ[𝓝[>] 0]
        (fun ε : ℝ => -c * ∫ s in ε..t, ((A α β s : ℝ) : ℂ) * w s) := by
      filter_upwards [Ioo_mem_nhdsGT ht] with ε hε; exact hftc ε hε.1 hε.2
    exact tendsto_nhds_unique hlim_l (hlim_r.congr' hev.symm)
  -- Bound `(∫_0^t A(s) ds) / (t * A(t)) ≤ C_A` on `(0, 1]` using `integral_A_div_t_A_tendsto` with `φ = 1`
  obtain ⟨hA1_int, hA1_lim⟩ := integral_A_div_t_A_tendsto hα β (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℂ)) (Icc 0 1))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp hA1_lim 1 one_pos
  set CA : ℝ := 1 / (2 * α + 2) + 1
  have hCA_pos : 0 < CA := by
    dsimp only [CA]
    have h2 : 0 < 2 * α + 2 := by linarith
    positivity
  set δ : ℝ := min (min δ₀ 1) (1 / (2 * (‖c‖ + 1) * CA + 1))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₀_pos one_pos) (by positivity)
  have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_lt_δ₀ : δ / 2 < δ₀ := lt_of_lt_of_le (half_lt_self hδ_pos) ((min_le_left _ _).trans (min_le_left _ _))
  -- Prove `w = 0` on `[0, δ/2]` by contraction!
  set δ₁ : ℝ := δ / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hδ_pos
  have hw_zero_small : ∀ t ∈ Icc (0 : ℝ) δ₁, w t = 0 := by
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr (le_of_lt hδ₁_pos)⟩
      (continuous_norm.comp_continuousOn hw_cd.continuous.continuousOn)
    set Mw := ‖w t₀‖
    have hMw_le : Mw ≤ (1 / 2 : ℝ) * Mw := by
      rcases eq_or_lt_of_le ht₀_mem.1 with ht0 | ht0
      · simp [Mw, ← ht0, hw0]
      have hw'_bd : ∀ s ∈ Icc (0 : ℝ) t₀, ‖deriv w s‖ ≤ ‖c‖ * CA * δ₁ * Mw := by
        intro s hs
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · simp [hw'0]; positivity
        have hs1 : s ≤ 1 := hs.2.trans (ht₀_mem.2.trans ((half_le_self (le_of_lt hδ_pos)).trans hδ_le1))
        have hs_lt : s < δ₀ := lt_of_le_of_lt (hs.2.trans ht₀_mem.2) hδ_lt_δ₀
        have hAs_pos : 0 < A α β s := A_pos α β hs0
        have hAw_bd : ‖∫ x in (0 : ℝ)..s, ((A α β x : ℝ) : ℂ) * w x‖ ≤ (∫ x in (0 : ℝ)..s, A α β x) * Mw := by
          have hint_A : IntervalIntegrable (A α β) volume 0 s := by
            have := hA1_int s hs0 hs1
            have hnorm : IntegrableOn (fun x => ‖((A α β x : ℝ) : ℂ) * 1‖) (Ioc 0 s) volume := this.norm
            refine intervalIntegrable_of_Ioc (le_of_lt hs0) (hnorm.congr_fun (fun x hx => ?_) measurableSet_Ioc)
            simp [abs_of_pos (A_pos α β hx.1)]
          have hle : ‖∫ x in (0 : ℝ)..s, ((A α β x : ℝ) : ℂ) * w x‖ ≤ ∫ x in (0 : ℝ)..s, A α β x * Mw :=
            intervalIntegral.norm_integral_le_of_norm_le (le_of_lt hs0)
              (ae_of_all _ fun x hx => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (A_pos α β hx.1)]
                exact mul_le_mul_of_nonneg_left (ht₀_max ⟨le_of_lt hx.1, hx.2.trans (hs.2.trans ht₀_mem.2)⟩) (le_of_lt (A_pos α β hx.1)))
              (hint_A.mul_const Mw)
          rwa [intervalIntegral.integral_mul_const] at hle
        have hratio : (∫ x in (0 : ℝ)..s, A α β x) / (s * A α β s) ≤ CA := by
          have hclose := hδ₀ hs0 (by rwa [Real.dist_eq, sub_zero, abs_of_pos hs0])
          rw [dist_eq_norm] at hclose
          have hnorm_le : ‖(∫ x in (0 : ℝ)..s, ((A α β x : ℝ) : ℂ) * 1) / (((s * A α β s : ℝ) : ℂ))‖ ≤ CA := by
            have htri := norm_sub_le ((∫ x in (0 : ℝ)..s, ((A α β x : ℝ) : ℂ) * 1) / (((s * A α β s : ℝ) : ℂ)))
              (1 / ((2 * α + 2 : ℝ) : ℂ))
            have h1 : ‖(1 : ℂ) / ((2 * α + 2 : ℝ) : ℂ)‖ = 1 / (2 * α + 2) := by
              rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 2 * α + 2)]
            have h2 := norm_le_norm_sub_add ((∫ x in (0 : ℝ)..s, ((A α β x : ℝ) : ℂ) * 1) / (((s * A α β s : ℝ) : ℂ)))
              (1 / ((2 * α + 2 : ℝ) : ℂ))
            linarith
          have heq : ‖(∫ x in (0 : ℝ)..s, ((A α β x : ℝ) : ℂ) * 1) / (((s * A α β s : ℝ) : ℂ))‖ =
              (∫ x in (0 : ℝ)..s, A α β x) / (s * A α β s) := by
            simp only [mul_one, intervalIntegral.integral_ofReal, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]
            exact abs_of_nonneg (div_nonneg (intervalIntegral.integral_nonneg (le_of_lt hs0) fun x hx => by
              rcases eq_or_lt_of_le hx.1 with rfl | hx0
              · unfold A; simp [Real.sinh_zero, Real.cosh_zero]; exact Real.rpow_nonneg le_rfl _
              · exact le_of_lt (A_pos α β hx0)) (mul_nonneg (le_of_lt hs0) (le_of_lt hAs_pos)))
          rwa [heq] at hnorm_le
        have hAw' := hAw'_eq s hs0 hs1
        have hnorm_w' : ‖deriv w s‖ = ‖c‖ * ‖∫ x in (0 : ℝ)..s, ((A α β x : ℝ) : ℂ) * w x‖ / A α β s := by
          have := congrArg norm hAw'
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hAs_pos] at this
          rw [eq_div_iff (ne_of_gt hAs_pos), mul_comm]; exact this
        rw [hnorm_w']
        calc ‖c‖ * ‖∫ x in (0 : ℝ)..s, ((A α β x : ℝ) : ℂ) * w x‖ / A α β s
            ≤ ‖c‖ * ((∫ x in (0 : ℝ)..s, A α β x) * Mw) / A α β s := by gcongr
          _ = ‖c‖ * ((∫ x in (0 : ℝ)..s, A α β x) / (s * A α β s)) * s * Mw := by field_simp [ne_of_gt hs0, ne_of_gt hAs_pos]
          _ ≤ ‖c‖ * CA * δ₁ * Mw := by
              have hs_le : s ≤ δ₁ := hs.2.trans ht₀_mem.2
              have h1 : ‖c‖ * ((∫ x in (0 : ℝ)..s, A α β x) / (s * A α β s)) ≤ ‖c‖ * CA :=
                mul_le_mul_of_nonneg_left hratio (norm_nonneg c)
              have h2 : (‖c‖ * ((∫ x in (0 : ℝ)..s, A α β x) / (s * A α β s))) * s ≤ (‖c‖ * CA) * δ₁ :=
                mul_le_mul h1 hs_le (le_of_lt hs0) (by positivity)
              exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      have hftc_w : w t₀ = ∫ s in (0 : ℝ)..t₀, deriv w s := by
        have hint : IntervalIntegrable (deriv w) volume 0 t₀ :=
          (((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1 : WithTop ℕ∞) w from hw_cd)).2.2).continuous).intervalIntegrable 0 t₀
        simpa [hw0] using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => (hw_d1 s).congr_deriv (hw'_eq ▸ rfl)) hint).symm
      have hnorm_t0 : Mw ≤ ‖c‖ * CA * δ₁ * Mw * t₀ := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t₀) (C := ‖c‖ * CA * δ₁ * Mw)
          fun s hs => hw'_bd s ⟨le_of_lt (by rw [Set.uIoc_of_le (le_of_lt ht0)] at hs; exact hs.1),
            by rw [Set.uIoc_of_le (le_of_lt ht0)] at hs; exact hs.2⟩
        have hMw_eq : Mw = ‖∫ s in (0 : ℝ)..t₀, deriv w s‖ := by dsimp only [Mw]; rw [hftc_w]
        conv_lhs => rw [hMw_eq]
        simpa [sub_zero, abs_of_pos ht0] using hle
      have hδ₁_sq : ‖c‖ * CA * δ₁ * t₀ ≤ 1 / 2 := by
        have h1 : δ₁ ≤ δ := half_le_self (le_of_lt hδ_pos)
        have h2 : t₀ ≤ 1 := ht₀_mem.2.trans (h1.trans hδ_le1)
        have h3 : δ ≤ 1 / (2 * (‖c‖ + 1) * CA + 1) := min_le_right _ _
        have h4 : (2 * (‖c‖ + 1) * CA + 1) * δ ≤ 1 := by
          rwa [le_div_iff₀ (by positivity : 0 < 2 * (‖c‖ + 1) * CA + 1), mul_comm] at h3
        have h5 : ‖c‖ * CA * δ₁ ≤ 1 / 2 := by
          have ha : ‖c‖ * CA ≤ (‖c‖ + 1) * CA := by nlinarith
          have hb : 2 * (‖c‖ * CA) * δ₁ ≤ (2 * (‖c‖ + 1) * CA + 1) * δ := by
            have : 2 * (‖c‖ * CA) * δ₁ ≤ 2 * (‖c‖ * CA) * δ := mul_le_mul_of_nonneg_left h1 (by positivity)
            have : 2 * (‖c‖ * CA) * δ ≤ (2 * (‖c‖ + 1) * CA + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hδ_pos)
            linarith
          linarith
        have h6 : ‖c‖ * CA * δ₁ * t₀ ≤ ‖c‖ * CA * δ₁ * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
      calc Mw ≤ (‖c‖ * CA * δ₁ * t₀) * Mw := by linarith
        _ ≤ (1 / 2) * Mw := mul_le_mul_of_nonneg_right hδ₁_sq (norm_nonneg _)
    have hMw0 : Mw = 0 := le_antisymm (by linarith) (norm_nonneg _)
    intro t ht
    exact norm_le_zero_iff.mp ((ht₀_max ht).trans (le_of_eq hMw0))
  -- Step 3: `w = 0` on `[δ₁, ∞)` by `gronwall_continuous`!
  have hw_zero_pos : ∀ t : ℝ, 0 ≤ t → w t = 0 := by
    intro t ht
    by_cases ht1 : t ≤ δ₁
    · exact hw_zero_small t ⟨ht, ht1⟩
    · push Not at ht1
      have hw_δ₁ : w δ₁ = 0 := hw_zero_small δ₁ ⟨le_of_lt hδ₁_pos, le_rfl⟩
      have hw'_δ₁ : deriv w δ₁ = 0 := by
        have hev : w =ᶠ[𝓝[≤] δ₁] fun _ => (0 : ℂ) := by
          filter_upwards [Icc_mem_nhdsLE hδ₁_pos] with x hx; exact hw_zero_small x hx
        have h1 : HasDerivWithinAt w 0 (Iic δ₁) δ₁ := (hasDerivWithinAt_const δ₁ (Iic δ₁) (0 : ℂ)).congr_of_eventuallyEq hev hw_δ₁
        have h2 : HasDerivWithinAt w (deriv w δ₁) (Iic δ₁) δ₁ := (hw_d1 δ₁).congr_deriv (hw'_eq ▸ rfl) |>.hasDerivWithinAt
        rw [← h2.derivWithin (uniqueDiffWithinAt_Iic δ₁), h1.derivWithin (uniqueDiffWithinAt_Iic δ₁)]
      -- Apply `gronwall_continuous` to `E(s) = ‖w s‖ + ‖deriv w s‖` on `[δ₁, t]`
      let E : ℝ → ℝ := fun s => ‖w s‖ + ‖deriv w s‖
      have hA_ratio_cont : ContinuousOn (fun s : ℝ => ‖((deriv (A α β) s / A α β s : ℝ) : ℂ)‖) (Icc δ₁ t) := by
        have hc : ContinuousOn (fun s : ℝ => (2 * α + 1) * (Real.cosh s / Real.sinh s) +
            (2 * β + 1) * (Real.sinh s / Real.cosh s)) (Icc δ₁ t) :=
          (continuousOn_const.mul (Real.continuous_cosh.continuousOn.div Real.continuous_sinh.continuousOn
            fun s hs => ne_of_gt (Real.sinh_pos_iff.mpr (lt_of_lt_of_le hδ₁_pos hs.1)))).add
          (continuousOn_const.mul (Real.continuous_sinh.continuousOn.div Real.continuous_cosh.continuousOn
            fun s _ => ne_of_gt (Real.cosh_pos s)))
        exact (continuous_norm.comp_continuousOn (Complex.continuous_ofReal.comp_continuousOn hc)).congr fun s hs => by
          simp only [Function.comp_apply]
          rw [(hasDerivAt_A α β (lt_of_lt_of_le hδ₁_pos hs.1)).deriv,
            mul_div_cancel_right₀ _ (ne_of_gt (A_pos α β (lt_of_lt_of_le hδ₁_pos hs.1)))]
      obtain ⟨MA, hMA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_ratio_cont
      set K : ℝ := 1 + ‖c‖ + max MA 0
      have hw'_cont : Continuous (deriv w) := ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1 : WithTop ℕ∞) w from hw_cd)).2.2).continuous
      have hw''_cont : Continuous (deriv (deriv w)) := by
        have h1 : ContDiff ℝ ((0 : ℕ) + 1 : WithTop ℕ∞) (deriv w) :=
          (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1 : WithTop ℕ∞) w from hw_cd)).2.2
        exact (contDiff_succ_iff_deriv.mp h1).2.2.continuous
      have hE_cont : ContinuousOn E (Icc δ₁ t) := (continuous_norm.comp hw_cd.continuous).add (continuous_norm.comp hw'_cont) |>.continuousOn
      have hineq : ∀ s ∈ Icc δ₁ t, E s ≤ 0 + ∫ x in δ₁..s, K * E x := by
        intro s hs
        rw [zero_add]
        have h1 : w s = ∫ x in δ₁..s, deriv w x := by
          simpa [hw_δ₁] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x _ => (hw_d1 x).congr_deriv (hw'_eq ▸ rfl)) (hw'_cont.intervalIntegrable δ₁ s)).symm
        have h2 : deriv w s = ∫ x in δ₁..s, deriv (deriv w) x := by
          simpa [hw'_δ₁] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x _ => (hw_d2 x).differentiableAt.hasDerivAt) (hw''_cont.intervalIntegrable δ₁ s)).symm
        have hn1 : ‖w s‖ ≤ ∫ x in δ₁..s, ‖deriv w x‖ := by
          rw [h1]; exact intervalIntegral.norm_integral_le_integral_norm hs.1
        have hn2 : ‖deriv w s‖ ≤ ∫ x in δ₁..s, (‖c‖ * ‖w x‖ + max MA 0 * ‖deriv w x‖) := by
          rw [h2]
          refine intervalIntegral.norm_integral_le_of_norm_le hs.1 (ae_of_all _ fun x hx => ?_)
            (((continuous_const.mul (continuous_norm.comp hw_cd.continuous)).add
              (continuous_const.mul (continuous_norm.comp hw'_cont))).intervalIntegrable δ₁ s)
          have hx0 : 0 < x := lt_of_lt_of_le hδ₁_pos (le_of_lt hx.1)
          have hx_mem : x ∈ Icc δ₁ t := ⟨le_of_lt hx.1, hx.2.trans hs.2⟩
          have hode_x : deriv (deriv w) x = -c * w x - ((deriv (A α β) x / A α β x : ℝ) : ℂ) * deriv w x := by
            linear_combination hw_ode x hx0
          rw [hode_x]
          have hMAx : ‖((deriv (A α β) x / A α β x : ℝ) : ℂ)‖ ≤ max MA 0 := by
            have := (hMA x hx_mem).trans (le_max_left MA 0)
            rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
          calc ‖-c * w x - ((deriv (A α β) x / A α β x : ℝ) : ℂ) * deriv w x‖
              ≤ ‖-c * w x‖ + ‖((deriv (A α β) x / A α β x : ℝ) : ℂ) * deriv w x‖ := norm_sub_le _ _
            _ = ‖c‖ * ‖w x‖ + ‖((deriv (A α β) x / A α β x : ℝ) : ℂ)‖ * ‖deriv w x‖ := by rw [norm_mul, norm_mul, norm_neg]
            _ ≤ ‖c‖ * ‖w x‖ + max MA 0 * ‖deriv w x‖ := by gcongr
        have hsum : E s ≤ ∫ x in δ₁..s, (‖deriv w x‖ + (‖c‖ * ‖w x‖ + max MA 0 * ‖deriv w x‖)) := by
          have hi1 : IntervalIntegrable (fun x => ‖deriv w x‖) volume δ₁ s :=
            (continuous_norm.comp hw'_cont).intervalIntegrable δ₁ s
          have hi2 : IntervalIntegrable (fun x => ‖c‖ * ‖w x‖ + max MA 0 * ‖deriv w x‖) volume δ₁ s :=
            ((continuous_const.mul (continuous_norm.comp hw_cd.continuous)).add
              (continuous_const.mul (continuous_norm.comp hw'_cont))).intervalIntegrable δ₁ s
          rw [intervalIntegral.integral_add hi1 hi2]
          exact add_le_add hn1 hn2
        refine hsum.trans (intervalIntegral.integral_mono_on hs.1
          (((continuous_norm.comp hw'_cont).add ((continuous_const.mul (continuous_norm.comp hw_cd.continuous)).add
            (continuous_const.mul (continuous_norm.comp hw'_cont)))).intervalIntegrable δ₁ s)
          ((continuousOn_const.mul (hE_cont.mono (Icc_subset_Icc_right hs.2))).intervalIntegrable_of_Icc hs.1)
          fun x _ => ?_)
        dsimp only [E, K]
        nlinarith [norm_nonneg (w x), norm_nonneg (deriv w x), norm_nonneg c, le_max_right MA 0]
      have hgron := gronwall_continuous (le_of_lt ht1) le_rfl hE_cont continuousOn_const
        (fun _ _ => by positivity) hineq t ⟨le_of_lt ht1, le_rfl⟩
      rw [zero_mul] at hgron
      exact norm_le_zero_iff.mp (by linarith [norm_nonneg (deriv w t)])
  ext t
  have hwt : w t = 0 := by
    rcases le_or_gt 0 t with ht | ht
    · exact hw_zero_pos t ht
    · rw [← hw_even t]; exact hw_zero_pos (-t) (by linarith)
  exact sub_eq_zero.mp hwt

end OMA.P_mo_443831

open OMA.S_mo_443831 OMA.P_mo_443831 in
theorem OMA.solution : type_of% @OMA.S_mo_443831.main := by
  intro α β hα _hαp _hαm
  refine ⟨aCoeff α (β : ℝ), fun z => aCoeff_zero α (β : ℝ) z,
    fun m => differentiableOn_aCoeff α (β : ℝ) m, ?_, ?_⟩
  · -- Existence of `IsJacobiFun α (β : ℝ) lam φ` for every `lam ≠ 0`
    obtain ⟨C, hC_pos, hRem⟩ := exists_remainder_sol hα β 0
    intro lam hlam
    obtain ⟨R, R', hRd1, hRd2, hRbd⟩ := hRem lam hlam
    obtain ⟨φ, hφ, _⟩ := exists_jacobiFun_of_remainder hα β 0 hlam hC_pos hRd1 hRd2 hRbd
    exact ⟨φ, hφ⟩
  · -- Remainder bounds for every `M : ℕ`
    intro M
    obtain ⟨C, hC_pos, hRem⟩ := exists_remainder_sol hα β M
    refine ⟨C, hC_pos, fun lam φ hlam hφ t ht => ?_⟩
    obtain ⟨R, R', hRd1, hRd2, hRbd⟩ := hRem lam hlam
    obtain ⟨φ_M, hφ_M, hrem_eq⟩ := exists_jacobiFun_of_remainder hα β M hlam hC_pos hRd1 hRd2 hRbd
    have hφ_eq : φ = φ_M := isJacobiFun_unique hα (β : ℝ) lam hφ hφ_M
    subst hφ_eq
    have hRt : remainder α (β : ℝ) (aCoeff α (β : ℝ)) M lam φ t = R t := hrem_eq t ht
    have hR't : deriv (remainder α (β : ℝ) (aCoeff α (β : ℝ)) M lam φ) t = R' t := by
      have hev : remainder α (β : ℝ) (aCoeff α (β : ℝ)) M lam φ =ᶠ[𝓝 t] R := by
        filter_upwards [Ioi_mem_nhds ht] with x hx; exact hrem_eq x hx
      exact ((hRd1 t ht).congr_of_eventuallyEq hev).deriv
    simpa only [hRt, hR't] using hRbd t ht
