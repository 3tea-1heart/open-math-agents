import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R5.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R5.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H2_R2

/-!
## A finite moment criterion at the absolutely convergent point 2

Write f(k) for the Dirichlet coefficients. The four estimates below concern only
finite sums. For n ≥ 0 the inner cutoff a(n,M) sums
f(k) (log k)^n / (k² n!) over 1 ≤ k < M. The two cutoffs are nested. For any
chosen outer length N the inner cutoff must be arbitrarily large. The witnesses
for the different estimates need not coincide.

An absolute bound at 7/4 gives convergence of every logarithmic moment at 2.
The Taylor expansion in the coordinate 2−s then has coefficients c(n) obtained
by taking M to infinity. A uniform weighted bound, cancellation and separation
give respectively summability with one derivative, zero total mass and a nonzero
first moment. The proof identifies the analytic sum with the given continuation
where needed inside the open disk. At the boundary it proves that both L'(x)
and L(x)/(x−1) approach the negative first moment. No value for L(1) is required.
The resulting band holds eventually from the right.

The estimates remain arithmetic questions. In particular, neither central
vanishing nor an identity for the order of the continuation is an input.
-/

open Filter Topology Set

/-- An absolute Dirichlet sum bound strictly to the left of the expansion point. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → Module.finrank ℤ E.Point = 1 →
    let f := fun k : ℕ => (((E : WeierstrassCurve K).LFunction k : ℤ) : ℂ)
    ∃ A : ℝ, ∀ M : ℕ, ∑ k ∈ Finset.range M, ‖LSeries.term f (7/4) k‖ ≤ A

/-- Uniform control of the weighted absolute moments along cofinal cutoffs. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → Module.finrank ℤ E.Point = 1 →
    let f := fun k : ℕ => (((E : WeierstrassCurve K).LFunction k : ℤ) : ℂ)
    let a := fun n M : ℕ =>
      (∑ k ∈ Finset.range M, LSeries.term (LSeries.logMul^[n] f) 2 k) / (n.factorial : ℂ)
    ∃ B : ℝ, ∃ᶠ N : ℕ in atTop, ∃ᶠ M : ℕ in atTop,
      ∑ n ∈ Finset.range N, ((n:ℝ) + 1) * ‖a n M‖ ≤ B

/-- Cancellation of the unweighted finite sums along arbitrarily late cutoffs. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → Module.finrank ℤ E.Point = 1 →
    let f := fun k : ℕ => (((E : WeierstrassCurve K).LFunction k : ℤ) : ℂ)
    let a := fun n M : ℕ =>
      (∑ k ∈ Finset.range M, LSeries.term (LSeries.logMul^[n] f) 2 k) / (n.factorial : ℂ)
    ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop, ∃ᶠ M : ℕ in atTop,
      ‖∑ n ∈ Finset.range N, a n M‖ ≤ ε

/-- Separation from zero for the first moment along arbitrarily late cutoffs. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → Module.finrank ℤ E.Point = 1 →
    let f := fun k : ℕ => (((E : WeierstrassCurve K).LFunction k : ℤ) : ℂ)
    let a := fun n M : ℕ =>
      (∑ k ∈ Finset.range M, LSeries.term (LSeries.logMul^[n] f) 2 k) / (n.factorial : ℂ)
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ᶠ M : ℕ in atTop,
      δ ≤ ‖∑ n ∈ Finset.range N, (n : ℂ) * a n M‖

/-- The two signs in the derivative expansion cancel in the coordinate 2−s. -/
lemma taylor_left (f c : ℕ → ℂ)
    (ha : LSeries.abscissaOfAbsConv f < ((2 : ℂ).re : EReal))
    (hc : ∀ n, c n = LSeries (LSeries.logMul^[n] f) 2 / (n.factorial : ℂ)) :
    ∀ᶠ z : ℂ in 𝓝 2, HasSum (fun n => c n * (2 - z)^n) (LSeries f z) := by
  have a : AnalyticAt ℂ (LSeries f) 2 := LSeries_analyticOnNhd f 2 ha
  have h : Tendsto (fun z : ℂ => z - 2) (𝓝 2) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun z : ℂ => z) (𝓝 2) (𝓝 2)).sub_const (2 : ℂ)
  filter_upwards [h.eventually a.hasFPowerSeriesAt.eventually_hasSum] with z hz
  rw [add_sub_cancel] at hz
  refine hz.congr_fun fun n => ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, FormalMultilinearSeries.coeff_ofScalars,
      smul_eq_mul, LSeries_iteratedDeriv n ha, hc, show 2 - z = -1 * (z-2) by ring, mul_pow]
  ring

lemma disk_value (c : ℕ → ℂ) (h : Summable c) (z : ℂ) (hz : ‖2-z‖ ≤ 1) :
    Summable (fun n => c n * (2-z)^n) := by
  apply Summable.of_norm_bounded h.norm
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

/-- One weighted moment majorizes the differentiated series on the open disk. -/
lemma disk_deriv (c : ℕ → ℂ) (hc : Summable c)
    (hw : Summable (fun n : ℕ => (n : ℂ) * c n)) (z : ℂ) (hz : z ∈ Metric.ball (2 : ℂ) 1) :
    HasDerivAt (fun w : ℂ => ∑' n, c n * (2-w)^n)
      (∑' n : ℕ, -((n : ℂ) * c n) * (2-z)^(n-1)) z := by
  have hb (w : ℂ) (h : w ∈ Metric.ball (2 : ℂ) 1) : ‖2-w‖ ≤ 1 := by
    rw [← dist_eq_norm, dist_comm]
    exact (Metric.mem_ball.mp h).le
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n w => c n * (2-w)^n)
    (g' := fun (n : ℕ) w => -((n : ℂ) * c n) * (2-w)^(n-1))
    hw.norm Metric.isOpen_ball (Metric.isConnected_ball zero_lt_one).isPreconnected ?_ ?_
    hz (disk_value c hc z (hb z hz)) hz
  · intro n w _
    rw [show -((n : ℂ) * c n) * (2-w)^(n-1) =
      c n * (n * (2-w)^(n-1) * (-1)) by ring]
    exact (((hasDerivAt_id' w).const_sub (2 : ℂ)).pow n).const_mul (c n)
  · intro n w h
    rw [norm_mul, norm_neg, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hb w h))

/-- Meromorphic uniqueness gives a punctured equality. Continuity gives the value. -/
lemma eq_disk (f g : ℂ → ℂ) (hf : Meromorphic f)
    (hg : ∀ w ∈ Metric.ball (2 : ℂ) 1, DifferentiableAt ℂ g w)
    (he : f =ᶠ[𝓝 2] g) (x : ℂ) (hx : x ∈ Metric.ball (2 : ℂ) 1) (ha : AnalyticAt ℂ f x) :
    f x = g x := by
  have dg : DifferentiableOn ℂ g (Metric.ball (2 : ℂ) 1) :=
    fun z hz => (hg z hz).differentiableWithinAt
  have mer : MeromorphicOn (f - g) (Metric.ball (2 : ℂ) 1) :=
    fun z hz => (hf z).sub (dg.analyticAt (Metric.isOpen_ball.mem_nhds hz)).meromorphicAt
  have ht : meromorphicOrderAt (f - g) 2 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    exact (he.filter_mono nhdsWithin_le_nhds).mono fun z h => sub_eq_zero.mpr h
  have hm : meromorphicOrderAt (f - g) x = ⊤ := by
    by_contra h
    exact (mer.exists_meromorphicOrderAt_ne_top_iff_forall
      (Metric.isConnected_ball zero_lt_one)).mp ⟨⟨x,hx⟩, h⟩
        ⟨2, Metric.mem_ball_self zero_lt_one⟩ ht
  exact tendsto_nhds_unique_of_eventuallyEq
    (ha.continuousAt.continuousWithinAt (s := {x}ᶜ))
    (hg x hx).continuousAt.continuousWithinAt
    ((meromorphicOrderAt_eq_top_iff.mp hm).mono fun z h => sub_eq_zero.mp h)

lemma near_right :
    ∀ᶠ x : ℝ in 𝓝[>] 1, (x : ℂ) ∈ Metric.ball (2 : ℂ) 1 ∧ (x : ℂ) ≠ 1 := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (1 : ℝ) < 2 by norm_num)).filter_mono nhdsWithin_le_nhds] with x hx ht
  change (1 : ℝ) < x at hx
  have h : ‖(x : ℂ) - 2‖ < 1 := by
    rw [show (x : ℂ) - 2 = ((x - 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  exact ⟨by rwa [Metric.mem_ball, dist_eq_norm], by exact_mod_cast hx.ne'⟩

lemma right_cast : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝 (1 : ℂ)) := by
  simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
    (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))

lemma moments_dominated (c : ℕ → ℂ) (hw : Summable (fun n : ℕ => (n : ℂ) * c n))
    (p : ℕ → ℂ → ℂ) (hp : ∀ n, ContinuousAt (p n) 1)
    (hb : ∀ n (w : ℂ), ‖w‖ ≤ 1 → ‖p n w‖ ≤ (n : ℝ))
    (hp1 : ∀ n, p n 1 = (n : ℂ)) :
    Tendsto (fun x : ℝ => ∑' n, -c n * p n (2 - (x : ℂ))) (𝓝[>] 1)
      (𝓝 (-(∑' n : ℕ, (n : ℂ) * c n))) := by
  rw [← tsum_neg]
  refine tendsto_tsum_of_dominated_convergence hw.norm ?_ ?_
  · intro n
    have t : Tendsto (fun x : ℝ => 2 - (x : ℂ)) (𝓝[>] 1) (𝓝 1) := by
      simpa only [show (2 : ℂ) - 1 = 1 by norm_num] using right_cast.const_sub 2
    simpa only [hp1, Function.comp_apply, neg_mul, mul_neg, mul_comm] using
      (((hp n).tendsto.comp t).const_mul (-c n))
  · filter_upwards [near_right] with x hx n
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_natCast, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply hb
    rw [← dist_eq_norm, dist_comm]
    exact (Metric.mem_ball.mp hx.1).le

lemma geometric_bound (n : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖∑ j ∈ Finset.range n, w^j‖ ≤ (n : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.range n)
    (f := fun j => ‖w^j‖) (g := fun _ => (1 : ℝ))
    (fun j _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw))

/-- Cancellation rewrites the quotient as a sum of geometric polynomials. -/
lemma series_slope (c : ℕ → ℂ) (hc : HasSum c 0)
    (z : ℂ) (hz : z ∈ Metric.ball (2 : ℂ) 1) (hne : z ≠ 1) :
    (∑' n, c n * (2-z)^n) / (z-1) = ∑' n, -c n * (∑ j ∈ Finset.range n, (2-z)^j) := by
  have hwz : ‖2-z‖ ≤ 1 := by
    rw [← dist_eq_norm, dist_comm]
    exact (Metric.mem_ball.mp hz).le
  have hsum := ((disk_value c hc.summable z hwz).hasSum.sub hc).div_const (z-1)
  rw [sub_zero] at hsum
  rw [← hsum.tsum_eq]
  refine tsum_congr fun n => ?_
  have h : z - 1 ≠ 0 := sub_ne_zero.mpr hne
  rw [div_eq_iff h]
  linear_combination -c n * mul_geom_sum (2-z) n

/-- The radial derivative and slope have the same nonzero limit. -/
lemma disk_band (L : ℂ → ℂ) (c : ℕ → ℂ) (hm : Meromorphic L)
    (hlocal : ∀ᶠ z : ℂ in 𝓝 2, HasSum (fun n => c n * (2 - z)^n) (L z))
    (hc : HasSum c 0) (hw : Summable (fun n : ℕ => (n : ℂ) * c n))
    (hn : (∑' n : ℕ, (n : ℂ) * c n) ≠ 0) :
    ∀ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).re - 1| ≤ 1 / 2 := by
  let F := fun w : ℂ => ∑' n, c n * (2-w)^n
  let M := -(∑' n : ℕ, (n : ℂ) * c n)
  have hM : M ≠ 0 := neg_ne_zero.mpr hn
  have Hd : ∀ w ∈ Metric.ball (2 : ℂ) 1, DifferentiableAt ℂ F w :=
    fun w hw' => (disk_deriv c hc.summable hw w hw').differentiableAt
  have h0 : L =ᶠ[𝓝 2] F := hlocal.mono fun _ hz => hz.tsum_eq.symm
  have ha : ∀ᶠ x : ℝ in 𝓝[>] 1, L =ᶠ[𝓝 (x : ℂ)] F := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨right_cast, near_right.mono fun _ h => h.2⟩
    filter_upwards [near_right, ht.eventually (hm 1).eventually_analyticAt] with x hx hax
    filter_upwards [Metric.isOpen_ball.eventually_mem hx.1, hax.eventually_analyticAt] with w hw' haw
    exact eq_disk L F hm Hd h0 w hw' haw
  have hs : Tendsto (fun x : ℝ => L (x : ℂ) / ((x : ℂ)-1)) (𝓝[>] 1) (𝓝 M) := by
    have t := moments_dominated c hw (fun n w => ∑ j ∈ Finset.range n, w^j)
      (by intro n; fun_prop) geometric_bound (by intro n; simp)
    apply t.congr'
    filter_upwards [near_right, ha] with x hx h
    rw [h.eq_of_nhds]
    exact (series_slope c hc x hx.1 hx.2).symm
  have hd : Tendsto (fun x : ℝ => deriv L (x : ℂ)) (𝓝[>] 1) (𝓝 M) := by
    have t := moments_dominated c hw (fun n w => (n : ℂ) * w^(n-1))
      (by intro n; fun_prop) (by
        intro n w h
        rw [norm_mul, Complex.norm_natCast, norm_pow]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) h))
      (by intro n; simp)
    apply t.congr'
    filter_upwards [near_right, ha] with x hx h
    rw [h.deriv_eq]
    refine Eq.trans ?_ (disk_deriv c hc.summable hw x hx.1).deriv.symm
    refine tsum_congr fun n => ?_
    ring
  have hp : Tendsto (fun x : ℝ => ((x : ℂ)-1) * logDeriv L (x : ℂ)) (𝓝[>] 1) (𝓝 1) := by
    have t := hd.div hs hM
    rw [div_self hM] at t
    apply t.congr
    intro x
    simp only [Pi.div_apply, logDeriv_apply, div_div_eq_mul_div]
    ring
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hp
  filter_upwards [hs.eventually_ne hM, hr.eventually (Metric.ball_mem_nhds _ (show (0:ℝ)<1/2 by norm_num))] with x hx h
  refine ⟨fun hL => hx (by rw [hL,zero_div]), ?_⟩
  simpa only [Function.comp_apply, Complex.one_re, Real.dist_eq] using (Metric.mem_ball.mp h).le


/-- Pass to the inner limit for fixed N before using the outer subsequences. -/
lemma moment_tests (a : ℕ → ℕ → ℂ) (c : ℕ → ℂ)
    (ha : ∀ n, Tendsto (a n) atTop (𝓝 (c n)))
    (hbound : ∃ B : ℝ, ∃ᶠ N : ℕ in atTop, ∃ᶠ M : ℕ in atTop,
      ∑ n ∈ Finset.range N, ((n:ℝ) + 1) * ‖a n M‖ ≤ B)
    (hzero : ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop, ∃ᶠ M : ℕ in atTop,
      ‖∑ n ∈ Finset.range N, a n M‖ ≤ ε)
    (hgap : ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ᶠ M : ℕ in atTop,
      δ ≤ ‖∑ n ∈ Finset.range N, (n : ℂ) * a n M‖) :
    HasSum c 0 ∧ Summable (fun n : ℕ => (n : ℂ) * c n) ∧
      (∑' n : ℕ, (n : ℂ) * c n) ≠ 0 := by
  obtain ⟨B,hB⟩ := hbound
  have hb : Summable (fun n : ℕ => ((n:ℝ) + 1) * ‖c n‖) := by
    refine summable_of_sum_range_le (c := B) (fun _ => by positivity) ?_
    intro N
    obtain ⟨P,hP,h⟩ := frequently_atTop.mp hB N
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hP)
      (fun _ _ _ => by positivity)) ?_
    exact le_of_tendsto_of_frequently (tendsto_finsetSum (Finset.range P)
      (fun n _ => (ha n).norm.const_mul ((n:ℝ) + 1))) h
  have hc : Summable c := by
    apply Summable.of_norm_bounded hb
    intro n
    exact le_mul_of_one_le_left (norm_nonneg _) (by simp)
  have hw : Summable (fun n : ℕ => (n : ℂ) * c n) := by
    apply Summable.of_norm_bounded hb
    intro n
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _)
  refine ⟨?_, hw, ?_⟩
  · have he : ∑' n, c n = 0 := by
      by_contra hn
      have hp := norm_pos_iff.mpr hn
      have hle : ‖∑' n, c n‖ ≤ ‖∑' n, c n‖ / 2 := by
        apply le_of_tendsto_of_frequently hc.hasSum.tendsto_sum_nat.norm
        refine (hzero _ (half_pos hp)).mono fun N hN => ?_
        exact le_of_tendsto_of_frequently
          (tendsto_finsetSum (Finset.range N) (fun n _ => ha n)).norm hN
      linarith
    exact he ▸ hc.hasSum
  · obtain ⟨δ,hδ,hg⟩ := hgap
    have hle : δ ≤ ‖∑' n : ℕ, (n : ℂ) * c n‖ := by
      apply ge_of_tendsto_of_frequently hw.hasSum.tendsto_sum_nat.norm
      refine hg.mono fun N hN => ?_
      exact ge_of_tendsto_of_frequently (tendsto_finsetSum (Finset.range N)
        (fun n _ => (ha n).const_mul (n : ℂ))).norm hN
    exact norm_pos_iff.mp (lt_of_lt_of_le hδ hle)

lemma inner_cutoff (f : ℕ → ℂ) (ha : LSeries.abscissaOfAbsConv f < ((2 : ℂ).re : EReal))
    (n : ℕ) :
    Tendsto (fun M : ℕ => (∑ k ∈ Finset.range M,
      LSeries.term (LSeries.logMul^[n] f) 2 k) / (n.factorial : ℂ)) atTop
      (𝓝 (LSeries (LSeries.logMul^[n] f) 2 / (n.factorial : ℂ))) := by
  have hc : LSeries.abscissaOfAbsConv (LSeries.logMul^[n] f) = LSeries.abscissaOfAbsConv f := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', LSeries.abscissaOfAbsConv_logMul, ih]
  have h : Summable (LSeries.term (LSeries.logMul^[n] f) 2) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by rw [hc]; exact ha)
  exact h.hasSum.tendsto_sum_nat.div_const _

lemma coefficient_test (f : ℕ → ℂ)
    (h : ∃ A : ℝ, ∀ M : ℕ, ∑ k ∈ Finset.range M, ‖LSeries.term f (7/4) k‖ ≤ A) :
    LSeries.abscissaOfAbsConv f < ((2 : ℂ).re : EReal) := by
  obtain ⟨A,hA⟩ := h
  have ha : LSeriesSummable f (7 / 4) :=
    summable_norm_iff.mp (summable_of_sum_range_le (fun n => norm_nonneg _) hA)
  apply lt_of_le_of_lt ha.abscissaOfAbsConv_le
  norm_num

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5.H2 := by
  intro h₁ h₂ h₃ h₄ K _ _ _ E _ L hL hr
  let f := fun k : ℕ => (((E : WeierstrassCurve K).LFunction k : ℤ) : ℂ)
  let a := fun n M : ℕ =>
    (∑ k ∈ Finset.range M, LSeries.term (LSeries.logMul^[n] f) 2 k) / (n.factorial : ℂ)
  let c := fun n : ℕ => LSeries (LSeries.logMul^[n] f) 2 / (n.factorial : ℂ)
  have ha := coefficient_test f (h₁ K E L hL hr)
  obtain ⟨hz, hw, hn⟩ := moment_tests a c (inner_cutoff f ha)
    (h₂ K E L hL hr) (h₃ K E L hL hr) (h₄ K E L hL hr)
  have hs : ∀ᶠ z : ℂ in 𝓝 2, HasSum (fun n => c n * (2 - z)^n) (L z) := by
    filter_upwards [taylor_left f c ha (fun _ => rfl),
      (Complex.isOpen_re_gt (3/2)).mem_nhds (show (2 : ℂ) ∈ {z : ℂ | 3/2 < z.re} by norm_num)]
      with z he h
    rw [hL.2 z h]
    exact he
  exact (disk_band L c hL.1 hs hz hw hn).frequently

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H2_R2
