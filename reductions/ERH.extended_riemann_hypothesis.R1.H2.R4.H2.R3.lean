import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R4

/-!
# Even Taylor coefficients at two real centers

In the translated variable x = s - 1/2 use w = (x-a)/(x+a). The two
inputs concern only the even coefficients of the reciprocal germ at
w = 0 for a = 1 and a = 2. Both germs are computed in absolute convergence.

An even part may lose poles through cancellation. Clearing denominators
shows that a lost pole at w must have a partner at -w. In x this forces
the zero set to be invariant under x ↦ a²/x. The two inversions together
force an orbit x/4ⁿ, contradicting isolation of zeros at the finite
boundary point s = 1/2.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R4_H2_R3

open Complex Filter Metric NumberField
open scoped Topology NNReal ENNReal NumberField

/-- Even orders of the reciprocal germ based at 3/2. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let T := fun w : ℂ => 1/2 + (1+w)/(1-w)
    let g := fun w => ((T w - 1) * dedekindZeta K (T w))⁻¹
    ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ n : ℕ,
      ‖iteratedDeriv (2*n) g 0 / (2*n).factorial‖ * r^(2*n) ≤ C

/-- Even orders of the reciprocal germ based at 5/2. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let T := fun w : ℂ => 1/2 + 2*(1+w)/(1-w)
    let g := fun w => ((T w - 1) * dedekindZeta K (T w))⁻¹
    ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ n : ℕ,
      ‖iteratedDeriv (2*n) g 0 / (2*n).factorial‖ * r^(2*n) ≤ C

/-- Continue the sum of opposite values, with no growth condition at odd orders. -/
lemma extend_pair (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0)
    (hb : ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ n : ℕ,
      ‖iteratedDeriv (2*n) g 0 / (2*n).factorial‖ * r^(2*n) ≤ C) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 1) ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), G w = g w + g (-w) := by
  let b := fun n : ℕ => iteratedDeriv n g 0 / n.factorial
  let c := fun n : ℕ => if Even n then b n + b n else 0
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have radius : 1 ≤ p.radius := by
    apply ENNReal.le_of_forall_pos_nnreal_lt
    intro r hr hr'
    obtain ⟨C, hC⟩ := hb r hr (by exact_mod_cast hr')
    apply p.le_radius_of_bound (2 * |C|)
    intro n
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm]
    dsimp only [c]
    split_ifs with hn
    · obtain ⟨m, hm⟩ := hn
      rw [← two_mul] at hm
      subst n
      have bound : ‖b (2*m)‖ * (r : ℝ)^(2*m) ≤ |C| := (hC m).trans (le_abs_self C)
      exact (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans (by
        rw [add_mul]; linarith)
    · simp
  refine ⟨p.sum, p.analyticOnNhd.mono ?_, ?_⟩
  · rw [← eball_ofReal, ENNReal.ofReal_one]
    exact eball_subset_eball radius
  · have hs : ∀ᶠ w in 𝓝 (0 : ℂ), HasSum (fun n => b n * w^n) (g w) := by
      simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, sub_zero, b]
        using hg.hasFPowerSeriesAt.eventually_hasSum_sub
    have neg : Tendsto (fun w : ℂ => -w) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : ℂ))
    filter_upwards [hs, neg.eventually hs] with w hw hw'
    change (∑' n, p n (fun _ => w)) = _
    rw [← (hw.add hw').tsum_eq]
    apply tsum_congr
    intro n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    rcases Nat.even_or_odd n with h | h
    · simp [c, h, h.neg_pow, add_mul]
    · simp [c, Nat.not_even_iff_odd.mpr h, h.neg_pow]

/-- A regular even part forces zeros in opposite pairs. -/
lemma paired_zero (F : ℂ → ℂ) (hF : AnalyticOnNhd ℂ F (ball 0 1)) (h0 : F 0 ≠ 0)
    (G : ℂ → ℂ) (hG : AnalyticOnNhd ℂ G (ball 0 1))
    (he : ∀ᶠ w in 𝓝 (0 : ℂ), G w = (F w)⁻¹ + (F (-w))⁻¹)
    {w : ℂ} (hw : ‖w‖ < 1) (hz : F w = 0) : F (-w) = 0 := by
  have hn : AnalyticOnNhd ℂ (fun z => F (-z)) (ball 0 1) := by
    intro z h
    exact (hF (-z) (by simpa using h)).comp analyticAt_id.neg
  have mem : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have agree : (fun z => G z * (F z * F (-z))) =ᶠ[𝓝 (0 : ℂ)] (fun z => F z + F (-z)) := by
    filter_upwards [he, (hF 0 mem).continuousAt.eventually_ne h0,
      (hn 0 mem).continuousAt.eventually_ne (by simpa using h0)] with z h h₁ h₂
    change F (-z) ≠ 0 at h₂
    rw [h]
    field_simp
    ring
  have H := (hG.mul (hF.mul hn)).eqOn_of_preconnected_of_eventuallyEq
    (hF.add hn) isPreconnected_ball mem agree (show w ∈ ball (0 : ℂ) 1 by simpa using hw)
  simpa [hz] using H.symm

/-- Positivity on the real axis of absolute convergence follows from ideal
counting and the unit ideal term. The counting limit follows the proof
of ERH.extended_riemann_hypothesis.R1.H2.R3.H1. -/
lemma real_ne (K : Type) [Field K] [NumberField K] (t : ℝ) (ht : 1 < t) :
    dedekindZeta K t ≠ 0 := by
  let a (n : ℕ) := Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}
  have avg : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (a k : ℝ)) / n)
      atTop (𝓝 (dedekindZeta_residue K)) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum, a]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  let f (n : ℕ) := (a n : ℂ)
  have hs : Summable (LSeries.term f t) := by
    have h := LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n => (a n : ℝ))
      (r := 1) (s := (t : ℂ))
      (Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using avg))
      (fun n => Nat.cast_nonneg _) zero_le_one ht
    change LSeriesSummable (fun n => (a n : ℂ)) (t : ℂ)
    simpa only [ofReal_natCast] using h
  have pos : 0 < (dedekindZeta K t).re := by
    change 0 < (∑' n, LSeries.term f t n).re
    rw [Complex.re_tsum hs]
    apply (Complex.hasSum_re hs.hasSum).summable.tsum_pos _ 1
    · simp [f, a, Ideal.absNorm_eq_one_iff]
    · intro n
      rw [LSeries.term_def]
      split
      · simp
      · simp only [f, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
          ← Complex.ofReal_div, Complex.ofReal_re]
        positivity
  exact fun h => (by simp [h] at pos)

/-- The half-turn in the disk acts by inversion in the translated variable. -/
lemma reflect (K : Type) [Field K] [NumberField K] (Φ : ℂ → ℂ)
    (hΦ : Differentiable ℂ Φ)
    (hmatch : ∀ z : ℂ, 1 < z.re → Φ z = (z-1) * dedekindZeta K z)
    (a : ℝ) (ha : 1/2 < a)
    (hb : let T := fun w : ℂ => 1/2 + a*(1+w)/(1-w)
          let g := fun w => ((T w - 1) * dedekindZeta K (T w))⁻¹
          ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ n : ℕ,
            ‖iteratedDeriv (2*n) g 0 / (2*n).factorial‖ * r^(2*n) ≤ C)
    (x : ℂ) (hx : 0 < x.re) (hz : Φ (1/2+x) = 0) :
    Φ (1/2 + (a : ℂ)^2 / x) = 0 := by
  let T := fun w : ℂ => 1/2 + a*(1+w)/(1-w)
  let F := fun w => Φ (T w)
  let g := fun w => ((T w - 1) * dedekindZeta K (T w))⁻¹
  have hT : AnalyticOnNhd ℂ T (ball 0 1) := by
    intro w hw
    have h : 1 - w ≠ 0 := sub_ne_zero.mpr (by
      intro e
      simp [← e] at hw)
    exact analyticAt_const.add ((analyticAt_const.mul (analyticAt_const.add analyticAt_id)).div
      (analyticAt_const.sub analyticAt_id) h)
  have hf : AnalyticOnNhd ℂ F (ball 0 1) := fun w hw =>
    (hΦ.analyticAt (T w)).comp (hT w hw)
  have mem : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have ht : 1 < (T 0).re := by norm_num [T]; linarith
  have hn : F 0 ≠ 0 := by
    rw [show F 0 = _ from hmatch (T 0) ht]
    refine mul_ne_zero (sub_ne_zero.mpr ?_) ?_
    · intro h
      simp [h] at ht
    · simpa [T] using real_ne K (1/2+a) (by linarith)
  have he : (fun z => (F z)⁻¹) =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [(hT 0 mem).continuousAt.eventually ((Complex.isOpen_re_gt 1).mem_nhds ht)] with z h
    simp only [F, g, hmatch (T z) h]
  obtain ⟨G, hG, hpair⟩ := extend_pair g (((hf 0 mem).inv hn).congr he) hb
  have opposite : ∀ᶠ w in 𝓝 (0 : ℂ), G w = (F w)⁻¹ + (F (-w))⁻¹ := by
    have neg : Tendsto (fun w : ℂ => -w) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : ℂ))
    filter_upwards [hpair, he, neg.eventually he] with w h h₁ h₂
    exact h.trans (congrArg₂ (· + ·) h₁.symm h₂.symm)
  have ha' : 0 < a := by linarith
  have hn₁ : x + a ≠ 0 := by
    intro h
    have e := congrArg Complex.re h
    simp at e
    linarith
  have hn₂ : x ≠ 0 := fun h => by simp [h] at hx
  have hn₃ : (a : ℂ) ≠ 0 := by exact_mod_cast ha'.ne'
  let w := (x - a) / (x + a)
  have hw : ‖w‖ < 1 := by
    dsimp only [w]
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hn₁)]
    have sq : ‖x - a‖^2 < ‖x + a‖^2 := by
      simp only [Complex.sq_norm, normSq_apply, sub_re, add_re, sub_im, add_im, ofReal_re, ofReal_im]
      nlinarith [mul_pos hx ha']
    nlinarith [norm_nonneg (x + a)]
  have t₁ : T w = 1/2 + x := by
    dsimp [T, w]
    rw [show 1 - (x-a)/(x+a) = 2*a/(x+a) by field_simp; ring]
    field_simp
    ring
  have t₂ : T (-w) = 1/2 + (a : ℂ)^2/x := by
    dsimp [T, w]
    rw [show 1 - -((x-a)/(x+a)) = 2*x/(x+a) by field_simp; ring]
    field_simp
    ring
  rw [← t₂]
  exact paired_zero F hf hn G hG opposite hw (by simpa only [F, t₁] using hz)

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R4.H2 := by
  intro h₁ h₂ K _ _ Φ hΦ hmatch s hs hz
  have contract (x : ℂ) (hx : 0 < x.re) (h : Φ (1/2+x) = 0) :
      Φ (1/2 + x * (1/4)) = 0 := by
    have hx0 : x ≠ 0 := fun e => by simp [e] at hx
    have step := reflect K Φ hΦ hmatch 2 (by norm_num) (by simpa using h₂ K) x hx h
    have hp : 0 < (((2 : ℝ) : ℂ)^2/x).re := by
      norm_num [Complex.div_re]
      have hq := Complex.normSq_pos.mpr hx0
      positivity
    have next := reflect K Φ hΦ hmatch 1 (by norm_num) (by simpa using h₁ K) _ hp step
    norm_num [div_div_eq_mul_div] at next
    convert next using 2
    ring
  let u := fun n : ℕ => (s-1/2) * (1/4 : ℂ)^n
  have step_u (n : ℕ) : u (n+1) = u n * (1/4) := by
    simp only [u, pow_succ, mul_assoc]
  have pos : ∀ n, 0 < (u n).re := by
    intro n
    induction n with
    | zero => norm_num [u]; linarith
    | succ n ih =>
      rw [step_u]
      norm_num [mul_re]
      positivity
  have zero : ∀ n, Φ (1/2 + u n) = 0 := by
    intro n
    induction n with
    | zero => simpa [u] using hz
    | succ n ih =>
      rw [step_u]
      exact contract _ (pos n) ih
  have lim : Tendsto (fun n => 1/2 + u n) atTop (𝓝[≠] (1/2 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (show ‖(1/4 : ℂ)‖ < 1 by norm_num)
      simpa [u] using (ht.const_mul (s-1/2)).const_add (1/2 : ℂ)
    · filter_upwards with n
      have hu : u n ≠ 0 := fun e => by have h := pos n; simp [e] at h
      simpa using hu
  have freq : ∃ᶠ z in 𝓝[≠] (1/2 : ℂ), Φ z = 0 := by
    intro h
    obtain ⟨n, hn⟩ := (lim.eventually h).exists
    exact hn (zero n)
  have all : AnalyticOnNhd ℂ Φ Set.univ := fun z _ => hΦ.analyticAt z
  have vanish := all.eqOn_of_preconnected_of_frequently_eq (g := fun _ => (0 : ℂ))
    analyticOnNhd_const isPreconnected_univ (Set.mem_univ _) freq (Set.mem_univ (2 : ℂ))
  have nz := real_ne K 2 (by norm_num)
  rw [hmatch 2 (by norm_num)] at vanish
  norm_num at nz vanish
  exact nz vanish

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R4_H2_R3
