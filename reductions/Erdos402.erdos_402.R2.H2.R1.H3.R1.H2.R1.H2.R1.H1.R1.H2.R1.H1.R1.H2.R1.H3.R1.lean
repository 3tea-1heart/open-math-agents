import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1 of step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1

/-!
## Two estimates on a fixed logarithmic interval

All grid points are handled simultaneously. We work with exponential sums
whose frequencies no longer depend on the octave. The low sum needs a
one-sided bound only up to radius 2^24. For the entire remaining band the
only input is one scalar integral. Neither input involves sampling a
moving sum, a variable smoothing width or the fifty-fold weight.

For x on the grid, 31 ≤ log x - u ≤ 42 throughout the averaging window.
Normalize the undamped modes by exp((log x - u)/2). In the first average,
bound a real high sum w by 0.018 + 2·10^26 w^16. An integral of at most
10^(-41), multiplied by 2·10^26 and divided by the minimum width
1/(5·10^11), contributes at most 0.001. Thus the normalized cost is
0.850 + 0.018 + 0.001. The next 49 averages preserve this upper bound.

To return to the requested disk, use the decay of the box transform.
Jensen on one circle gives an unconditional bound of 2·10^14 on the
number of relevant zeros counted with multiplicity. This suffices to
bound the loss by a further 0.001, even allowing real parts up to one.

The estimates below are sufficient conditions. Evaluating the moment
and certifying the low-frequency maximum remain substantial tasks.
For simultaneous evaluation of exponential sums see Büthe, section 4,
https://arxiv.org/abs/1511.02032. His numerical bounds use other weights.
-/

open Filter Set Finset MeasureTheory Metric Real
open scoped Topology Classical ComplexConjugate

/-- A single low frequency maximum on the logarithmic interval. -/
def H1 : Prop :=
  ∀ L : Finset ℂ, (∀ z : ℂ, z ∈ L ↔ (riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ z.im ≠ 0)
      ∧ ‖z‖ ≤ 16777216) →
    ∀ t ∈ Set.Icc (31:ℝ) 42, (∑ z ∈ L, ((analyticOrderNatAt riemannZeta z : ℂ) / z *
      Complex.exp ((z-1/2) * t)).re) ≤ 0.85

/-- One scalar moment of the complementary band. No moving endpoints or box weights. -/
def H2 : Prop :=
  ∀ V : Finset ℂ, (∀ z : ℂ, z ∈ V ↔ (riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ z.im ≠ 0)
      ∧ 16777216 < ‖z‖ ∧ ‖z‖ ≤ 3000000000000) →
    (∫ t in (31:ℝ)..42, (∑ z ∈ V, ((analyticOrderNatAt riemannZeta z : ℂ) / z *
      Complex.exp ((z-1/2) * t)).re)^16) ≤ 1/(10:ℝ)^41


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/01761f32210f09cd468ee18d45c80f76fa2d997a/proofs/Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.lean
-- We need only a coarse count in a single disk, using the growth and Jensen estimates.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f83be37734dcff8d03287ec6eeb41c5339e0b69c/proofs/Firoozbakht.firoozbakht_conjecture_consequence.R1.H1.R2.H1.R1.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- Credit: @bigdegenenergy
-- The Mellin bounds are adapted from the companion proof for large-height zero counting.
-- We keep both endpoint integrals and allow a variable strip width.

section
open Complex HurwitzZeta

lemma stripBound (s : ℂ) (b : ℝ) (h₀ : 1-b ≤ s.re) (h₁ : s.re ≤ b) :
    ‖completedRiemannZeta₀ s‖ ≤ 2 * (completedRiemannZeta₀ b).re := by
  set f := (hurwitzEvenFEPair 0).f_modif
  have hK : ∀ y > 0, 0 ≤ cosKernel 0 y - 1 := fun y hy =>
    (hasSum_nat_cosKernel₀ 0 hy).nonneg fun n => by simp [Real.exp_nonneg]
  have hf : ∀ x > 0, f x = ‖f x‖ := by
    intro x hx
    rcases lt_trichotomy x 1 with h | rfl | h
    · have : f x = ↑((x ^ (1 / 2 : ℝ))⁻¹ * (cosKernel 0 (1 / x) - 1)) := by
        simp [f, WeakFEPair.f_modif, hurwitzEvenFEPair, hx, h, not_lt.2 h.le,
          evenKernel_functional_equation, rpow_neg hx.le]; ring
      rw [this, Complex.norm_of_nonneg]
      exact mul_nonneg (by positivity) (hK _ (by positivity))
    · simp [f, WeakFEPair.f_modif]
    · rw [show f x = ↑(cosKernel 0 x - 1) by
        simp [f, WeakFEPair.f_modif, hurwitzEvenFEPair, h, not_lt.2 h.le,
          evenKernel_eq_cosKernel_of_zero], Complex.norm_of_nonneg (hK x hx)]
  have hI : ∀ z : ℂ, IntegrableOn (fun x : ℝ => ‖(x : ℂ) ^ (z / 2 - 1) • f x‖) (Ioi 0) :=
    fun z => ((hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin (z / 2)).1.norm
  have hE : ∀ r : ℝ, (completedRiemannZeta₀ r).re =
      (∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ ((r : ℂ) / 2 - 1) • f x‖) / 2 := by
    intro r
    have : mellin f (r / 2) = ↑(∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ ((r : ℂ) / 2 - 1) • f x‖) := by
      rw [mellin, ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
      rw [norm_smul, ofReal_mul, ← hf x hx, norm_cpow_eq_rpow_re_of_pos hx, smul_eq_mul]
      congr 1
      simp [ofReal_cpow hx.le]
    rw [show completedRiemannZeta₀ r = mellin f (r / 2) / 2 from rfl, this]
    simp
  have hb : ‖completedRiemannZeta₀ s‖ ≤
      (completedRiemannZeta₀ b).re + (completedRiemannZeta₀ ((1-b:ℝ):ℂ)).re := by
    rw [hE b,hE (1-b), ← add_div, ← integral_add (hI b) (hI ((1-b:ℝ):ℂ))]
    show ‖mellin f (s / 2) / 2‖ ≤ _
    rw [norm_div, Complex.norm_ofNat]
    gcongr
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on (hI s)
      ((hI b).add (hI ((1-b:ℝ):ℂ))) measurableSet_Ioi fun x (hx : 0 < x) => ?_)
    simp only [norm_smul, norm_cpow_eq_rpow_re_of_pos hx, ← add_mul]
    gcongr
    rcases le_total x 1 with h | h
    · exact le_add_of_nonneg_of_le (by positivity)
        (rpow_le_rpow_of_exponent_ge hx h (by simp; linarith))
    · exact le_add_of_le_of_nonneg
        (rpow_le_rpow_of_exponent_le h (by simp; linarith)) (by positivity)
  rw [ofReal_sub,ofReal_one,completedRiemannZeta₀_one_sub] at hb
  linarith

end

lemma factHalf {r k : ℕ} (h : r + 1 ≤ 2 * k) : r.factorial ≤ k^r := by
  have one (i : ℕ) (hi : i ∈ range r) :
      (i+1)*((r-1-i)+1) ≤ k^2 := by
    have t := mem_range.mp hi
    have e : (i + 1) + ((r-1-i)+1) ≤ 2*k := by omega
    have c := Nat.pow_le_pow_left e 2
    nlinarith [two_mul_le_add_sq (i+1) ((r-1-i)+1)]
  let f := fun i : ℕ => i+1
  have p := Finset.prod_le_pow_card (range r) (fun i => f i * f (r-1-i)) (k^2) one
  rw [Finset.card_range,Finset.prod_mul_distrib,Finset.prod_range_reflect,
    show ∏ i ∈ range r, f i = r.factorial from prod_range_add_one_eq_factorial r,
    ← pow_mul,mul_comm 2,pow_mul] at p
  by_contra! e
  exact (not_lt.mpr p) (by rw [sq]; exact Nat.mul_self_lt_mul_self e)

lemma zetaEvenBound {n : ℕ} (hn : 2 ≤ n) : ‖riemannZeta n‖ ≤ 2 := by
  rw [zeta_nat_eq_tsum_of_gt_one hn]
  have t (i : ℕ) : ‖1 / (i:ℂ)^n‖ ≤ 1 / (i:ℝ)^2 := by
    rw [norm_div,norm_one,norm_pow,Complex.norm_natCast]
    rcases eq_zero_or_pos i with h|h
    · simp [h,zero_pow (show n ≠ 0 by omega)]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast h : (1:ℝ) ≤ ↑i) hn)
  have hs : Summable (fun i : ℕ => ‖1 / (i:ℂ)^n‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) t hasSum_zeta_two.summable
  apply le_trans (norm_tsum_le_tsum_norm hs)
  apply le_trans (hs.tsum_le_tsum t hasSum_zeta_two.summable)
  rw [hasSum_zeta_two.tsum_eq]
  nlinarith [Real.pi_lt_d4,Real.pi_pos]

lemma evenC {r k : ℕ} (hr : 0 < r) (hk : r ≤ k * 4) :
    (completedRiemannZeta₀ (2 * ((r:ℂ)+1))).re ≤ (k:ℝ)^r := by
  let s := (2:ℂ) * ((r:ℂ)+1)
  have sr : s = ((2 * (r+1):ℕ):ℂ) := by simp [s]
  have h1 : 1 < s.re := by simp [s]; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hp : 0 < s.re := lt_trans zero_lt_one h1
  have h0 : s ≠ 0 := by intro e; simp [e] at hp
  have hz : ‖riemannZeta s‖ ≤ 2 := by rw [sr]; exact zetaEvenBound (by omega)
  have hg : ‖Complex.Gammaℝ s‖ ≤ (k:ℝ)^r/2 := by
    rw [Complex.Gammaℝ_def, neg_div, Complex.cpow_neg, show s/2 = (r:ℂ)+1 by dsimp [s]; ring,
      Complex.Gamma_nat_eq_factorial,Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
      Complex.cpow_natCast,Complex.cpow_one,norm_mul,norm_inv,norm_mul,norm_pow,
      Complex.norm_of_nonneg Real.pi_pos.le,Complex.norm_natCast,inv_mul_eq_div]
    have kr : 0 < k := by omega
    have hf : (r.factorial:ℝ) ≤ (3*k:ℝ)^r := by exact_mod_cast factHalf (r:=r) (k:=3*k) (by omega)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (Real.pi * (k:ℝ))^r * Real.pi := by
        gcongr
        · exact hf.trans (by gcongr; linarith [Real.pi_gt_three])
        · linarith [Real.pi_gt_three]
      _ = _ := by rw [mul_pow];ring
  have ht := norm_mul_le (riemannZeta s) (Complex.Gammaℝ s)
  have hm := (ht.trans (mul_le_mul hz hg (norm_nonneg _) (by norm_num)))
  have q : completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
    rw [riemannZeta_def_of_ne_zero h0, div_mul_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos hp)]
  rw [← q] at hm
  have g := (Complex.re_le_norm _).trans hm
  have hs : completedRiemannZeta₀ s = completedRiemannZeta s - 1/(s*(s-1)) := by
    have ne : s-1 ≠ 0 := sub_ne_zero.mpr (by intro e; simp [e] at h1)
    rw [completedRiemannZeta_eq]
    rw [show 1-s = -(s-1) by ring]
    field_simp
    ring
  change (completedRiemannZeta₀ s).re ≤ _
  rw [hs,Complex.sub_re]
  have nn : 0 ≤ (1/(s*(s-1))).re := by
    rw [one_div, Complex.inv_re]
    apply div_nonneg _ (Complex.normSq_nonneg _)
    rw [Complex.mul_re, Complex.sub_re, Complex.one_re,show s.im = 0 by simp [s], zero_mul,sub_zero]
    exact mul_nonneg hp.le (sub_nonneg.mpr h1.le)
  linarith

lemma diffX : Differentiable ℂ (fun s : ℂ => s * (s - 1) * completedRiemannZeta₀ s + 1) := by
  have := differentiable_completedZeta₀
  fun_prop

lemma xGrowth (n : ℕ) (z : ℂ) (h : ‖z‖ = 2 * (4 * (2:ℝ)^n)) :
    ‖(fun s : ℂ => s * (s - 1) * completedRiemannZeta₀ s + 1) z‖ ≤ 2^(8 + 2*n + n*(4*2^n)) := by
  let k := (2:ℕ)^n
  let r := 4*k
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast (show 0 < k by unfold k;positivity)
  have hn : ‖z‖ = 2 * (r:ℝ) := by simpa [r,k] using h
  have hl := abs_le.mp ((Complex.abs_re_le_norm z).trans hn.le)
  have hy := stripBound z (2 * ((r:ℝ)+1)) (by linarith [hl.1]) (by linarith [hl.2])
  push_cast at hy
  have he := evenC (r:=r) (k:=k) (by unfold r k;positivity) (by unfold r;omega)
  have est := hy.trans (mul_le_mul_of_nonneg_left he (by norm_num))
  have le : ‖z-1‖ ≤ 2*(r:ℝ)+1 := by simpa [hn] using norm_sub_le z 1
  have bd : ‖(fun s : ℂ => s * (s - 1) * completedRiemannZeta₀ s + 1) z‖ ≤ (2*(r:ℝ)) * (2*r+1) * (2 * (k:ℝ)^r) + 1 := by
    apply (norm_add_le _ _).trans
    rw [norm_one,norm_mul,norm_mul,hn]
    gcongr
  have e : (2:ℝ)^(8 + 2*n + n*(4*2^n)) = 256 * (k:ℝ)^2 * (k:ℝ)^r := by
    rw [pow_add,pow_add,mul_comm 2 n,pow_mul,pow_mul]
    simp [k,r]
    ring
  rw [e]
  refine bd.trans ?_
  have rk : (r:ℝ) = 4 * (k:ℝ) := by simp [r]
  rw [rk]
  nlinarith [one_le_pow₀ hk (n := r), mul_le_mul_of_nonneg_right
    (show (k:ℝ) ≤ (k:ℝ)^2 by nlinarith) (show 0 ≤ (k:ℝ)^r by positivity),
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk (n := 2)) (one_le_pow₀ hk (n := r))]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f83be37734dcff8d03287ec6eeb41c5339e0b69c/reductions/wp-density-hypothesis-for-zeroes-of-the-riemann-zeta-function.R1.lean (via LTS Wiki)
-- Credit: @mucoucah
-- Credit: @senamakel
-- The local factorization and divisor argument are adapted to the open strip.

section
open Complex

theorem xiZeta_eq {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    (fun s : ℂ => s * (s - 1) * completedRiemannZeta₀ s + 1) s = s * (s - 1) * completedRiemannZeta s := by
  have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have h2 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [completedRiemannZeta_eq]
  field_simp
  ring

lemma riemannZeta_eq_xiZeta_mul {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    riemannZeta s = (fun s : ℂ => s * (s - 1) * completedRiemannZeta₀ s + 1) s * ((Gammaℝ s)⁻¹ / (s * (s - 1))) := by
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [xiZeta_eq hs0 hs1, riemannZeta_def_of_ne_zero hs0]
  field_simp

lemma analyticAt_zetaXiFactor {ρ : ℂ} (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) :
    AnalyticAt ℂ (fun s : ℂ => (Gammaℝ s)⁻¹ / (s * (s - 1))) ρ := by
  have hU : IsOpen ({0, 1}ᶜ : Set ℂ) := (Set.toFinite _).isClosed.isOpen_compl
  refine DifferentiableOn.analyticAt (s := ({0, 1}ᶜ : Set ℂ)) ?_ (hU.mem_nhds (by simp [h0, h1]))
  intro z hz
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  have hd : z * (z - 1) ≠ 0 := mul_ne_zero hz.1 (sub_ne_zero.mpr hz.2)
  exact ((differentiable_Gammaℝ_inv z).div (by fun_prop) hd).differentiableWithinAt

lemma orderX {ρ : ℂ} (hρ : 0 < ρ.re) (hρ' : ρ.re < 1) :
    analyticOrderNatAt riemannZeta ρ = analyticOrderNatAt (fun s : ℂ => s * (s - 1) * completedRiemannZeta₀ s + 1) ρ := by
  have h0 : ρ ≠ 0 := by intro e; simp [e] at hρ
  have h1 : ρ ≠ 1 := by intro e; simp [e] at hρ'
  have hΓ := Gammaℝ_ne_zero_of_re_pos hρ
  have hev : riemannZeta =ᶠ[𝓝 ρ] (fun s : ℂ => s * (s - 1) * completedRiemannZeta₀ s + 1) * (fun s : ℂ => (Gammaℝ s)⁻¹ / (s * (s - 1))) := by
    have hU : IsOpen ({0, 1}ᶜ : Set ℂ) := (Set.toFinite _).isClosed.isOpen_compl
    filter_upwards [hU.mem_nhds (by simp [h0, h1])] with s hs
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
    exact riemannZeta_eq_xiZeta_mul hs.1 hs.2
  have hfac : (fun s : ℂ => (Gammaℝ s)⁻¹ / (s * (s - 1))) ρ ≠ 0 := by
    have hd : ρ * (ρ - 1) ≠ 0 := mul_ne_zero h0 (sub_ne_zero.mpr h1)
    simp [hΓ, hd]
  have hord : analyticOrderAt (fun s : ℂ => (Gammaℝ s)⁻¹ / (s * (s - 1))) ρ = 0 :=
    analyticOrderAt_eq_zero.mpr (.inr hfac)
  rw [analyticOrderNatAt, analyticOrderNatAt, analyticOrderAt_congr hev,
    analyticOrderAt_mul (diffX.analyticAt ρ) (analyticAt_zetaXiFactor h0 h1), hord, add_zero]

end

lemma jensenFinite (S : Finset ℂ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    {R M : ℝ} (hR : 0 < R) (hM : 1 ≤ M) (h : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ M) :
    (∑ z ∈ S, (analyticOrderNatAt f z : ℝ) * max 0 (log (R / ‖z‖))) ≤ log M := by
  have an : AnalyticOnNhd ℂ f (closedBall 0 |R|) := fun z _ => hf.analyticAt z
  have J := AnalyticOnNhd.circleAverage_log_norm hR.ne' an (show f 0 ≠ 0 by simp [h0])
  have mc : MeromorphicOn f (sphere 0 |R|) := fun z _ => (hf.analyticAt z).meromorphicAt
  have bd := circleAverage_mono_on_of_le_circle mc.circleIntegrable_log_norm
    (a := log M) (by
      intro z hz
      rw [Metric.mem_sphere, dist_zero_right,abs_of_pos hR] at hz
      by_cases hne : f z = 0
      · simpa [hne] using log_nonneg hM
      exact log_le_log (norm_pos_iff.mpr hne) (h z hz))
  rw [J,h0,norm_one,log_one,add_zero] at bd
  let D := MeromorphicOn.divisor f (closedBall 0 |R|)
  have hfD : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall _ _)
  let T := S ∪ hfD.toFinset
  let w := fun z => (D z : ℝ) * log (R * ‖(0:ℂ)-z‖⁻¹)
  have eq (z : ℂ) : w z = (analyticOrderNatAt f z : ℝ) * max 0 (log (R / ‖z‖)) := by
    simp only [w, zero_sub,norm_neg, ← div_eq_mul_inv]
    by_cases hzr : ‖z‖ ≤ R
    · have hz : z ∈ closedBall (0:ℂ) |R| := by
        rwa [Metric.mem_closedBall,dist_zero_right,abs_of_pos hR]
      have hd : D z = (analyticOrderNatAt f z : ℤ) := by
        rw [show D = MeromorphicOn.divisor f (closedBall 0 |R|) from rfl,
          MeromorphicOn.AnalyticOnNhd.divisor_apply an hz, analyticOrderNatAt]
        cases analyticOrderAt f z with
        | top => simp
        | coe n => simp
      have hp : 0 ≤ log (R / ‖z‖) := by
        by_cases z0 : z = 0
        · simp [z0]
        exact log_nonneg ((one_le_div (norm_pos_iff.mpr z0)).mpr hzr)
      rw [hd,max_eq_right hp]
      simp
    · have nz : 0 < ‖z‖ := hR.trans (not_le.mp hzr)
      have np : log (R / ‖z‖) ≤ 0 :=
        log_nonpos (div_nonneg hR.le nz.le) ((div_le_one nz).mpr (not_le.mp hzr).le)
      have nd : D z = 0 := by
        by_contra d
        have dz := D.supportWithinDomain (show z ∈ Function.support D from d)
        rw [Metric.mem_closedBall, dist_zero_right, abs_of_pos hR] at dz
        exact hzr dz
      simp [nd,max_eq_left np]
  change (∑ᶠ z, w z) ≤ log M at bd
  rw [finsum_eq_sum_of_support_subset w (s := T) (by
    intro z hz
    have dz : z ∈ Function.support D := by
      by_contra hh
      have nd : D z = 0 := not_not.mp hh
      exact hz (by simp [w,nd])
    exact mem_union_right _ (hfD.mem_toFinset.mpr dz))] at bd
  simp_rw [eq] at bd
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
    (fun z _ _ => mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _))) bd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/acb24608c85485253f8aa3b657d305be4821a725/proofs/Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.lean
lemma finzeros {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (r : ℝ) :
    {z | ‖z‖ ≤ r ∧ f z = 0}.Finite := by
  have h := (show AnalyticOnNhd ℂ f univ from fun z _ => hf.analyticAt z).preimage_zero_mem_codiscrete h0
  have h' : f ⁻¹' {0}ᶜ ∈ codiscreteWithin (closedBall (0:ℂ) r) :=
    codiscreteWithin_mono (subset_univ _) h
  refine ((isCompact_closedBall (0:ℂ) r).finite_sdiff_of_mem_codiscreteWithin h').subset ?_
  exact fun z hz => ⟨mem_closedBall_zero_iff.mpr hz.1, fun hbad => hbad hz.2⟩

lemma gridHeight (k : ℕ) (hk : k ≤ 36) :
    2400 * (2:ℝ)^((k+25)/2) ≤ 3000000000000 := by
  have t : (2:ℝ)^((k+25)/2) ≤ 2^30 := pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at t
  linarith

lemma gridPositive (n : ℕ) (hn : 31000000000000 ≤ n) : 0 < Real.sqrt (n:ℝ) := by
  exact Real.sqrt_pos_of_pos (by exact_mod_cast (show 0 < n by omega))

lemma scalar (w : ℝ) : w ≤ 0.018 + 2 * 10^26 * w^16 := by
  by_cases h : w ≤ 0.018
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have p : 0.018 < w := not_le.mp h
  have d := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.018) p.le 15
  have e : 1 ≤ 2 * 10^26 * w^15 := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right e (by linarith : 0 ≤ w)]

lemma log_range {x : ℝ} (hl : 31000000000000 ≤ x) (hu : x ≤ 1000000000000000000) :
    31.01 ≤ Real.log x ∧ Real.log x ≤ 42 := by
  have hx : 0 < x := by linarith
  have a : Real.exp 31 ≤ 2.719^31 := by
    rw [show (31:ℝ) = ↑(31:ℕ) * (1:ℝ) by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have b : Real.exp 0.01 ≤ 1.02 := by
    apply le_trans (Real.exp_bound_div_one_sub_of_interval (x:=0.01) (by norm_num) (by norm_num))
    norm_num
  have c : 2.7^42 ≤ Real.exp 42 := by
    rw [show (42:ℝ) = ↑(42:ℕ) * (1:ℝ) by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  rw [Real.le_log_iff_exp_le hx,Real.log_le_iff_le_exp hx,
    show (31.01:ℝ) = 31+0.01 by norm_num,Real.exp_add]
  constructor
  · exact (mul_le_mul a b (Real.exp_pos _).le (by positivity)).trans (by norm_num;linarith)
  · exact le_trans (by linarith) c


/-- A single even moment controls every subinterval of the requisite length. -/
lemma one_window (F L : ℝ → ℝ) (hF : Continuous F) (hL : Continuous L)
    (lo : ∀ t ∈ Set.Icc (31:ℝ) 42, L t ≤ 0.85)
    (hi : (∫ t in (31:ℝ)..42, F t ^ 16) ≤ 1/(10:ℝ)^41)
    {x h u : ℝ} (hx : 0 < x) (l : 31.01 ≤ Real.log x) (r : Real.log x ≤ 42)
    (hh : 0 < h) (hw : 1 ≤ 500000000000 * h) (hu : 0 ≤ u) (ht : u + h ≤ 0.01) :
    (∫ t in (0:ℝ)..h, Real.exp ((Real.log x - (u+t))/2) *
      (L (Real.log x - (u+t)) + F (Real.log x - (u+t)))) ≤
      h * (0.869 * Real.sqrt x) := by
  let D := fun t => F t ^ 16
  let v := Real.log x - u
  have d : Continuous D := hF.pow 16
  have m : (∫ t in (0:ℝ)..h, D (v-t)) ≤ 1/(10:ℝ)^41 := by
    rw [intervalIntegral.integral_comp_sub_left]
    apply le_trans _ hi
    exact intervalIntegral.integral_mono_interval (by unfold v; linarith : 31 ≤ v-h)
      (by linarith) (by unfold v; linarith)
      (Eventually.of_forall fun t => by dsimp [D];positivity) (d.intervalIntegrable _ _)
  have ci : IntervalIntegrable (fun t => D (v-t)) volume 0 h :=
    (d.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hM := intervalIntegral.integral_mono_on hh.le
    (show IntervalIntegrable (fun t : ℝ => Real.exp ((Real.log x - (u+t))/2) *
      (L (Real.log x - (u+t)) + F (Real.log x - (u+t)))) volume 0 h from
      Continuous.intervalIntegrable (by fun_prop) _ _)
    ((intervalIntegrable_const (c:=(0.868:ℝ))).add (ci.const_mul (2*10^26:ℝ)) |>.const_mul
      (Real.sqrt x))
    (by
      intro t ht'
      have tl := ht'.1
      have tr := ht'.2
      have e : Real.log x - (u+t) = v-t := by unfold v;ring
      rw [e]
      have hlt := lo (v-t) (by unfold v;constructor <;> linarith)
      have hl : L (v-t) + F (v-t) ≤ 0.868 + 2 * 10^26 * D (v-t) := by
        unfold D
        linarith [scalar (F (v-t))]
      have hs : Real.exp ((v-t)/2) ≤ Real.sqrt x := by
        rw [← Real.exp_log hx,← Real.exp_half]
        apply Real.exp_le_exp.mpr
        unfold v
        linarith
      exact (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right hs (by unfold D; positivity)))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
    (ci.const_mul (2*10^26:ℝ)),intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_const_mul] at hM
  apply hM.trans
  rw [show h * (0.869 * Real.sqrt x) = Real.sqrt x * (0.869*h) by ring]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  linarith


lemma repeat_window (r : ℕ) (S : Finset ℂ) (a : ℂ → ℂ) {C h : ℝ} (hh : 0 < h)
    (hs : ∀ z ∈ S, z ≠ 0)
    (hb : ∀ u ∈ Set.Icc (0:ℝ) (r*h),
      (∫ t in (0:ℝ)..h, ∑ z ∈ S, (a z * Complex.exp (-z * ((u+t:ℝ):ℂ))).re) ≤ h * C) :
    (∑ z ∈ S, (a z * ((1 - Complex.exp (-z * h)) / (z * h))^(r+1)).re) ≤ C := by
  let b := fun z : ℂ => (1 - Complex.exp (-z * h)) / (z * h)
  have step (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) (r*h)) :
      (∑ z ∈ S, (a z * b z * Complex.exp (-z * u)).re) ≤ C := by
    have h := hb u hu
    rw [intervalIntegral.integral_finsetSum (fun z _ => Continuous.intervalIntegrable
      (by fun_prop) _ _)] at h
    rw [Finset.sum_congr rfl (fun z hz => OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.box_integral (a z) z (hs z hz) hh u),
      ← Finset.mul_sum] at h
    exact le_of_mul_le_mul_left h hh
  have p := OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.many_boxes hs (fun z => -(a z * b z)) hh (-C) 0 r (by
    intro u hu
    simp only [zero_mul,zero_add,neg_mul,Complex.neg_re,Finset.sum_neg_distrib,neg_le_neg_iff]
    simpa only [neg_mul] using step u hu)
  simp only [zero_mul,zero_add,neg_mul,Complex.neg_re,Finset.sum_neg_distrib,
    neg_le_neg_iff] at p
  have e (z : ℂ) : a z * b z ^ (r+1) = a z * b z * b z ^ r := by
    rw [pow_succ' (b z) r,mul_assoc]
  change (∑ z ∈ S, (a z * b z ^ (r+1)).re) ≤ C
  simp_rw [e]
  simpa only [b,neg_mul] using p

lemma unscale {x : ℝ} (hx : 0 < x) (a z : ℂ) (u : ℝ) :
    (a * (x:ℂ)^z * Complex.exp (-z * u)).re =
      Real.exp ((Real.log x - u)/2) *
        (a * Complex.exp ((z-1/2) * ((Real.log x - u:ℝ):ℂ))).re := by
  rw [← Complex.re_ofReal_mul, Complex.ofReal_exp, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr hx.ne'),← Complex.ofReal_log hx.le]
  congr 1
  rw [mul_assoc, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
  push_cast
  ring_nf

lemma fixed_disk (S L V : Finset ℂ) (hsv : S = L ∪ V) (hd : Disjoint L V)
    (hs : ∀ z ∈ S, z ≠ 0) (a : ℂ → ℂ)
    (lo : ∀ t ∈ Set.Icc (31:ℝ) 42, (∑ z ∈ L, (a z *
      Complex.exp ((z-1/2) * t)).re) ≤ 0.85)
    (hi : (∫ t in (31:ℝ)..42, (∑ z ∈ V, (a z *
      Complex.exp ((z-1/2) * t)).re)^16) ≤ 1/(10:ℝ)^41)
    {x h : ℝ} (hl : 31000000000000 ≤ x) (hu : x ≤ 1000000000000000000)
    (hh : 0 < h) (hw : 1 ≤ 500000000000 * h) (ht : 50*h ≤ 0.01) :
    (∑ z ∈ S, (a z * (x:ℂ)^z * ((1 - Complex.exp (-z * h)) / (z * h))^50).re) ≤
      0.869 * Real.sqrt x := by
  let G := fun (J : Finset ℂ) (t : ℝ) =>
    ∑ z ∈ J, (a z * Complex.exp ((z-1/2) * t)).re
  have cg (J : Finset ℂ) : Continuous (G J) := by unfold G; fun_prop
  have hx : 0 < x := by linarith
  have lr := log_range hl hu
  apply repeat_window 49 S (fun z => a z * (x:ℂ)^z) hh hs
  intro u hU
  refine le_trans (le_of_eq ?_) (one_window (G V) (G L) (cg V) (cg L) lo hi hx lr.1 lr.2
    hh hw hU.1 (by have h := hU.2; norm_num at h; linarith))
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [Finset.sum_congr rfl (fun z _ => unscale hx (a z) z (u+t)),← Finset.mul_sum,
    hsv, Finset.sum_union hd]


lemma strip_disk (R : ℝ) : ∃ S : Finset ℂ, ∀ z : ℂ, z ∈ S ↔
    (riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ z.im ≠ 0) ∧ ‖z‖ ≤ R := by
  have f := finzeros diffX (by simp) R
  have t : {z : ℂ | (riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ z.im ≠ 0) ∧ ‖z‖ ≤ R}.Finite := by
    apply f.subset
    rintro z ⟨⟨hz,hp,hl,_⟩,hr⟩
    have n : z ≠ 0 := fun e => by simp [e] at hp
    have m : z ≠ 1 := fun e => by simp [e] at hl
    refine ⟨hr,?_⟩
    rw [riemannZeta_def_of_ne_zero n,div_eq_zero_iff] at hz
    refine (xiZeta_eq n m).trans ?_
    rw [hz.resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos hp)]
    ring
  exact ⟨t.toFinset,fun _ => Set.Finite.mem_toFinset _⟩

lemma count_disk (V : Finset ℂ) (hv : ∀ z ∈ V, 0 < z.re ∧ z.re < 1 ∧ ‖z‖ ≤ 3000000000000) :
    (∑ z ∈ V, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ 200000000000000 := by
  let r : ℝ := 2 * (4 * 2^40)
  let e : ℕ := 8 + 2*40 + 40*(4*2^40)
  have j := jensenFinite V diffX (by simp) (R:=r) (by unfold r;positivity)
    (M:=(2:ℝ)^e) (one_le_pow₀ (by norm_num)) (xGrowth 40)
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply le_of_mul_le_mul_right _ lp
  rw [Finset.sum_mul]
  refine le_trans ?_ (j.trans ?_)
  · apply Finset.sum_le_sum
    intro z hz
    obtain ⟨hp,hl,hb⟩ := hv z hz
    rw [orderX hp hl]
    have h0 : 0 < ‖z‖ := norm_pos_iff.mpr (fun a => by simp [a] at hp)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ (le_max_right _ _)
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ h0]
    unfold r
    linarith
  · rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by unfold e; norm_num) lp.le

/-- Removing frequencies outside the requested disk costs at most 0.001 √x. -/
lemma discard {T h x : ℝ} (ht : 20000000000 ≤ T) (hh : 0 < h) (hx : 1 ≤ x)
    (hu : x ≤ 1000000000000000000) (he : T*h = 6)
    (V : Finset ℂ) (hv : ∀ z ∈ V, 0 < z.re ∧ z.re < 1 ∧ ‖z‖ ≤ 3000000000000)
    (hout : ∀ z ∈ V, T ≤ ‖z‖) :
    -(0.001 * Real.sqrt x) ≤ ∑ z ∈ V, ((analyticOrderNatAt riemannZeta z : ℂ) / z *
      (x:ℂ)^z * ((1 - Complex.exp (-z * h)) / (z * h))^50).re := by
  have hx0 : 0 < x := by linarith
  have ht0 : 0 < T := by linarith
  have hhx : Real.sqrt x ≤ 1000000000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have he' : x / (T * 3^50) ≤ 0.000000000000000005 * Real.sqrt x := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0.le).symm
      _ ≤ Real.sqrt x * (0.000000000000000005 * (T * 3^50)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        linarith
      _ = _ := by ring
  rw [neg_le,← Finset.sum_neg_distrib]
  apply le_trans _ (show (∑ z ∈ V, (analyticOrderNatAt riemannZeta z : ℝ)) *
      (x/(T * 3^50)) ≤ 0.001 * Real.sqrt x by
    exact (mul_le_mul (count_disk V hv) he' (by positivity) (by norm_num)).trans (by linarith))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro z hz
  obtain ⟨hp,hl,_⟩ := hv z hz
  have d := hout z hz
  have hn := ht0.trans_le d
  have q := OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.box_decay ht0 hh he d hp
  apply le_trans (neg_le_abs _)
  apply le_trans (Complex.abs_re_le_norm _)
  rw [norm_mul,norm_mul,norm_pow,norm_div,Complex.norm_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hz' : x^z.re ≤ x := (Real.rpow_le_rpow_of_exponent_le hx hl.le).trans_eq (Real.rpow_one x)
  have b : ‖(1 - Complex.exp (-z * h)) / (z * h)‖^50 ≤ 1 / 3^50 := by
    apply le_of_mul_le_mul_left _ hn
    exact q.trans (by rw [← mul_div_assoc,mul_one];gcongr)
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hz' (by positivity)) b
    (by positivity) (by positivity))
  rw [show ∀ m : ℝ, m * (x / (T*3^50)) = m / T * x * (1/3^50) by intro m;ring]
  gcongr


theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro hlow hhigh k hk hk' B h
  have bp : (8388608:ℝ) ≤ B := by
    have : (2:ℝ)^23 ≤ B := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this
    exact this
  have hp : 0 < B := by linarith
  let T := 2400*B
  have t0 : 20000000000 ≤ T := by unfold T; linarith
  have t1 : T ≤ 3000000000000 := gridHeight k hk'
  have hh : 0 < h := by unfold h; positivity
  have hw : 1 ≤ 500000000000*h := by
    unfold h
    field_simp
    unfold T at t1
    linarith
  have ht : 50*h ≤ 0.01 := by unfold h; field_simp; linarith
  have he : T*h = 6 := by unfold T h; field_simp;ring
  obtain ⟨S,hs⟩ := strip_disk 3000000000000
  obtain ⟨L,hl⟩ := strip_disk 16777216
  obtain ⟨U,hu⟩ := strip_disk T
  have ls : L ⊆ S := fun z hz => (hs z).mpr
    ⟨((hl z).mp hz).1, ((hl z).mp hz).2.trans (by norm_num)⟩
  have us : U ⊆ S := fun z hz => (hs z).mpr
    ⟨((hu z).mp hz).1, ((hu z).mp hz).2.trans t1⟩
  have nz (z : ℂ) (hz : z ∈ S) : z ≠ 0 := by
    have p := ((hs z).mp hz).1.2.1
    intro e
    simp [e] at p
  have v := hhigh (S \ L) (by
    intro z
    rw [Finset.mem_sdiff,hs,hl]
    constructor
    · rintro ⟨⟨q,b⟩,d⟩
      exact ⟨q,lt_of_not_ge (fun g => d ⟨q,g⟩),b⟩
    · rintro ⟨q,a,b⟩
      exact ⟨⟨q,b⟩,fun g => not_lt.mpr g.2 a⟩)
  refine ⟨U,hu,?_⟩
  intro j _ _ n nl nu
  have l : 31000000000000 ≤ (n:ℝ) := by exact_mod_cast nl
  have r : (n:ℝ) ≤ 1000000000000000000 := by exact_mod_cast nu
  let a := fun z : ℂ => (analyticOrderNatAt riemannZeta z : ℂ) / z
  have total := fixed_disk S L (S \ L) (Finset.union_sdiff_of_subset ls).symm
    (Finset.disjoint_left.mpr fun _ hz hz' => (Finset.mem_sdiff.mp hz').2 hz) nz a (hlow L hl) v l r hh hw ht
  have neg := discard t0 hh (by linarith : 1 ≤ (n:ℝ)) r he (S \ U)
    (by
      intro z hz
      obtain ⟨⟨_,p,q,_⟩,b⟩ := (hs z).mp (mem_sdiff.mp hz).1
      exact ⟨p,q,b⟩)
    (by
      intro z hz
      obtain ⟨a,b⟩ := mem_sdiff.mp hz
      exact le_of_not_ge (fun d => b ((hu z).mpr ⟨((hs z).mp a).1,d⟩)))
  rw [← Finset.sum_sdiff us] at total
  unfold a at total
  simp only [Complex.ofReal_natCast] at total neg
  linarith only [total,neg]


end OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
