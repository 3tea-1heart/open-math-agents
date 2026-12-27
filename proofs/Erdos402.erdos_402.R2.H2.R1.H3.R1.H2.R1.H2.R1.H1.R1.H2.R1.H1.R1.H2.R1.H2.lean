import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @MonMothma1ABY

/-!
## A reciprocal-square bound by dyadic Jensen estimates

Write X(s) = 1 + s(s−1)Λ₀(s). It is entire, X(0) = 1, and its
orders in the open strip are exactly those of ζ. A positive Mellin
kernel bounds its growth on the circle of radius 2r by values on
the real axis. With r = 4 · 2^n, pairing factors in r! gives

    log₂ |X| ≤ 8 + 2n + nr.

For a zero of modulus t use the weight 1 / max(t,r)². It starts at
1/t² because the strip has no zeros up through height 4. It tends
to zero as r increases. The drop on doubling r is bounded by

    3 / (4r²) · max(0, log₂(2r/t)).

This is the chord inequality for the exponential on [0, log 4].
Jensen bounds the sum of these drops including multiplicities.
The explicit majorant below telescopes from 15/16. Only finite
sets of zeros enter, so no ordering or convergence hypothesis on
the full set of zeros is needed.
-/

namespace XiSquares

open Filter Set Finset MeasureTheory Metric Real
open scoped Topology Classical ComplexConjugate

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

theorem lowStrip (s : ℂ) (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (ht : |s.im| ≤ 4) : riemannZeta s ≠ 0 := by
  intro hz
  have h4 : (completedRiemannZeta₀ 2).re ≤ 1 / 42 := by
    have h := riemannZeta_def_of_ne_zero (two_ne_zero' ℂ)
    rw [riemannZeta_two, completedRiemannZeta_eq, Gammaℝ_def] at h
    norm_num [cpow_neg_one] at h
    have : completedRiemannZeta₀ 2 = ↑π / 6 - 1 / 2 :=
      mul_right_cancel₀ (ofReal_ne_zero.2 pi_ne_zero) (by linear_combination -h)
    rw [this]
    norm_num
    linarith [pi_lt_d4]
  have s₀ : s ≠ 0 := fun e => by simp [e] at h₀
  have s₁ : 1 - s ≠ 0 := sub_ne_zero.2 fun e => by simp [← e] at h₁
  rw [riemannZeta_def_of_ne_zero s₀, div_eq_zero_iff, completedRiemannZeta_eq] at hz
  have hΛ : completedRiemannZeta₀ s * (s * (1 - s)) = 1 := by
    linear_combination s * (1 - s) * hz.resolve_right (Gammaℝ_ne_zero_of_re_pos h₀) +
      (1 - s) * mul_one_div_cancel s₀ + s * mul_one_div_cancel s₁
  have hn : ‖completedRiemannZeta₀ s‖ * (‖s‖ * ‖1 - s‖) = 1 := by
    rw [← norm_mul, ← norm_mul, hΛ, norm_one]
  have h5 := norm_le_abs_re_add_abs_im s
  have h6 := norm_le_abs_re_add_abs_im (1 - s)
  simp only [sub_re, one_re, sub_im, one_im, zero_sub, abs_neg, abs_of_pos h₀,
    abs_of_pos (sub_pos.2 h₁)] at h5 h6
  have hc : ‖completedRiemannZeta₀ s‖ ≤ 1 / 21 := by
    have hb := stripBound s 2 (by linarith) (by linarith)
    norm_num at hb
    linarith
  have hab : ‖s‖ * ‖1 - s‖ ≤ 81 / 4 := by
    nlinarith [mul_le_mul h5 h6 (norm_nonneg _) (by positivity), abs_nonneg s.im,
      sq_nonneg (s.re - 1 / 2)]
  linarith [mul_le_mul hc hab (by positivity) (by norm_num)]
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

noncomputable def X (s : ℂ) := s * (s - 1) * completedRiemannZeta₀ s + 1

lemma diffX : Differentiable ℂ X := by
  have := differentiable_completedZeta₀
  unfold X
  fun_prop

lemma xGrowth (n : ℕ) (z : ℂ) (h : ‖z‖ = 2 * (4 * (2:ℝ)^n)) :
    ‖X z‖ ≤ 2^(8 + 2*n + n*(4*2^n)) := by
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
  have bd : ‖X z‖ ≤ (2*(r:ℝ)) * (2*r+1) * (2 * (k:ℝ)^r) + 1 := by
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
    X s = s * (s - 1) * completedRiemannZeta s := by
  have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have h2 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [X, completedRiemannZeta_eq]
  field_simp
  ring

lemma riemannZeta_eq_xiZeta_mul {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    riemannZeta s = X s * ((Gammaℝ s)⁻¹ / (s * (s - 1))) := by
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
    analyticOrderNatAt riemannZeta ρ = analyticOrderNatAt X ρ := by
  have h0 : ρ ≠ 0 := by intro e; simp [e] at hρ
  have h1 : ρ ≠ 1 := by intro e; simp [e] at hρ'
  have hΓ := Gammaℝ_ne_zero_of_re_pos hρ
  have hev : riemannZeta =ᶠ[𝓝 ρ] X * (fun s : ℂ => (Gammaℝ s)⁻¹ / (s * (s - 1))) := by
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

lemma chord {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) :
    x^2 ≤ 1 + 3 * (log x / log 2) := by
  have p : 0 < log 2 := log_pos (by norm_num)
  have q := log_nonneg h1
  have b : log x ≤ log 2 := log_le_log (by linarith) h2
  let a := log x / log 2
  have ha : 0 ≤ a := div_nonneg q p.le
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_one p).mpr b)
  have cv := convexOn_exp.2 (Set.mem_univ (log 4)) (Set.mem_univ 0)
    ha hb (by ring)
  simp only [smul_eq_mul,mul_zero, add_zero, exp_log (by norm_num : (0:ℝ)<4), exp_zero] at cv
  have hlog : a * log 4 = log (x^2) := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow,log_pow]
    unfold a
    field_simp
  rw [hlog,exp_log (by nlinarith : 0 < x^2)] at cv
  change x^2 ≤ 1+3*a
  linarith

lemma cutDrop {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (1 / (max t r)^2 - 1 / (max t (2*r))^2) ≤
      3 / (4*r^2*log 2) * max 0 (log (2*r/t)) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  rcases le_total (2*r) t with h|h
  · rw [max_eq_left h, max_eq_left (by linarith : r ≤ t),sub_self]
    exact mul_nonneg (by positivity) (le_max_left _ _)
  rw [max_eq_right h]
  let u := max t r
  have hu : 0 < u := lt_of_lt_of_le hr (le_max_right _ _)
  have lo : 1 ≤ 2*r/u := (one_le_div hu).mpr (max_le h (by linarith))
  have hi : 2*r/u ≤ 2 := (div_le_iff₀ hu).mpr
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  have le : log (2*r/u) ≤ max 0 (log (2*r/t)) :=
    le_trans (log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) ht
      (le_max_left _ _))) (le_max_right _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 3/(4*r^2*log 2)))
  have hx := chord lo hi
  change 1/u^2 - _ ≤ _
  field_simp at hx ⊢
  linarith

noncomputable def budget (n : ℕ) : ℝ :=
  (3/64:ℝ) * ((3*n+12) + (8*n+8) * 2^n) / (2^n)^2

lemma budget_drop (n : ℕ) :
    3 / (4 * (4*2^n)^2 * log 2) * log ((2:ℝ)^(8 + 2*n + n*(4*2^n))) ≤
      budget n - budget (n+1) := by
  have lp : 0 < log 2 := log_pos (by norm_num)
  rw [log_pow]
  unfold budget
  push_cast
  simp only [pow_succ (2:ℝ) n]
  generalize hx : (2:ℝ)^n = x
  have px : 0 < x := hx ▸ (by positivity : (0:ℝ) < 2^n)
  field_simp
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg x)]

noncomputable def weight (S : Finset ℂ) (n : ℕ) : ℝ :=
  ∑ z ∈ S, (analyticOrderNatAt X z : ℝ) / (max ‖z‖ (4 * 2^n))^2

lemma weight_zero (S : Finset ℂ) : Tendsto (weight S) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => 4 * (2:ℝ)^n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop (by norm_num)
  have t (z : ℂ) (_ : z ∈ S) :
      Tendsto (fun n : ℕ => (analyticOrderNatAt X z : ℝ) / (max ‖z‖ (4 * 2^n))^2)
        atTop (𝓝 0) := by
    have hs : Tendsto (fun n : ℕ => max ‖z‖ (4 * (2:ℝ)^n)) atTop atTop :=
      tendsto_atTop_mono (fun n => le_max_right _ _) hi
    apply tendsto_const_nhds.div_atTop
    apply tendsto_atTop_mono _ hs
    intro n
    have h : 1 ≤ max ‖z‖ (4 * (2:ℝ)^n) :=
      le_trans (by linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := n)]) (le_max_right _ _)
    nlinarith
  simpa only [Finset.sum_const_zero] using! tendsto_finsetSum S t

lemma telescope (S : Finset ℂ)
    (h : ∀ n, weight S n - weight S (n+1) ≤ budget n - budget (n+1)) :
    weight S 0 ≤ 15/16 := by
  have st (n : ℕ) : weight S 0 - weight S n ≤ budget 0 - budget n := by
    induction n with
    | zero => simp
    | succ n ih => linarith [h n]
  have le (n : ℕ) : weight S 0 - weight S n ≤ 15/16 := by
    have b : budget 0 = 15/16 := by norm_num [budget]
    have hn : 0 ≤ budget n := by unfold budget; positivity
    linarith [st n]
  have l := (tendsto_const_nhds (x := weight S 0)).sub (weight_zero S)
  simpa using le_of_tendsto l (Eventually.of_forall le)

lemma weight_step (S : Finset ℂ) (hnz : ∀ z ∈ S, 0 < ‖z‖) (n : ℕ) :
    weight S n - weight S (n+1) ≤ budget n - budget (n+1) := by
  let r : ℝ := 4*2^n
  let M : ℝ := 2^(8 + 2*n + n*(4*2^n))
  have hr : 0 < r := by unfold r; positivity
  have lp : 0 < log 2 := log_pos (by norm_num)
  have j := jensenFinite S diffX (by simp [X]) (by positivity : 0 < 2*r)
    (show 1 ≤ M from one_le_pow₀ (by norm_num)) (xGrowth n)
  have h := mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ 3/(4*r^2*log 2))
  apply le_trans _ (h.trans (budget_drop n))
  unfold weight
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [show 4*(2:ℝ)^(n+1) = 2*r by unfold r; rw [pow_succ];ring]
  have p := mul_le_mul_of_nonneg_left (cutDrop hr (hnz z hz))
    (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt X z))
  convert p using 1 <;> unfold r <;> ring

lemma finite_bound (S : Finset ℂ) (h : ∀ z ∈ S, riemannZeta z = 0 ∧
    0 < z.re ∧ z.re < 1 ∧ z.im ≠ 0) :
    ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) / ‖z‖^2 ≤ 15/16 := by
  have low (z : ℂ) (hz : z ∈ S) : 4 < ‖z‖ := by
    obtain ⟨e,l,r,_⟩ := h z hz
    have him : 4 < |z.im| := lt_of_not_ge fun v => lowStrip z l r v e
    exact him.trans_le (Complex.abs_im_le_norm _)
  have hnz (z : ℂ) (hz : z ∈ S) : 0 < ‖z‖ := by linarith [low z hz]
  apply le_trans _ (telescope S (weight_step S hnz))
  exact le_of_eq (Finset.sum_congr rfl (fun z hz => by
    obtain ⟨_,l,r,_⟩ := h z hz
    simp only [orderX l r,pow_zero,mul_one,max_eq_left (low z hz).le]))

end XiSquares

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro S h
  exact le_trans (XiSquares.finite_bound S h) (by norm_num)
