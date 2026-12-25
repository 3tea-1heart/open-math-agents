import OMAStatements.S_arxiv_2406_08121
import Mathlib

-- Reduction arxiv-2406.08121.R1 of Moments of derivatives of the Riemann zeta function: Characteristic polynomials and the hybrid formula
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction R1 for arxiv-2406.08121 (mixed derivative moments at the zeros of zeta)

The target speaks of any function `Z` that is analytic off `1` and has the Dirichlet series of
zeta to the right of `1`. By the identity theorem `Z` is `riemannZeta` off `1`, so its zeros in
the upper half plane, their multiplicities and its derivatives there are those of
`riemannZeta`. The mean over the zeros is then a quotient of two sums over the zeros.

* H1: the Riemann-von Mangoldt count of the zeros with multiplicity (the denominator).
* H2: the first moment of a single derivative (the numerator for one factor).
* H3: under the Riemann Hypothesis, the moments with at least two factors (the open part).
-/

namespace OMA.R_arxiv_2406_08121_R1

open Complex Filter Asymptotics OMA.S_arxiv_2406_08121
open scoped BigOperators Topology

/-- Riemann-von Mangoldt: the number of zeros up to height `T`, with multiplicity. -/
def H1 : Prop :=
  (fun T : ℝ => ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
      (analyticOrderNatAt riemannZeta ρ : ℝ)) ~[atTop]
    (fun T : ℝ => T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)))

/-- The first moment of the `n`-th derivative at the zeros. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (fun T : ℝ => ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
        (analyticOrderNatAt riemannZeta ρ : ℂ) * iteratedDeriv n riemannZeta ρ) ~[atTop]
      (fun T : ℝ => (((-1) ^ (n + 1) / (n + 1 : ℝ) * (T / (2 * Real.pi)) *
        Real.log (T / (2 * Real.pi)) ^ (n + 1) : ℝ) : ℂ))

/-- Moments of at least two derivatives at the zeros, under the Riemann Hypothesis. -/
def H3 : Prop :=
  RiemannHypothesis → ∀ k : ℕ, 2 ≤ k → ∀ n : Fin k → ℕ, (∀ j, 1 ≤ n j) →
    Tendsto (fun T : ℝ =>
        (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
          (analyticOrderNatAt riemannZeta ρ : ℂ) * ∏ j, iteratedDeriv (n j) riemannZeta ρ) /
        ((T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) ^ (∑ j, n j + 1) : ℝ) : ℂ))
      atTop (𝓝 ((-1) ^ (∑ j, n j + k) * (∏ j, ((n j).factorial : ℂ)) /
        ((∑ j, n j + 1).factorial : ℂ)))

-- Source: reductions/arxiv-2509.07792.R1.lean in lefttosolve2/open-math-agents (next five lemmas)
theorem ofReal_finsum {ι : Sort*} (g : ι → ℝ) :
    ((∑ᶠ i, g i : ℝ) : ℂ) = ∑ᶠ i, (g i : ℂ) :=
  Complex.ofRealHom.toAddMonoidHom.map_finsum_of_injective Complex.ofReal_injective g

theorem ofReal_finsum_mem {α : Type*} (s : Set α) (f : α → ℝ) :
    ((∑ᶠ x ∈ s, f x : ℝ) : ℂ) = ∑ᶠ x ∈ s, (f x : ℂ) := by
  rw [ofReal_finsum]
  exact finsum_congr fun x => ofReal_finsum _

theorem isEquivalent_ofReal {u v : ℝ → ℝ} (h : u ~[atTop] v) :
    (fun T => (u T : ℂ)) ~[atTop] (fun T => (v T : ℂ)) := by
  unfold IsEquivalent at h ⊢
  rw [← isLittleO_norm_norm] at h ⊢
  simpa only [Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real] using h

theorem zero_re_pos {ρ : ℂ} (hz : riemannZeta ρ = 0) (him : ρ.im ≠ 0) : 0 < ρ.re := by
  by_contra h
  replace h := not_lt.mp h
  have hsre : 1 ≤ (1 - ρ).re := by simp; linarith
  have hsim : (1 - ρ).im ≠ 0 := by simpa using him
  have hn : ∀ n : ℕ, (1 - ρ) ≠ -n := by
    intro n hc
    apply hsim
    rw [hc]
    simp
  have h1 : (1 - ρ) ≠ 1 := by
    intro hc
    apply hsim
    rw [hc]
    simp
  have key := riemannZeta_one_sub hn h1
  rw [sub_sub_cancel, hz] at key
  have hcos : Complex.cos (Real.pi * (1 - ρ) / 2) ≠ 0 := by
    intro hc
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
    have him' := congrArg Complex.im hk
    simp at him'
    exact him him'
  have hG : Complex.Gamma (1 - ρ) ≠ 0 := Complex.Gamma_ne_zero hn
  have hζ : riemannZeta (1 - ρ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hsre
  have hp : (2 * (Real.pi : ℂ)) ^ (-(1 - ρ)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    intro hc
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hc.1
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hp) hG) hcos) hζ key.symm

theorem zeroSet_finite (T : ℝ) :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T}.Finite := by
  apply ((isCompact_closedBall (0 : ℂ) (1 + |T|)).inter_riemannZetaZeros_finite).subset
  rintro ρ ⟨hz, h0, hT⟩
  refine ⟨?_, by simpa [riemannZetaZeros] using hz⟩
  have hre1 : ρ.re < 1 := by
    by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz
  have hre0 := zero_re_pos hz h0.ne'
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
    _ ≤ 1 + |T| := by
      rw [abs_of_pos hre0, abs_of_pos h0]
      linarith [le_abs_self T]

/-- The function of the target is the Riemann zeta function away from `1`. -/
lemma eq_zeta {Z : ℂ → ℂ} (hZ : IsZeta Z) : Set.EqOn Z riemannZeta ({1}ᶜ : Set ℂ) := by
  have hζ : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.analyticOnNhd
      (fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt) isOpen_compl_singleton
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
  refine hZ.1.eqOn_of_preconnected_of_eventuallyEq hζ hconn h2 ?_
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hopen.mem_nhds (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by simp)] with s hs
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, ← (hZ.2 s hs).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [one_div, ← Complex.cpow_neg]
  rfl

lemma eventually_eq {Z : ℂ → ℂ} (hZ : IsZeta Z) {z : ℂ} (hz : 0 < z.im) :
    Z =ᶠ[𝓝 z] riemannZeta := by
  have h1 : z ∈ ({1}ᶜ : Set ℂ) := by
    rintro rfl
    simp at hz
  exact (eq_zeta hZ).eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds h1)

lemma zero_iff {Z : ℂ → ℂ} (hZ : IsZeta Z) (T : ℝ) (z : ℂ) :
    (Z z = 0 ∧ 0 < z.im ∧ z.im ≤ T) ↔
      z ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T} := by
  constructor
  · rintro ⟨h, h0, hT⟩
    exact ⟨(eventually_eq hZ h0).eq_of_nhds ▸ h, h0, hT⟩
  · rintro ⟨h, h0, hT⟩
    exact ⟨(eventually_eq hZ h0).eq_of_nhds.trans h, h0, hT⟩

lemma rh_of_RH {Z : ℂ → ℂ} (hZ : IsZeta Z) (h : RH Z) : RiemannHypothesis := by
  intro s hs hn h1
  exact h s ((eq_zeta hZ h1).trans hs) hn h1

/-- The numerator, in every case with at least one factor. -/
lemma moment_tendsto (h2 : H2) (h3 : H3) (hRH : RiemannHypothesis) {k : ℕ} (hk : 0 < k)
    (n : Fin k → ℕ) (hn : ∀ j, 0 < n j) :
    Tendsto (fun T : ℝ =>
        (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
          (analyticOrderNatAt riemannZeta ρ : ℂ) * ∏ j, iteratedDeriv (n j) riemannZeta ρ) /
        ((T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) ^ (∑ j, n j + 1) : ℝ) : ℂ))
      atTop (𝓝 ((-1) ^ (∑ j, n j + k) * (∏ j, ((n j).factorial : ℂ)) /
        ((∑ j, n j + 1).factorial : ℂ))) := by
  rcases Nat.lt_or_ge 1 k with h | h
  · exact h3 hRH k h n hn
  obtain rfl : k = 1 := by omega
  have hc : ((-1 : ℂ)) ^ (n 0 + 1) * ((n 0).factorial : ℂ) / ((n 0 + 1).factorial : ℂ) =
      (-1) ^ (n 0 + 1) / (n 0 + 1 : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  simp only [Fin.sum_univ_one, Fin.prod_univ_one, hc]
  have hne : ∀ᶠ T : ℝ in atTop, (((-1) ^ (n 0 + 1) / (n 0 + 1 : ℝ) * (T / (2 * Real.pi)) *
      Real.log (T / (2 * Real.pi)) ^ (n 0 + 1) : ℝ) : ℂ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (2 * Real.pi)] with T hT
    have hp : 0 < 2 * Real.pi := by positivity
    have hx : 1 < T / (2 * Real.pi) := (one_lt_div hp).2 hT
    have hL := Real.log_pos hx
    have hx0 : 0 < T / (2 * Real.pi) := by linarith
    have hn0 : (n 0 + 1 : ℝ) ≠ 0 := by positivity
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero
      (div_ne_zero (pow_ne_zero _ (by norm_num)) hn0) hx0.ne') (pow_ne_zero _ hL.ne'))
  have h := ((isEquivalent_iff_tendsto_one hne).1 (h2 (n 0) (hn 0))).const_mul
    ((-1 : ℂ) ^ (n 0 + 1) / (n 0 + 1 : ℂ))
  rw [mul_one] at h
  refine h.congr fun T => ?_
  have hn0 : (n 0 + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n 0)
  have hs : ((-1 : ℂ)) ^ (n 0 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [Pi.div_apply]
  rw [mul_assoc ((-1 : ℝ) ^ (n 0 + 1) / (n 0 + 1 : ℝ)), Complex.ofReal_mul
    ((-1 : ℝ) ^ (n 0 + 1) / (n 0 + 1 : ℝ))]
  have he : (((-1 : ℝ) ^ (n 0 + 1) / (n 0 + 1 : ℝ) : ℝ) : ℂ) =
      (-1 : ℂ) ^ (n 0 + 1) / (n 0 + 1 : ℂ) := by push_cast; rfl
  rw [he, ← mul_div_assoc, mul_div_mul_left _ _ (div_ne_zero hs hn0)]

/-- The denominator. -/
lemma count_tendsto (h1 : H1) :
    Tendsto (fun T : ℝ =>
        (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
          (analyticOrderNatAt riemannZeta ρ : ℂ)) /
        ((T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) : ℝ) : ℂ)) atTop (𝓝 1) := by
  have hne : ∀ᶠ T : ℝ in atTop,
      ((T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) : ℝ) : ℂ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (2 * Real.pi)] with T hT
    have hp : 0 < 2 * Real.pi := by positivity
    have hx : 1 < T / (2 * Real.pi) := (one_lt_div hp).2 hT
    have hL := Real.log_pos hx
    have hx0 : 0 < T / (2 * Real.pi) := by linarith
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hx0.ne' hL.ne')
  refine ((isEquivalent_iff_tendsto_one hne).1 (isEquivalent_ofReal h1)).congr fun T => ?_
  simp only [Pi.div_apply, ofReal_finsum_mem, Complex.ofReal_natCast]

lemma quotient_algebra (A B C x L : ℂ) (N : ℕ) (hx : x ≠ 0) (hL : L ≠ 0) (hC : C ≠ 0) :
    A / (x * L ^ (N + 1)) / (B / (x * L)) / C = A / B / (C * L ^ N) := by
  by_cases hB : B = 0
  · simp [hB]
  · field_simp
    ring

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2406_08121.main := by
  intro h1 h2 h3 Z hZ hRZ k n hk hn
  refine ⟨fun T => (zeroSet_finite T).toFinset, fun T z => ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset, zero_iff hZ T z]
  have hA := moment_tendsto h2 h3 (rh_of_RH hZ hRZ) hk n hn
  have hC : ((-1 : ℂ)) ^ (∑ j, n j + k) * (∏ j, ((n j).factorial : ℂ)) /
      ((∑ j, n j + 1).factorial : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Finset.prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have h := (hA.div (count_tendsto h1) one_ne_zero).div_const
    (((-1 : ℂ)) ^ (∑ j, n j + k) * (∏ j, ((n j).factorial : ℂ)) /
      ((∑ j, n j + 1).factorial : ℂ))
  rw [div_one, div_self hC] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * Real.pi)] with T hT
  have hp : 0 < 2 * Real.pi := by positivity
  have hx : 1 < T / (2 * Real.pi) := (one_lt_div hp).2 hT
  have hL : ((Real.log (T / (2 * Real.pi)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos hx).ne'
  have hx0 : ((T / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith)
  have hord : ∀ z ∈ (zeroSet_finite T).toFinset,
      ((analyticOrderAt Z z).toNat : ℂ) = (analyticOrderNatAt riemannZeta z : ℂ) := by
    intro z hz
    have hz' := (zeroSet_finite T).mem_toFinset.1 hz
    rw [analyticOrderNatAt, analyticOrderAt_congr (eventually_eq hZ hz'.2.1)]
  have hnum : ∑ z ∈ (zeroSet_finite T).toFinset, ((analyticOrderAt Z z).toNat : ℂ) *
        ∏ i : Fin k, iteratedDeriv (n i) Z z =
      ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
        (analyticOrderNatAt riemannZeta ρ : ℂ) * ∏ j, iteratedDeriv (n j) riemannZeta ρ := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (zeroSet_finite T)]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz' := (zeroSet_finite T).mem_toFinset.1 hz
    rw [hord z hz]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (eventually_eq hZ hz'.2.1).iteratedDeriv_eq (n i)
  have hden : ∑ z ∈ (zeroSet_finite T).toFinset, ((analyticOrderAt Z z).toNat : ℂ) =
      ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
        (analyticOrderNatAt riemannZeta ρ : ℂ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (zeroSet_finite T)]
    exact Finset.sum_congr rfl hord
  simp only [meanMoment, predictedMoment, derivativeOrderSum]
  rw [hnum, hden, Pi.div_apply]
  rw [Complex.ofReal_mul (T / (2 * Real.pi)), Complex.ofReal_mul (T / (2 * Real.pi)),
    Complex.ofReal_pow]
  exact quotient_algebra _ _ _ _ _ _ hx0 hL hC

end OMA.R_arxiv_2406_08121_R1
