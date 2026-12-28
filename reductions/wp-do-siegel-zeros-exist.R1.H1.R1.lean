import OMAReductions.R_wp_do_siegel_zeros_exist_R1

/-!
# Split primes and real zeros for even characters

H1 asks for logarithmic mass on a polynomial interval, with no reference to
zeros. H2 is a one-zero explicit-formula estimate to the right of one.
The bridge uses the nonnegative coefficients of the sum of the two
negative logarithmic derivatives. At distance 1 / (A log q) from one,
each selected prime retains at least a third of its weight. Comparing
with the pole minus the real zero gives an explicit gap for large moduli.
Nonvanishing at one takes care of every omitted conductor.
-/

namespace OMA.R_wp_do_siegel_zeros_exist_R1_H1_R1

open ArithmeticFunction Filter
open scoped Topology

private lemma euler_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ => (1 + (χ n).re) * Λ n / (n : ℝ) ^ s)
      (-deriv riemannZeta (s : ℂ) / riemannZeta s -
        deriv χ.LFunction (s : ℂ) / χ.LFunction s).re := by
  have h : 1 < (s : ℂ).re := hs
  have he : χ.LFunction =ᶠ[𝓝 (s : ℂ)] LSeries (fun n => χ n) := by
    filter_upwards [Complex.continuous_re.continuousAt (isOpen_lt continuous_const
      continuous_id |>.mem_nhds h)] with z hz
    exact χ.LFunction_eq_LSeries hz
  have hz : HasSum _ (LSeries (fun n => (Λ n : ℂ)) (s : ℂ)) :=
    (LSeriesSummable_vonMangoldt h).hasSum
  have hc : HasSum _ (LSeries ((fun n : ℕ => χ n) * fun n => (Λ n : ℂ)) (s : ℂ)) :=
    (χ.LSeriesSummable_twist_vonMangoldt h).hasSum
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div h] at hz
  rw [χ.LSeries_twist_vonMangoldt_eq h, ← he.deriv_eq, ← he.eq_of_nhds, neg_div] at hc
  rw [sub_eq_add_neg]
  refine (Complex.hasSum_re (hz.add hc)).congr_fun ?_
  intro n
  by_cases hn : n = 0
  · simp [LSeries.term_def, hn]
  simp only [LSeries.term_def, if_neg hn, Pi.mul_apply, Complex.add_re]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity : 0 ≤ (n : ℝ)),
    Complex.div_ofReal_re, Complex.div_ofReal_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

private lemma mass_bound {q A : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ q < p ∧ p ≤ q ^ A ∧ χ p = 1)
    (hm : 6 * Real.log q ≤ ∑ p ∈ S, Real.log p / (p : ℝ))
    (hL : 1 < Real.log q) (hA : 1 ≤ (A : ℝ)) :
    let s := 1 + 1 / ((A : ℝ) * Real.log q)
    4 * Real.log q ≤ (-deriv riemannZeta (s : ℂ) / riemannZeta s -
      deriv χ.LFunction (s : ℂ) / χ.LFunction s).re := by
  let t := 1 / ((A : ℝ) * Real.log q)
  have hAL : 0 < (A : ℝ) * Real.log q := by nlinarith
  have ht : 0 < t := one_div_pos.mpr hAL
  have hs := euler_sum χ (show 1 < 1 + t by linarith)
  refine le_trans ?_ (sum_le_hasSum S ?_ hs)
  · calc
      4 * Real.log q ≤ (2 / 3 : ℝ) * ∑ p ∈ S, Real.log p / (p : ℝ) := by linarith
      _ ≤ _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hpr, _, hpow, hχ⟩ := hS p hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
        have hlog : Real.log p ≤ (A : ℝ) * Real.log q := by
          rw [← Real.log_pow]
          exact Real.log_le_log hp0 (by exact_mod_cast hpow)
        have hpt : (p : ℝ) ^ t ≤ 3 := by
          rw [Real.rpow_def_of_pos hp0]
          refine (Real.exp_le_exp.mpr ?_).trans (show Real.exp 1 ≤ 3 by
            linarith [Real.exp_one_lt_d9])
          dsimp only [t]
          rw [← mul_div_assoc, mul_one, div_le_iff₀ hAL, one_mul]
          exact hlog
        rw [hχ, Complex.one_re, vonMangoldt_apply_prime hpr,
          Real.rpow_add hp0, Real.rpow_one]
        have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_le)
        calc
          _ = (1 + 1) * Real.log p / ((p : ℝ) * 3) := by ring
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hpt hp0.le)
  · intro n _
    have hn := (Complex.abs_re_le_norm (χ n)).trans (χ.norm_le_one n)
    exact div_nonneg (mul_nonneg (by linarith [(abs_le.mp hn).1]) vonMangoldt_nonneg)
      (by positivity)

private lemma bounded_conductors (Q : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ Finset.range Q, ∀ [NeZero q],
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ β : ℝ, β < 1 →
        χ.LFunction (β : ℂ) = 0 → ε ≤ 1 - β := by
  have h : ∀ᶠ z : ℂ in 𝓝 1, ∀ q ∈ Finset.range Q, ∀ [NeZero q],
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → χ.LFunction z ≠ 0 := by
    refine (Finset.eventually_all _).mpr fun q _ => ?_
    refine Filter.eventually_all.mpr fun hq => ?_
    refine Filter.eventually_all.mpr fun χ => ?_
    refine Filter.eventually_all.mpr fun hχ => ?_
    exact (DirichletCharacter.differentiable_LFunction hχ 1).continuousAt.eventually_ne
      (χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simp))
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε, hε, ?_⟩
  intro q hq hq0 χ hχ β hβ hz
  by_contra! hlt
  have hd : dist (β : ℂ) 1 < ε := by
    rw [dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hβ)]
    linarith
  exact he hd q hq χ hχ hz

private lemma gap {A L d : ℝ} (hA : 1 ≤ A) (hL : 1 < L) (hd : 0 < d)
    (h : 1 / (1 / (A * L) + d) + L ≤ 1 / (1 / (A * L))) :
    1 / A ^ 2 ≤ d * L := by
  let t := 1 / (A * L)
  have hA0 : 0 < A := by linarith
  have hL0 : 0 < L := by linarith
  have ht : 0 < t := by unfold t; positivity
  have h' : L ≤ 1 / t - 1 / (t + d) := by
    unfold t
    linarith
  rw [div_sub_div _ _ ht.ne' (by positivity : t + d ≠ 0)] at h'
  have h'' := (le_div_iff₀ (by positivity : 0 < t * (t + d))).mp h'
  calc
    1 / A ^ 2 = L * t ^ 2 * L := by unfold t; field_simp
    _ ≤ d * L := mul_le_mul_of_nonneg_right (by nlinarith [mul_pos (mul_pos hL0 ht) hd]) hL0.le

/-- Uniform lower bound on the logarithmic mass of split primes. -/
def H1 : Prop :=
  ∃ A Q : ℕ, 1 ≤ A ∧ ∀ (q : ℕ) [NeZero q], 5 ≤ q → Q ≤ q →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
    (∀ a : ZMod q, (χ a).im = 0) → χ (-1) = 1 →
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ q < p ∧ p ≤ q ^ A ∧ χ p = 1) ∧
      6 * Real.log q ≤ ∑ p ∈ S, Real.log p / (p : ℝ)

/-- Upper estimate retaining just one real zero in the explicit formula. -/
def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q], 5 ≤ q → ∀ χ : DirichletCharacter ℂ q,
    χ.IsPrimitive → χ ≠ 1 → (∀ a : ZMod q, (χ a).im = 0) → χ (-1) = 1 →
    ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
    ∀ s : ℝ, 1 < s → s ≤ 2 →
      1 / (s - β) + (-deriv riemannZeta (s : ℂ) / riemannZeta s -
        deriv χ.LFunction (s : ℂ) / χ.LFunction s).re ≤
        1 / (s - 1) + 2 * Real.log q

theorem main : H1 → H2 → OMA.R_wp_do_siegel_zeros_exist_R1.H1 := by
  rintro ⟨A, Q, hA, hmass⟩ hE
  obtain ⟨ε, hε, hsmall⟩ := bounded_conductors Q
  have ha : 1 ≤ (A : ℝ) := by exact_mod_cast hA
  have ha0 : 0 < (A : ℝ) := by linarith
  refine ⟨min ε (1 / (A : ℝ) ^ 2), lt_min hε (by positivity), ?_⟩
  intro q hq0 hq χ hpr hn hr he β hstrip hβ hz
  have hL : 1 < Real.log q := by
    rw [Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < q)]
    linarith [Real.exp_one_lt_d9, show (5 : ℝ) ≤ q by exact_mod_cast hq]
  rcases lt_or_ge q Q with hqQ | hqQ
  · exact (min_le_left _ _).trans ((hsmall q (Finset.mem_range.mpr hqQ) χ hn β hβ hz).trans
      (le_mul_of_one_le_right (by linarith) hL.le))
  obtain ⟨S, hS, hm⟩ := hmass q hq hqQ χ hpr hn hr he
  have hD := mass_bound χ S hS hm hL ha
  have hβ0 : 0 < β := by
    have hlt : 1 / Real.log q < 1 := (div_lt_one (by linarith)).mpr hL
    linarith
  let t := 1 / ((A : ℝ) * Real.log q)
  have hAL : 1 ≤ (A : ℝ) * Real.log q := one_le_mul_of_one_le_of_one_le ha hL.le
  have ht : 0 < t := one_div_pos.mpr (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr hAL
  have hU := hE q hq χ hpr hn hr he β hβ0 hβ hz (1 + t) (by linarith) (by linarith)
  rw [show 1 + t - β = t + (1 - β) by ring, add_sub_cancel_left] at hU
  refine (min_le_right _ _).trans (gap ha hL (sub_pos.mpr hβ) ?_)
  dsimp only [t] at hU
  dsimp only at hD
  linarith

end OMA.R_wp_do_siegel_zeros_exist_R1_H1_R1
