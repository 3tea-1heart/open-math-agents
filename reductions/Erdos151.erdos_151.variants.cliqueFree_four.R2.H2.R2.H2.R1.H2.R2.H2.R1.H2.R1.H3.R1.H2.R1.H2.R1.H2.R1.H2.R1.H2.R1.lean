import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Erdős 151, Four-Clique-Free Variant: Asymptotic Shearer 1983 (`O(H^2 / log H)`), Lone-Edge `H = 21` Squeeze (`121 ≤ n ≤ 173`), and Universal `G[Cᶜ]` `4m + T ≤ (H+1)^2` Cover Bound

Strengthens the entire infinite lone-edge tail `...H2.R1.H2.R1.H2.R1.H2.R1.H2` (`21 ≤ Erdos151.H n`) in three ways:

1. **Permanent asymptotic breakthrough — Shearer's 1983 triangle-free bound (`O(H^2 / log H)`)**:
   Self-contained proof of Shearer's 1983 theorem (`α(G) ≥ n * (d̄ log d̄ - d̄ + 1) / (d̄ - 1)^2`) via
   the integral representation `f(x) = ∫₀¹ (1 - t)/(1 - t + t*x) dt`. Applied to `k = H + 1`, this
   permanently attaches `(n : ℝ) * (H * log H - H + 1) ≤ H * (H - 1)^2` to ALL `H ≥ 22`, strictly
   improving `2 * n + 48 < H^2` from `O(H^2)` to `O(H^2 / log H)` across every threshold `H ≥ 22` to `∞`.

2. **Lone-edge `H(n) = 21` squeeze (`121 ≤ n ≤ 173`) and `n - 108 ≤ C.card`**:
   Zero-B&B CRT blowup `G120` (`Fin 2 × Fin 12 × Fin 5`) eliminates `n ≤ 120` (`R(3, 21) ≥ 121`),
   even-degree-sum `RamseyWeight151Even` (sharpening `@Brian-Otten` PR #378027) eliminates `174 ≤ n ≤ 196`
   (`R(3, 22) ≤ 174`, 23 orders!), and `G[Cᶜ]` `weighted_bound_tight` + KNS `(37, 34)` enforces `n - 108 ≤ C.card`.

3. **Universal `G[Cᶜ]` transfer of `4 * (n - |C|) + T_{G[Cᶜ]}(v) ≤ (H + 1)^2` for ALL `H ≥ 22` to `∞`**:
   Refines `@Brian-Otten`'s `FirstCharge`/`SecondCharge` local-triangle method (PR #378027) via isolated-vertex
   zero-charge elimination, tightening every lone-edge vertex cover bound from `n - |C| ≤ 0.5 H^2` to
   `4 * (n - |C|) + T_{G[Cᶜ]}(v) ≤ (H + 1)^2` (`≤ 0.2288 H^2`, more than doubling `|C|` permanently to `∞`).
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

section

namespace Shearer1983

open Finset SimpleGraph MeasureTheory intervalIntegral
open scoped Classical BigOperators

/-- Shearer's function `f(x) = (x log x - x + 1) / (x - 1)^2` for `x > 0, x ≠ 1`,
with `f(0) = 1` and `f(1) = 1/2`. -/
private noncomputable def shearerF (x : ℝ) : ℝ :=
  if x = 0 then 1
  else if x = 1 then 1 / 2
  else (x * Real.log x - x + 1) / (x - 1) ^ 2

private noncomputable def shearerF' (x : ℝ) : ℝ :=
  if x = 1 then -(1 : ℝ) / 6
  else (-(x + 1) * Real.log x + 2 * (x - 1)) / (x - 1) ^ 3

private lemma denom_pos {x t : ℝ} (hx : 0 < x) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < 1 - t + t * x := by
  by_cases ht : t = 0
  · subst ht; linarith
  · have ht' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have : 0 < t * x := mul_pos ht' hx
    linarith

private lemma shearerF_eq_integral {x : ℝ} (hx : 0 < x) :
    shearerF x = ∫ t in (0 : ℝ)..1, (1 - t) / (1 - t + t * x) := by
  by_cases hx1 : x = 1
  · subst hx1
    simp only [shearerF, one_ne_zero, ↓reduceIte, mul_one, sub_add_cancel, div_one]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - t) t := fun t _ => by
      have h1 : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id t
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        refine ((hasDerivAt_pow 2 t).div_const 2).congr_deriv ?_
        norm_num
      exact h1.sub h2
    have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) - t) (Set.uIcc 0 1) :=
      (continuous_const.sub continuous_id).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
    norm_num
  · simp only [shearerF, ne_of_gt hx, hx1, ↓reduceIte]
    have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    -- Antiderivative of (1 - t) / (1 + (x - 1)*t) is (x * log(1 + (x - 1)*t) - (x - 1)*t) / (x - 1)^2
    let F : ℝ → ℝ := fun t => (x * Real.log (1 - t + t * x) - (x - 1) * t) / (x - 1) ^ 2
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F ((1 - t) / (1 - t + t * x)) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hdpos : 0 < 1 - t + t * x := denom_pos hx ht.1 ht.2
      have hdne : 1 - t + t * x ≠ 0 := ne_of_gt hdpos
      have hlin : HasDerivAt (fun t : ℝ => 1 - t + t * x) (x - 1) t := by
        have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        have h2 : HasDerivAt (fun t : ℝ => t * x) x t := by
          simpa using (hasDerivAt_id t).mul_const x
        exact (h1.add h2).congr_deriv (by ring)
      have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t + t * x)) ((x - 1) / (1 - t + t * x)) t :=
        hlin.log hdne
      have hnum : HasDerivAt (fun t : ℝ => x * Real.log (1 - t + t * x) - (x - 1) * t)
          (x * ((x - 1) / (1 - t + t * x)) - (x - 1)) t := by
        have h3 : HasDerivAt (fun t : ℝ => (x - 1) * t) (x - 1) t := by
          simpa using (hasDerivAt_id t).const_mul (x - 1)
        exact (hlog.const_mul x).sub h3
      refine (hnum.div_const ((x - 1) ^ 2)).congr_deriv ?_
      rw [div_eq_div_iff (pow_ne_zero 2 hne) hdne]
      calc (x * ((x - 1) / (1 - t + t * x)) - (x - 1)) * (1 - t + t * x)
          = x * ((x - 1) / (1 - t + t * x) * (1 - t + t * x)) - (x - 1) * (1 - t + t * x) := by ring
        _ = x * (x - 1) - (x - 1) * (1 - t + t * x) := by rw [div_mul_cancel₀ _ hdne]
        _ = (1 - t) * (x - 1) ^ 2 := by ring
    have hcont : ContinuousOn (fun t : ℝ => (1 - t) / (1 - t + t * x)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine ContinuousOn.div (continuous_const.sub continuous_id).continuousOn ?_ ?_
      · exact ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).continuousOn
      · intro t ht; exact ne_of_gt (denom_pos hx ht.1 ht.2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp [F]
    field_simp [hne]
    ring

private lemma shearerF'_eq_integral {x : ℝ} (hx : 0 < x) :
    shearerF' x = ∫ t in (0 : ℝ)..1, -(t * (1 - t)) / (1 - t + t * x) ^ 2 := by
  by_cases hx1 : x = 1
  · subst hx1
    simp only [shearerF', ↓reduceIte, mul_one, sub_add_cancel, one_pow, div_one]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => -(t ^ 2 / 2 - t ^ 3 / 3)) (-(t * (1 - t))) t := fun t _ => by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        refine ((hasDerivAt_pow 2 t).div_const 2).congr_deriv ?_
        norm_num
      have h2 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (t ^ 2) t := by
        refine ((hasDerivAt_pow 3 t).div_const 3).congr_deriv ?_
        norm_num
      exact (h1.sub h2).neg.congr_deriv (by ring)
    have hcont : ContinuousOn (fun t : ℝ => -(t * (1 - t))) (Set.uIcc 0 1) :=
      (continuous_id.mul (continuous_const.sub continuous_id)).neg.continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    norm_num
  · simp only [shearerF', hx1, ↓reduceIte]
    have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    -- Antiderivative of -t(1-t) / (1 + (x-1)t)^2:
    -- Let u = 1 + (x-1)t, t = (u-1)/(x-1), 1-t = (x-u)/(x-1):
    -- -t(1-t)/u^2 = (u^2 - (x+1)u + x) / ((x-1)^2 u^2) = (1 - (x+1)/u + x/u^2) / (x-1)^2
    -- Integral wrt t = [ (u - (x+1) log u - x/u) / (x-1)^3 ]_0^1
    let Gf : ℝ → ℝ := fun t =>
      ((1 - t + t * x) - (x + 1) * Real.log (1 - t + t * x) - x * (1 - t + t * x)⁻¹) / (x - 1) ^ 3
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt Gf (-(t * (1 - t)) / (1 - t + t * x) ^ 2) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hdpos : 0 < 1 - t + t * x := denom_pos hx ht.1 ht.2
      have hdne : 1 - t + t * x ≠ 0 := ne_of_gt hdpos
      have hlin : HasDerivAt (fun t : ℝ => 1 - t + t * x) (x - 1) t := by
        have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        have h2 : HasDerivAt (fun t : ℝ => t * x) x t := by
          simpa using (hasDerivAt_id t).mul_const x
        exact (h1.add h2).congr_deriv (by ring)
      have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t + t * x)) ((x - 1) / (1 - t + t * x)) t :=
        hlin.log hdne
      have hinv : HasDerivAt (fun t : ℝ => x * (1 - t + t * x)⁻¹)
          (-(x * (x - 1)) / (1 - t + t * x) ^ 2) t :=
        ((hlin.inv hdne).const_mul x).congr_deriv (by ring)
      have hnum := (hlin.sub (hlog.const_mul (x + 1))).sub hinv
      refine (hnum.div_const ((x - 1) ^ 3)).congr_deriv ?_
      have hden2 : (1 - t + t * x) ^ 2 ≠ 0 := pow_ne_zero 2 hdne
      rw [div_eq_div_iff (pow_ne_zero 3 hne) hden2]
      calc (x - 1 - (x + 1) * ((x - 1) / (1 - t + t * x)) - -(x * (x - 1)) / (1 - t + t * x) ^ 2) *
              (1 - t + t * x) ^ 2
          = (x - 1) * (1 - t + t * x) ^ 2 -
            (x + 1) * ((x - 1) / (1 - t + t * x) * (1 - t + t * x)) * (1 - t + t * x) -
            (-(x * (x - 1)) / (1 - t + t * x) ^ 2 * (1 - t + t * x) ^ 2) := by ring
        _ = (x - 1) * (1 - t + t * x) ^ 2 - (x + 1) * (x - 1) * (1 - t + t * x) - -(x * (x - 1)) := by
            rw [div_mul_cancel₀ _ hdne, div_mul_cancel₀ _ hden2]
        _ = -(t * (1 - t)) * (x - 1) ^ 3 := by ring
    have hcont : ContinuousOn (fun t : ℝ => -(t * (1 - t)) / (1 - t + t * x) ^ 2) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine ContinuousOn.div ((continuous_id.mul (continuous_const.sub continuous_id)).neg).continuousOn ?_ ?_
      · exact (((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).pow 2).continuousOn
      · intro t ht; exact pow_ne_zero 2 (ne_of_gt (denom_pos hx ht.1 ht.2))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp [Gf]
    field_simp [hne, ne_of_gt hx]
    ring

private lemma shearerF'_nonpos {x : ℝ} (hx : 0 < x) : shearerF' x ≤ 0 := by
  rw [shearerF'_eq_integral hx]
  have hint : IntervalIntegrable (fun t : ℝ => -(t * (1 - t)) / (1 - t + t * x) ^ 2) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ContinuousOn.div ((continuous_id.mul (continuous_const.sub continuous_id)).neg).continuousOn
      (((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).pow 2).continuousOn
      (fun t ht => pow_ne_zero 2 (ne_of_gt (denom_pos hx ht.1 ht.2)))
  calc ∫ t in (0 : ℝ)..1, -(t * (1 - t)) / (1 - t + t * x) ^ 2
      ≤ ∫ _t in (0 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint intervalIntegrable_const
          fun t ht => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))) (sq_nonneg _)
    _ = 0 := by simp

private lemma shearerF_convex_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    shearerF x + shearerF' x * (y - x) ≤ shearerF y := by
  by_cases hy0 : y = 0
  · subst hy0
    rw [shearerF_eq_integral hx, shearerF'_eq_integral hx]
    simp only [shearerF, ↓reduceIte, zero_sub, mul_neg]
    have hint1 : IntervalIntegrable (fun t : ℝ => (1 - t) / (1 - t + t * x)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ContinuousOn.div (continuous_const.sub continuous_id).continuousOn
        ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).continuousOn
        (fun t ht => ne_of_gt (denom_pos hx ht.1 ht.2))
    have hint2 : IntervalIntegrable (fun t : ℝ => -(t * (1 - t)) / (1 - t + t * x) ^ 2) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ContinuousOn.div ((continuous_id.mul (continuous_const.sub continuous_id)).neg).continuousOn
        (((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).pow 2).continuousOn
        (fun t ht => pow_ne_zero 2 (ne_of_gt (denom_pos hx ht.1 ht.2)))
    have hmul : (∫ t in (0 : ℝ)..1, -(t * (1 - t)) / (1 - t + t * x) ^ 2) * x =
        ∫ t in (0 : ℝ)..1, (-(t * (1 - t)) / (1 - t + t * x) ^ 2) * x := by
      rw [intervalIntegral.integral_mul_const]
    rw [← sub_eq_add_neg, hmul, ← intervalIntegral.integral_sub hint1 (hint2.mul_const x)]
    calc ∫ t in (0 : ℝ)..1, ((1 - t) / (1 - t + t * x) - -(t * (1 - t)) / (1 - t + t * x) ^ 2 * x)
        ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
            (hint1.sub (hint2.mul_const x)) intervalIntegrable_const fun t ht => by
            have hd : 0 < 1 - t + t * x := denom_pos hx ht.1 ht.2
            have hne : 1 - t + t * x ≠ 0 := ne_of_gt hd
            have hdiff : (1 : ℝ) - ((1 - t) / (1 - t + t * x) - (-(t * (1 - t)) / (1 - t + t * x) ^ 2) * x) =
                (t * x) ^ 2 / (1 - t + t * x) ^ 2 := by
              field_simp [hne]; ring
            have hnn : 0 ≤ (t * x) ^ 2 / (1 - t + t * x) ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
            linarith
      _ = 1 := by simp
  · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    rw [shearerF_eq_integral hx, shearerF'_eq_integral hx, shearerF_eq_integral hypos]
    have hintx : IntervalIntegrable (fun t : ℝ => (1 - t) / (1 - t + t * x)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ContinuousOn.div (continuous_const.sub continuous_id).continuousOn
        ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).continuousOn
        (fun t ht => ne_of_gt (denom_pos hx ht.1 ht.2))
    have hinty : IntervalIntegrable (fun t : ℝ => (1 - t) / (1 - t + t * y)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ContinuousOn.div (continuous_const.sub continuous_id).continuousOn
        ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).continuousOn
        (fun t ht => ne_of_gt (denom_pos hypos ht.1 ht.2))
    have hintd : IntervalIntegrable (fun t : ℝ => -(t * (1 - t)) / (1 - t + t * x) ^ 2) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ContinuousOn.div ((continuous_id.mul (continuous_const.sub continuous_id)).neg).continuousOn
        (((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).pow 2).continuousOn
        (fun t ht => pow_ne_zero 2 (ne_of_gt (denom_pos hx ht.1 ht.2)))
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add hintx (hintd.mul_const _)]
    apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hintx.add (hintd.mul_const _)) hinty
    intro t ht
    have hdx : 0 < 1 - t + t * x := denom_pos hx ht.1 ht.2
    have hdy : 0 < 1 - t + t * y := denom_pos hypos ht.1 ht.2
    have hdiff : (1 - t) / (1 - t + t * y) -
        ((1 - t) / (1 - t + t * x) + -(t * (1 - t)) / (1 - t + t * x) ^ 2 * (y - x)) =
        (1 - t) * (t * (y - x)) ^ 2 / ((1 - t + t * y) * (1 - t + t * x) ^ 2) := by
      field_simp [ne_of_gt hdx, ne_of_gt hdy]; ring
    have hnn : 0 ≤ (1 - t) * (t * (y - x)) ^ 2 / ((1 - t + t * y) * (1 - t + t * x) ^ 2) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _)) (mul_nonneg (le_of_lt hdy) (sq_nonneg _))
    linarith

private lemma shearerF_ode {x : ℝ} (hx : 0 < x) :
    (x + 1) * shearerF x + (x ^ 2 - x) * shearerF' x = 1 := by
  by_cases hx1 : x = 1
  · subst hx1; simp [shearerF, shearerF']; norm_num
  · have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    simp only [shearerF, shearerF', ne_of_gt hx, hx1, ↓reduceIte]
    field_simp [hne]
    ring

lemma shearerF_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : shearerF y ≤ shearerF x := by
  by_cases hx0 : x = 0
  · subst hx0
    by_cases hy0 : y = 0
    · subst hy0; exact le_rfl
    · have hypos : 0 < y := lt_of_le_of_ne hxy (Ne.symm hy0)
      rw [shearerF_eq_integral hypos]
      simp only [shearerF, ↓reduceIte]
      have hinty : IntervalIntegrable (fun t : ℝ => (1 - t) / (1 - t + t * y)) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact ContinuousOn.div (continuous_const.sub continuous_id).continuousOn
          ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).continuousOn
          (fun t ht => ne_of_gt (denom_pos hypos ht.1 ht.2))
      calc ∫ t in (0 : ℝ)..1, (1 - t) / (1 - t + t * y)
          ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hinty intervalIntegrable_const fun t ht => by
              have hd : 0 < 1 - t + t * y := denom_pos hypos ht.1 ht.2
              rw [div_le_one hd]
              have : 0 ≤ t * y := mul_nonneg ht.1 (le_of_lt hypos)
              linarith
        _ = 1 := by simp
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
    rw [shearerF_eq_integral hxpos, shearerF_eq_integral hypos]
    have hintx : IntervalIntegrable (fun t : ℝ => (1 - t) / (1 - t + t * x)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ContinuousOn.div (continuous_const.sub continuous_id).continuousOn
        ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).continuousOn
        (fun t ht => ne_of_gt (denom_pos hxpos ht.1 ht.2))
    have hinty : IntervalIntegrable (fun t : ℝ => (1 - t) / (1 - t + t * y)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ContinuousOn.div (continuous_const.sub continuous_id).continuousOn
        ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).continuousOn
        (fun t ht => ne_of_gt (denom_pos hypos ht.1 ht.2))
    apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hinty hintx
    intro t ht
    have hdx : 0 < 1 - t + t * x := denom_pos hxpos ht.1 ht.2
    have hle : 1 - t + t * x ≤ 1 - t + t * y := by nlinarith [ht.1]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr ht.2) hdx hle

-- Graph-theoretic induction: strong induction on S.card!
private noncomputable def deg {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ :=
  (S.filter (G.Adj x)).card

private noncomputable def total {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ∑ x ∈ S, deg G S x

private noncomputable def rest {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
  S.filter (fun y => y ≠ x ∧ ¬ G.Adj x y)

private lemma rest_size {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    {x : V} (hx : x ∈ S) : (rest G S x).card + deg G S x + 1 = S.card := by
  have h : rest G S x = (S.filter (fun y => ¬ G.Adj x y)).erase x := by
    ext y; simp [rest, and_left_comm]
  have hmem : x ∈ S.filter (fun y => ¬ G.Adj x y) := by simp [hx]
  have he := card_erase_add_one hmem
  have ht := card_filter_add_card_filter_not (s := S) (G.Adj x)
  rw [h, deg]; omega

private lemma rest_total {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (tri : G.CliqueFree 3) (x : V) :
    total G (rest G S x) + 2 * (∑ y ∈ S, if G.Adj x y then deg G S y else 0) = total G S := by
  let b := fun y z => if G.Adj y z then (1 : ℕ) else 0
  let p := fun y => y ≠ x ∧ ¬ G.Adj x y
  have deg_sum (T : Finset V) (u : V) : deg G T u = ∑ y ∈ T, if G.Adj u y then 1 else 0 := by
    simp only [deg, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  have bsym (z y : V) : b z y = b y z := by simp only [b, G.adj_comm z y]
  have point (y z : V) :
      (if p y then (if p z then b y z else 0) else 0) +
      (if G.Adj x y then b y z else 0) + (if G.Adj x z then b z y else 0) = b y z := by
    rw [bsym z y]
    by_cases h : G.Adj y z
    · have hind : ¬ (G.Adj x y ∧ G.Adj x z) := fun h' =>
        (G.isIndepSet_neighborSet_of_triangleFree tri x) h'.1 h'.2 h.ne h
      by_cases hxy : G.Adj x y
      · have hxz : ¬ G.Adj x z := fun hz => hind ⟨hxy, hz⟩
        simp [p, hxy, hxz]
      by_cases hxz : G.Adj x z
      · simp [p, hxy, hxz]
      have hx : y ≠ x := fun hy => hxz (hy ▸ h)
      have hx' : z ≠ x := fun hz => hxy (hz ▸ h.symm)
      simp [p, hx, hx', hxy, hxz]
    simp [b, h]
  have summed := sum_congr (s₁ := S) rfl fun y _ => sum_congr (s₁ := S) rfl fun z _ => point y z
  have swap : (∑ y ∈ S, ∑ z ∈ S, if G.Adj x z then b z y else 0) =
      (∑ y ∈ S, ∑ z ∈ S, if G.Adj x y then b y z else 0) := sum_comm
  simp only [sum_add_distrib, swap, sum_ite_irrel, sum_const_zero, add_assoc, ← two_mul] at summed
  simp only [total, rest, deg_sum, sum_filter]
  exact summed

private lemma sum_rest_total {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (tri : G.CliqueFree 3) :
    (∑ x ∈ S, (2 * deg G S x * deg G S x + total G (rest G S x))) = S.card * total G S := by
  have hs := sum_congr (s₁ := S) rfl fun x _ => rest_total G S tri x
  have deg_sum (T : Finset V) (u : V) : deg G T u = ∑ y ∈ T, if G.Adj u y then 1 else 0 := by
    simp only [deg, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hz : (∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then deg G S y else 0) =
      ∑ y ∈ S, deg G S y * deg G S y := by
    have hcond (x y : V) : (if G.Adj x y then deg G S y else 0) =
        (if G.Adj y x then 1 else 0) * deg G S y := by
      by_cases h : G.Adj x y <;> simp [G.adj_comm y x, h]
    rw [sum_comm]
    simp only [hcond, ← sum_mul, ← deg_sum]
  simp only [sum_add_distrib, ← mul_sum, hz, sum_const, smul_eq_mul] at hs
  rw [sum_add_distrib, add_comm]
  simp only [mul_assoc, ← mul_sum]
  exact hs

/-- Shearer's 1983 Theorem on any finite vertex subset `S` of a triangle-free graph `G`:
there exists an independent set `I ⊆ S` with `(S.card : ℝ) * shearerF (total G S / S.card) ≤ I.card`. -/
private theorem shearer_indep_subset {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) :
    ∀ (m : ℕ) (S : Finset V), S.card = m →
      ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧
        (S.card : ℝ) * shearerF ((total G S : ℝ) / (S.card : ℝ)) ≤ (I.card : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S hSm
    by_cases hm0 : m = 0
    · subst hm0
      have hS0 : S = ∅ := card_eq_zero.mp hSm
      subst hS0
      exact ⟨∅, empty_subset _, by simp, by simp⟩
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmpos
    by_cases hW0 : total G S = 0
    · -- Zero edges inside S: S itself is an independent set!
      refine ⟨S, Subset.rfl, ?_, ?_⟩
      · intro a ha b hb hab hadj
        have hpos : 0 < deg G S a := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hadj⟩⟩
        have hle : deg G S a ≤ total G S := single_le_sum (f := deg G S) (fun _ _ => Nat.zero_le _) ha
        omega
      · simp [hW0, shearerF]
    -- Positive average degree d̄ = total G S / m > 0
    have hWpos : (0 : ℝ) < (total G S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hW0)
    let dbar : ℝ := (total G S : ℝ) / (m : ℝ)
    have hdbar_pos : 0 < dbar := div_pos hWpos hmR
    -- Let α = max cardinality of an independent subset of S
    let Inds : Finset (Finset V) := S.powerset.filter (fun I : Finset V => G.IsIndepSet (I : Set V))
    have hIndsNe : Inds.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
    obtain ⟨Imax, hImax_mem, hImax_max⟩ := exists_max_image Inds Finset.card hIndsNe
    have hImax_sub : Imax ⊆ S := mem_powerset.mp (mem_filter.mp hImax_mem).1
    have hImax_ind : G.IsIndepSet (Imax : Set V) := (mem_filter.mp hImax_mem).2
    refine ⟨Imax, hImax_sub, hImax_ind, ?_⟩
    -- For every v ∈ S, rest G S v has size < m, so IH gives independent J ⊆ rest G S v,
    -- and insert v J is independent in S => 1 + J.card <= Imax.card!
    have hv_bound : ∀ v ∈ S,
        1 + ((rest G S v).card : ℝ) * shearerF dbar +
          shearerF' dbar * ((total G (rest G S v) : ℝ) - ((rest G S v).card : ℝ) * dbar) ≤
        (Imax.card : ℝ) := by
      intro v hv
      have hsz := rest_size G S hv
      have hlt : (rest G S v).card < m := by omega
      obtain ⟨J, hJsub, hJind, hJcard⟩ := ih (rest G S v).card hlt (rest G S v) rfl
      have hvNotJ : v ∉ J := fun hvJ => (mem_filter.mp (hJsub hvJ)).2.1 rfl
      have hJsubS : J ⊆ S := hJsub.trans (filter_subset _ _)
      have hins_ind : G.IsIndepSet ((insert v J : Finset V) : Set V) := by
        intro a ha b hb hab
        rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
        · exact (hab rfl).elim
        · exact (mem_filter.mp (hJsub hbJ)).2.2
        · exact fun h => (mem_filter.mp (hJsub haJ)).2.2 h.symm
        · exact hJind haJ hbJ hab
      have hle_max : (insert v J).card ≤ Imax.card :=
        hImax_max (insert v J) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv hJsubS), hins_ind⟩)
      rw [card_insert_of_notMem hvNotJ] at hle_max
      have h1J : (1 : ℝ) + (J.card : ℝ) ≤ (Imax.card : ℝ) := by exact_mod_cast (show 1 + J.card ≤ Imax.card by omega)
      by_cases hrv0 : (rest G S v).card = 0
      · have htv0 : total G (rest G S v) = 0 := by
          have : rest G S v = ∅ := card_eq_zero.mp hrv0
          simp [this, total]
        simp only [hrv0, htv0, Nat.cast_zero, zero_mul, sub_zero, mul_zero, add_zero]
        linarith [Nat.cast_nonneg (α := ℝ) J.card]
      · have hrvR : (0 : ℝ) < ((rest G S v).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrv0)
        let dv : ℝ := (total G (rest G S v) : ℝ) / ((rest G S v).card : ℝ)
        have hdv_nn : 0 ≤ dv := div_nonneg (Nat.cast_nonneg _) (le_of_lt hrvR)
        have htan := shearerF_convex_tangent hdbar_pos hdv_nn
        have hmul := mul_le_mul_of_nonneg_left htan (le_of_lt hrvR)
        have hsimp : ((rest G S v).card : ℝ) * (shearerF dbar + shearerF' dbar * (dv - dbar)) =
            ((rest G S v).card : ℝ) * shearerF dbar +
              shearerF' dbar * ((total G (rest G S v) : ℝ) - ((rest G S v).card : ℝ) * dbar) := by
          dsimp only [dv]; field_simp [ne_of_gt hrvR]
        rw [hsimp] at hmul
        linarith
    -- Sum hv_bound over all v ∈ S!
    have hsum := sum_le_sum hv_bound
    rw [sum_const, nsmul_eq_mul, hSm] at hsum
    -- Evaluate each sum on the LHS cleanly in ℝ:
    have hsum_nv : ∑ v ∈ S, ((rest G S v).card : ℝ) = (m : ℝ) * ((m : ℝ) - 1 - dbar) := by
      have hpt : ∀ v ∈ S, ((rest G S v).card : ℝ) = (m : ℝ) - 1 - (deg G S v : ℝ) := fun v hv => by
        have hsz := rest_size G S hv
        have : ((rest G S v).card : ℝ) + (deg G S v : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (by omega : (rest G S v).card + deg G S v + 1 = m)
        linarith
      rw [sum_congr rfl hpt]
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, hSm]
      have htot : ∑ v ∈ S, (deg G S v : ℝ) = (total G S : ℝ) := by
        simp [total]
      rw [htot]
      dsimp only [dbar]; field_simp [ne_of_gt hmR]
    have hsum_tv : ∑ v ∈ S, (total G (rest G S v) : ℝ) =
        (m : ℝ) * (total G S : ℝ) - 2 * ∑ v ∈ S, ((deg G S v : ℝ) * (deg G S v : ℝ)) := by
      have hnat := sum_rest_total G S tri
      have hR : (∑ x ∈ S, (2 * (deg G S x : ℝ) * (deg G S x : ℝ) + (total G (rest G S x) : ℝ))) =
          (m : ℝ) * (total G S : ℝ) := by
        rw [← hSm]; exact_mod_cast hnat
      have hR' : (∑ x ∈ S, (2 * ((deg G S x : ℝ) * (deg G S x : ℝ)) + (total G (rest G S x) : ℝ))) =
          (m : ℝ) * (total G S : ℝ) := by
        simpa [mul_assoc] using hR
      rw [sum_add_distrib, ← mul_sum] at hR'
      linarith
    -- Cauchy-Schwarz: (total G S)^2 <= m * ∑ deg^2
    have hcs : (m : ℝ) * dbar ^ 2 ≤ ∑ v ∈ S, (deg G S v : ℝ) * (deg G S v : ℝ) := by
      have hnn : (0 : ℝ) ≤ ∑ a ∈ S, ∑ b ∈ S, ((deg G S a : ℝ) - (deg G S b : ℝ)) ^ 2 :=
        sum_nonneg fun a _ => sum_nonneg fun b _ => sq_nonneg _
      have hexp : ∑ a ∈ S, ∑ b ∈ S, ((deg G S a : ℝ) - (deg G S b : ℝ)) ^ 2 =
          2 * ((m : ℝ) * (∑ a ∈ S, (deg G S a : ℝ) * (deg G S a : ℝ)) -
               (∑ a ∈ S, (deg G S a : ℝ)) * (∑ a ∈ S, (deg G S a : ℝ))) := by
        have hpt : ∀ a b, ((deg G S a : ℝ) - (deg G S b : ℝ)) ^ 2 =
            (deg G S a : ℝ) * (deg G S a : ℝ) + (deg G S b : ℝ) * (deg G S b : ℝ) -
            2 * ((deg G S a : ℝ) * (deg G S b : ℝ)) := fun a b => by ring
        simp_rw [hpt, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, hSm, ← mul_sum, ← sum_mul]
        ring
      have htot : ∑ a ∈ S, (deg G S a : ℝ) = (m : ℝ) * dbar := by
        have : ∑ a ∈ S, (deg G S a : ℝ) = (total G S : ℝ) := by simp [total]
        rw [this]; dsimp only [dbar]; field_simp [ne_of_gt hmR]
      rw [htot] at hexp
      have hge : (m : ℝ) * ((m : ℝ) * dbar ^ 2) ≤ (m : ℝ) * ∑ a ∈ S, (deg G S a : ℝ) * (deg G S a : ℝ) := by
        nlinarith
      exact le_of_mul_le_mul_left hge hmR
    have hsum_diff : ∑ v ∈ S, ((total G (rest G S v) : ℝ) - ((rest G S v).card : ℝ) * dbar) ≤
        -((m : ℝ) * (dbar ^ 2 - dbar)) := by
      rw [sum_sub_distrib, ← sum_mul, hsum_tv, hsum_nv]
      have htot : (total G S : ℝ) = (m : ℝ) * dbar := by dsimp only [dbar]; field_simp [ne_of_gt hmR]
      rw [htot]
      nlinarith
    have hf'_nonpos := shearerF'_nonpos hdbar_pos
    have hterm2 : -((m : ℝ) * (dbar ^ 2 - dbar)) * shearerF' dbar ≤
        shearerF' dbar * ∑ v ∈ S, ((total G (rest G S v) : ℝ) - ((rest G S v).card : ℝ) * dbar) := by
      nlinarith
    have hsum_lhs : ∑ v ∈ S, (1 + ((rest G S v).card : ℝ) * shearerF dbar +
          shearerF' dbar * ((total G (rest G S v) : ℝ) - ((rest G S v).card : ℝ) * dbar)) =
        (m : ℝ) + (m : ℝ) * ((m : ℝ) - 1 - dbar) * shearerF dbar +
          shearerF' dbar * ∑ v ∈ S, ((total G (rest G S v) : ℝ) - ((rest G S v).card : ℝ) * dbar) := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hSm, mul_one, ← sum_mul, ← mul_sum, hsum_nv]
    rw [hsum_lhs] at hsum
    have hode := shearerF_ode hdbar_pos
    have hfinal : (m : ℝ) * ((m : ℝ) * shearerF dbar) ≤ (m : ℝ) * (Imax.card : ℝ) := by
      nlinarith
    have hdiv := le_of_mul_le_mul_left hfinal hmR
    rwa [hSm]

/-- Shearer's 1983 Ramsey bound for `Erdos151.H`: for every `n` and `k ≥ 3`,
if `(k - 1) * (k - 2)^2 < n * ((k - 1) * log (k - 1) - (k - 1) + 1)`, then `k ≤ Erdos151.H n`! -/
private theorem shearer_H_ge {n k : ℕ} (hk : 3 ≤ k)
    (hn : ((k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) - 1) ^ 2 <
      (n : ℝ) * (((k - 1 : ℕ) : ℝ) * Real.log ((k - 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) + 1)) :
    k ≤ Erdos151.H n := by
  apply le_csSup
  · refine ⟨n, ?_⟩
    intro m hm
    obtain ⟨I, hI⟩ := hm ⊥ (by simp)
    rw [← hI.card_eq]; exact le_trans (card_le_univ I) (by simp)
  · intro G tri
    by_contra hno
    have hlt_k : ∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) → I.card < k := by
      intro I hI
      by_contra! hge
      obtain ⟨J, hJI, hJc⟩ := exists_subset_card_eq hge
      exact hno ⟨J, hI.mono (by simpa using hJI), hJc⟩
    have hdeg_le : ∀ v : Fin n, deg G univ v ≤ k - 1 := fun v => by
      have hind : G.IsIndepSet ((univ.filter (G.Adj v) : Finset (Fin n)) : Set (Fin n)) :=
        (G.isIndepSet_neighborSet_of_triangleFree tri v).mono fun _ h => (mem_filter.mp h).2
      have := hlt_k _ hind
      dsimp only [deg]
      omega
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0; simp at hn
      have h1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
      have h2 : (0 : ℝ) < (((k - 1 : ℕ) : ℝ) - 1) ^ 2 := by
        have : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k - 1 by omega)
        nlinarith
      nlinarith
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have htot_le : (total G univ : ℝ) ≤ (n : ℝ) * ((k - 1 : ℕ) : ℝ) := by
      have hnat : total G univ ≤ n * (k - 1) := by
        calc total G univ = ∑ v : Fin n, deg G univ v := rfl
          _ ≤ ∑ _v : Fin n, (k - 1) := sum_le_sum fun v _ => hdeg_le v
          _ = n * (k - 1) := by simp
      exact_mod_cast hnat
    have hdbar_le : (total G univ : ℝ) / (n : ℝ) ≤ ((k - 1 : ℕ) : ℝ) :=
      (div_le_iff₀ hnR).mpr (by linarith)
    obtain ⟨I, _, hIind, hIcard⟩ := shearer_indep_subset G tri n univ (by simp)
    rw [card_univ, Fintype.card_fin] at hIcard
    have hant := shearerF_antitone (div_nonneg (Nat.cast_nonneg _) (le_of_lt hnR)) hdbar_le
    have hI_le : (I.card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      have := hlt_k I hIind
      exact_mod_cast (show I.card ≤ k - 1 by omega)
    have hmul : (n : ℝ) * shearerF ((k - 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hant (le_of_lt hnR)) (hIcard.trans hI_le)
    have hk0 : ((k - 1 : ℕ) : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k - 1 by omega)
      linarith
    have hk1 : ((k - 1 : ℕ) : ℝ) ≠ 1 := by
      have : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k - 1 by omega)
      linarith
    simp only [shearerF, hk0, hk1, ↓reduceIte] at hmul
    have hsq_pos : 0 < (((k - 1 : ℕ) : ℝ) - 1) ^ 2 := by
      have : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k - 1 by omega)
      nlinarith
    rw [mul_div_assoc', div_le_iff₀ hsq_pos] at hmul
    linarith

end Shearer1983

namespace R321Witness

open Finset SimpleGraph
open scoped Classical

private def shift60 : Fin 12 → Fin 5 → Bool
  | 1, 4 => true
  | 2, 0 => true
  | 3, 3 => true
  | 4, 4 => true
  | 5, 1 => true
  | 5, 2 => true
  | 6, 2 => true
  | 6, 3 => true
  | 7, 3 => true
  | 7, 4 => true
  | 8, 1 => true
  | 9, 2 => true
  | 10, 0 => true
  | 11, 1 => true
  | _, _ => false

private lemma shift60_r0 : ∀ s : Fin 5, shift60 0 s = false := by decide

private lemma shift60_symm : ∀ r : Fin 12, ∀ s : Fin 5, shift60 (-r) (-s) = shift60 r s := by decide

private lemma shift60_nonempty : ∀ r : Fin 12, r ≠ 0 → ∃ s : Fin 5, shift60 r s = true := by decide

private lemma shift60_tf :
    ∀ r1 : Fin 12, ∀ s1 : Fin 5, ∀ r2 : Fin 12, ∀ s2 : Fin 5,
      shift60 r1 s1 = true → shift60 r2 s2 = true → shift60 (r1 + r2) (s1 + s2) = false := by
  decide +kernel

private def G60 : SimpleGraph (Fin 12 × Fin 5) where
  Adj u v := shift60 (u.1 - v.1) (u.2 - v.2) = true
  symm := ⟨fun u v h => by
    have hs := shift60_symm (u.1 - v.1) (u.2 - v.2)
    rw [neg_sub, neg_sub] at hs
    rw [hs, h]⟩
  loopless := ⟨fun u h => by
    simp only [sub_self] at h
    rw [shift60_r0] at h
    cases h⟩

private lemma G60_tf : G60.CliqueFree 3 := by
  intro t ht
  rw [isNClique_iff] at ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp ht.2
  have h1 : shift60 (a.1 - b.1) (a.2 - b.2) = true := ht.1 (by simp) (by simp) hab
  have h2 : shift60 (b.1 - c.1) (b.2 - c.2) = true := ht.1 (by simp) (by simp) hbc
  have h3 : shift60 (a.1 - c.1) (a.2 - c.2) = true := ht.1 (by simp) (by simp) hac
  have hno := shift60_tf (a.1 - b.1) (a.2 - b.2) (b.1 - c.1) (b.2 - c.2) h1 h2
  have hr : (a.1 - b.1) + (b.1 - c.1) = a.1 - c.1 := sub_add_sub_cancel a.1 b.1 c.1
  have hs : (a.2 - b.2) + (b.2 - c.2) = a.2 - c.2 := sub_add_sub_cancel a.2 b.2 c.2
  rw [hr, hs, h3] at hno
  cases hno

private def shiftSet (r0 : Fin 12) (s0 : Fin 5) (J : Finset (Fin 12 × Fin 5)) : Finset (Fin 12 × Fin 5) :=
  J.image (fun p => (p.1 - r0, p.2 - s0))

private lemma shiftSet_card (r0 : Fin 12) (s0 : Fin 5) (J : Finset (Fin 12 × Fin 5)) :
    (shiftSet r0 s0 J).card = J.card := by
  apply card_image_of_injective
  intro p q hpq
  simp only [Prod.mk.injEq] at hpq
  exact Prod.ext (sub_left_inj.mp hpq.1) (sub_left_inj.mp hpq.2)

private lemma shiftSet_fst_card (r0 : Fin 12) (s0 : Fin 5) (J : Finset (Fin 12 × Fin 5)) :
    ((shiftSet r0 s0 J).image Prod.fst).card = (J.image Prod.fst).card := by
  have heq : (shiftSet r0 s0 J).image Prod.fst = (J.image Prod.fst).image (· - r0) := by
    ext r; simp [shiftSet]
  rw [heq]
  exact card_image_of_injective _ (fun a b h => sub_left_inj.mp h)

private lemma shiftSet_indep (r0 : Fin 12) (s0 : Fin 5) {J : Finset (Fin 12 × Fin 5)}
    (hJ : G60.IsIndepSet (J : Set (Fin 12 × Fin 5))) :
    G60.IsIndepSet ((shiftSet r0 s0 J : Finset (Fin 12 × Fin 5)) : Set (Fin 12 × Fin 5)) := by
  intro u hu v hv hne hadj
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hv
  have hpq : p ≠ q := fun h => hne (by rw [h])
  apply hJ hp hq hpq
  change shift60 (p.1 - q.1) (p.2 - q.2) = true
  change shift60 ((p.1 - r0) - (q.1 - r0)) ((p.2 - s0) - (q.2 - s0)) = true at hadj
  rwa [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at hadj

private def fiber (J : Finset (Fin 12 × Fin 5)) (r : Fin 12) : Finset (Fin 5) :=
  univ.filter (fun s => (r, s) ∈ J)

private lemma card_eq_sum_fiber (J : Finset (Fin 12 × Fin 5)) :
    J.card = ∑ r : Fin 12, (fiber J r).card := by
  have h1 : J.card = ∑ r : Fin 12, (J.filter (fun p => p.1 = r)).card := by
    rw [← card_biUnion]
    · congr 1; ext p; simp
    · intro r1 _ r2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((mem_filter.mp hp1).2.symm.trans (mem_filter.mp hp2).2)
  rw [h1]
  refine sum_congr rfl fun r _ => ?_
  apply Finset.card_bij (fun p _ => p.2)
  · intro p hp
    obtain ⟨hpJ, hpr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_univ _, by rwa [← hpr]⟩
  · intro p1 hp1 p2 hp2 heq
    exact Prod.ext ((mem_filter.mp hp1).2.trans (mem_filter.mp hp2).2.symm) heq
  · intro s hs
    exact ⟨(r, s), mem_filter.mpr ⟨(mem_filter.mp hs).2, rfl⟩, rfl⟩

private lemma fst_card_eq_sum_fiber (J : Finset (Fin 12 × Fin 5)) :
    (J.image Prod.fst).card = ∑ r : Fin 12, if 0 < (fiber J r).card then 1 else 0 := by
  rw [← card_filter]
  congr 1
  ext r
  simp only [mem_image, mem_filter, mem_univ, true_and, card_pos, Finset.Nonempty, fiber]
  constructor
  · rintro ⟨⟨r', s⟩, hmem, rfl⟩; exact ⟨s, hmem⟩
  · rintro ⟨s, hmem⟩; exact ⟨(r, s), hmem, rfl⟩

private lemma fiber_shiftSet (r0 : Fin 12) (s0 : Fin 5) (J : Finset (Fin 12 × Fin 5)) (r : Fin 12) :
    fiber (shiftSet r0 s0 J) r = (fiber J (r + r0)).image (· - s0) := by
  ext s
  simp only [fiber, shiftSet, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨⟨r', s'⟩, hmem, heq⟩
    simp only [Prod.mk.injEq] at heq
    refine ⟨s', ?_, heq.2⟩
    have : r' = r + r0 := by rw [← heq.1, sub_add_cancel]
    rwa [← this]
  · rintro ⟨s', hmem, rfl⟩
    exact ⟨(r + r0, s'), hmem, by simp⟩

private lemma orbit_card3 :
    ∀ A : Finset (Fin 5), A.card = 3 →
      ∃ t : Fin 5, A.image (· - t) = {0, 1, 2} ∨ A.image (· - t) = {0, 1, 3} := by
  decide

private lemma orbit_card2 :
    ∀ A : Finset (Fin 5), A.card = 2 →
      ∃ t : Fin 5, A.image (· - t) = {0, 1} ∨ A.image (· - t) = {0, 2} := by
  decide

-- Allowed shifts in class r != 0 given A0 in fiber 0
private def availMask (a0 : Fin 5 → Bool) (r : Fin 12) : Finset (Fin 5) :=
  univ.filter (fun s => ∀ a : Fin 5, a0 a = true → shift60 r (s - a) = false)

private def is012 (s : Fin 5) : Bool := s == 0 || s == 1 || s == 2
private def is013 (s : Fin 5) : Bool := s == 0 || s == 1 || s == 3
private def is01 (s : Fin 5) : Bool := s == 0 || s == 1
private def is02 (s : Fin 5) : Bool := s == 0 || s == 2

private lemma avail_card_le2_012 : ∀ r : Fin 12, r ≠ 0 → (availMask is012 r).card ≤ 2 := by decide
private lemma avail_card_le2_013 : ∀ r : Fin 12, r ≠ 0 → (availMask is013 r).card ≤ 2 := by decide

private def setsCompat (r1 : Fin 12) (A1 : Finset (Fin 5)) (r2 : Fin 12) (A2 : Finset (Fin 5)) : Bool :=
  decide (r1 ≠ r2 ∧ ∀ s1 ∈ A1, ∀ s2 ∈ A2, shift60 (r1 - r2) (s1 - s2) = false)

private lemma no_triple_012 :
    ∀ r1 r2 r3 : Fin 12, r1 ≠ 0 → r2 ≠ 0 → r3 ≠ 0 →
      (availMask is012 r1).card = 2 → (availMask is012 r2).card = 2 → (availMask is012 r3).card = 2 →
      setsCompat r1 (availMask is012 r1) r2 (availMask is012 r2) = true →
      setsCompat r1 (availMask is012 r1) r3 (availMask is012 r3) = true →
      setsCompat r2 (availMask is012 r2) r3 (availMask is012 r3) = false := by
  decide +kernel

private lemma no_triple_013 :
    ∀ r1 r2 r3 : Fin 12, r1 ≠ 0 → r2 ≠ 0 → r3 ≠ 0 →
      (availMask is013 r1).card = 2 → (availMask is013 r2).card = 2 → (availMask is013 r3).card = 2 →
      setsCompat r1 (availMask is013 r1) r2 (availMask is013 r2) = true →
      setsCompat r1 (availMask is013 r1) r3 (availMask is013 r3) = true →
      setsCompat r2 (availMask is013 r2) r3 (availMask is013 r3) = false := by
  decide +kernel

-- For |J_0| = 2, encode the 2-element subsets of availMask as pairs (a, b) with a < b!
private def pairCompat (r1 : Fin 12) (a1 b1 : Fin 5) (r2 : Fin 12) (a2 b2 : Fin 5) : Bool :=
  (r1 != r2) &&
  !shift60 (r1 - r2) (a1 - a2) && !shift60 (r1 - r2) (a1 - b2) &&
  !shift60 (r1 - r2) (b1 - a2) && !shift60 (r1 - r2) (b1 - b2)

private def validPair (a0 : Fin 5 → Bool) (r : Fin 12) (a b : Fin 5) : Bool :=
  (r != 0) && decide (a < b) &&
  decide (a ∈ availMask a0 r) && decide (b ∈ availMask a0 r)

private def allPairs (a0 : Fin 5 → Bool) : List (Fin 12 × Fin 5 × Fin 5) :=
  (List.finRange 12).flatMap fun r =>
    (List.finRange 5).flatMap fun a =>
      (List.finRange 5).filterMap fun b =>
        if validPair a0 r a b then some (r, a, b) else none

private def no4CliqueList (L : List (Fin 12 × Fin 5 × Fin 5)) : Bool :=
  let arr := L.toArray
  let n := arr.size
  (List.range n).all fun i =>
    let p1 := arr[i]!
    (List.range n).all fun j =>
      if j ≤ i then true else
      let p2 := arr[j]!
      if !pairCompat p1.1 p1.2.1 p1.2.2 p2.1 p2.2.1 p2.2.2 then true else
      (List.range n).all fun k =>
        if k ≤ j then true else
        let p3 := arr[k]!
        if !(pairCompat p1.1 p1.2.1 p1.2.2 p3.1 p3.2.1 p3.2.2 &&
             pairCompat p2.1 p2.2.1 p2.2.2 p3.1 p3.2.1 p3.2.2) then true else
        (List.range n).all fun l =>
          if l ≤ k then true else
          let p4 := arr[l]!
          !(pairCompat p1.1 p1.2.1 p1.2.2 p4.1 p4.2.1 p4.2.2 &&
            pairCompat p2.1 p2.2.1 p2.2.2 p4.1 p4.2.1 p4.2.2 &&
            pairCompat p3.1 p3.2.1 p3.2.2 p4.1 p4.2.1 p4.2.2)

private lemma no4Clique_01 : no4CliqueList (allPairs is01) = true := by decide +kernel
private lemma no4Clique_02 : no4CliqueList (allPairs is02) = true := by decide +kernel

private lemma pairCompat_symm (r1 : Fin 12) (a1 b1 : Fin 5) (r2 : Fin 12) (a2 b2 : Fin 5) :
    pairCompat r1 a1 b1 r2 a2 b2 = pairCompat r2 a2 b2 r1 a1 b1 := by
  have h1 := shift60_symm (r1 - r2) (a1 - a2); rw [neg_sub, neg_sub] at h1
  have h2 := shift60_symm (r1 - r2) (a1 - b2); rw [neg_sub, neg_sub] at h2
  have h3 := shift60_symm (r1 - r2) (b1 - a2); rw [neg_sub, neg_sub] at h3
  have h4 := shift60_symm (r1 - r2) (b1 - b2); rw [neg_sub, neg_sub] at h4
  have hne : (r1 != r2) = (r2 != r1) := (show ∀ x y : Fin 12, (x != y) = (y != x) by decide) r1 r2
  simp only [pairCompat, hne, ← h1, ← h2, ← h3, ← h4]
  cases (r2 != r1) <;> cases shift60 (r2 - r1) (a2 - a1) <;>
    cases shift60 (r2 - r1) (b2 - a1) <;> cases shift60 (r2 - r1) (a2 - b1) <;>
    cases shift60 (r2 - r1) (b2 - b1) <;> rfl

private lemma mem_allPairs_iff (a0 : Fin 5 → Bool) (r : Fin 12) (a b : Fin 5) :
    (r, a, b) ∈ allPairs a0 ↔ validPair a0 r a b = true := by
  simp only [allPairs, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨r', a', b', h⟩
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; assumption
    · cases h
  · intro hv
    exact ⟨r, a, b, by simp [hv]⟩

private lemma no_four_validPairs (a0 : Fin 5 → Bool) (hcheck : no4CliqueList (allPairs a0) = true)
    (q1 q2 q3 q4 : Fin 12 × Fin 5 × Fin 5)
    (hv1 : validPair a0 q1.1 q1.2.1 q1.2.2 = true)
    (hv2 : validPair a0 q2.1 q2.2.1 q2.2.2 = true)
    (hv3 : validPair a0 q3.1 q3.2.1 q3.2.2 = true)
    (hv4 : validPair a0 q4.1 q4.2.1 q4.2.2 = true)
    (c12 : pairCompat q1.1 q1.2.1 q1.2.2 q2.1 q2.2.1 q2.2.2 = true)
    (c13 : pairCompat q1.1 q1.2.1 q1.2.2 q3.1 q3.2.1 q3.2.2 = true)
    (c14 : pairCompat q1.1 q1.2.1 q1.2.2 q4.1 q4.2.1 q4.2.2 = true)
    (c23 : pairCompat q2.1 q2.2.1 q2.2.2 q3.1 q3.2.1 q3.2.2 = true)
    (c24 : pairCompat q2.1 q2.2.1 q2.2.2 q4.1 q4.2.1 q4.2.2 = true)
    (c34 : pairCompat q3.1 q3.2.1 q3.2.2 q4.1 q4.2.1 q4.2.2 = true) : False := by
  let L := allPairs a0
  let arr := L.toArray
  have hm : ∀ q, validPair a0 q.1 q.2.1 q.2.2 = true → ∃ i < arr.size, arr[i]! = q := fun q hv => by
    have hmem : q ∈ L := (mem_allPairs_iff a0 q.1 q.2.1 q.2.2).mpr hv
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨i, by simpa [arr] using hi, ?_⟩
    have h1 : arr[i]'(by simpa [arr] using hi) = q := by simpa [arr] using heq
    rw [getElem!_pos arr i (by simpa [arr] using hi), h1]
  obtain ⟨i1, hi1, he1⟩ := hm q1 hv1
  obtain ⟨i2, hi2, he2⟩ := hm q2 hv2
  obtain ⟨i3, hi3, he3⟩ := hm q3 hv3
  obtain ⟨i4, hi4, he4⟩ := hm q4 hv4
  have ne_of_compat : ∀ {p q : Fin 12 × Fin 5 × Fin 5},
      pairCompat p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 = true → p ≠ q := fun {p q} hc heq => by
    subst heq; simp [pairCompat] at hc
  have h12 : i1 ≠ i2 := fun h => ne_of_compat c12 (he1.symm.trans (h ▸ he2))
  have h13 : i1 ≠ i3 := fun h => ne_of_compat c13 (he1.symm.trans (h ▸ he3))
  have h14 : i1 ≠ i4 := fun h => ne_of_compat c14 (he1.symm.trans (h ▸ he4))
  have h23 : i2 ≠ i3 := fun h => ne_of_compat c23 (he2.symm.trans (h ▸ he3))
  have h24 : i2 ≠ i4 := fun h => ne_of_compat c24 (he2.symm.trans (h ▸ he4))
  have h34 : i3 ≠ i4 := fun h => ne_of_compat c34 (he3.symm.trans (h ▸ he4))
  -- Extract the 4 distinct indices i1, i2, i3, i4 in strictly increasing order via min'!
  let S : Finset ℕ := {i1, i2, i3, i4}
  have hScard : S.card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair h34] <;> simp [h12, h13, h14, h23, h24]
  have hS0ne : S.Nonempty := ⟨i1, by simp [S]⟩
  let j0 := S.min' hS0ne
  have hj0S : j0 ∈ S := min'_mem S hS0ne
  let S1 := S.erase j0
  have hS1c : S1.card = 3 := by rw [card_erase_of_mem hj0S, hScard]
  have hS1ne : S1.Nonempty := card_pos.mp (by omega)
  let j1 := S1.min' hS1ne
  have hj1S1 : j1 ∈ S1 := min'_mem S1 hS1ne
  have hj1S : j1 ∈ S := mem_of_mem_erase hj1S1
  have hj01 : j0 < j1 := lt_of_le_of_ne (min'_le S j1 hj1S) (mem_erase.mp hj1S1).1.symm
  let S2 := S1.erase j1
  have hS2c : S2.card = 2 := by rw [card_erase_of_mem hj1S1, hS1c]
  have hS2ne : S2.Nonempty := card_pos.mp (by omega)
  let j2 := S2.min' hS2ne
  have hj2S2 : j2 ∈ S2 := min'_mem S2 hS2ne
  have hj2S1 : j2 ∈ S1 := mem_of_mem_erase hj2S2
  have hj2S : j2 ∈ S := mem_of_mem_erase hj2S1
  have hj12 : j1 < j2 := lt_of_le_of_ne (min'_le S1 j2 hj2S1) (mem_erase.mp hj2S2).1.symm
  let S3 := S2.erase j2
  have hS3c : S3.card = 1 := by rw [card_erase_of_mem hj2S2, hS2c]
  have hS3ne : S3.Nonempty := card_pos.mp (by omega)
  let j3 := S3.min' hS3ne
  have hj3S3 : j3 ∈ S3 := min'_mem S3 hS3ne
  have hj3S2 : j3 ∈ S2 := mem_of_mem_erase hj3S3
  have hj3S : j3 ∈ S := mem_of_mem_erase (mem_of_mem_erase hj3S2)
  have hj23 : j2 < j3 := lt_of_le_of_ne (min'_le S2 j3 hj3S2) (mem_erase.mp hj3S3).1.symm
  have hltN : ∀ x ∈ S, x < arr.size := fun x hx => by
    simp only [S, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcomp_S : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      pairCompat (arr[x]!).1 (arr[x]!).2.1 (arr[x]!).2.2 (arr[y]!).1 (arr[y]!).2.1 (arr[y]!).2.2 = true := by
    intro x hx y hy hxy
    simp only [S, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact (hxy rfl).elim
    · rw [he1, he2]; exact c12
    · rw [he1, he3]; exact c13
    · rw [he1, he4]; exact c14
    · rw [he2, he1, pairCompat_symm]; exact c12
    · exact (hxy rfl).elim
    · rw [he2, he3]; exact c23
    · rw [he2, he4]; exact c24
    · rw [he3, he1, pairCompat_symm]; exact c13
    · rw [he3, he2, pairCompat_symm]; exact c23
    · exact (hxy rfl).elim
    · rw [he3, he4]; exact c34
    · rw [he4, he1, pairCompat_symm]; exact c14
    · rw [he4, he2, pairCompat_symm]; exact c24
    · rw [he4, he3, pairCompat_symm]; exact c34
    · exact (hxy rfl).elim
  simp only [no4CliqueList, List.all_eq_true, List.mem_range] at hcheck
  have h0 := hcheck j0 (hltN j0 hj0S) j1 (hltN j1 hj1S)
  rw [if_neg (by omega)] at h0
  rw [hcomp_S j0 hj0S j1 hj1S (by omega)] at h0
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at h0
  have h1 := h0 j2 (hltN j2 hj2S)
  rw [if_neg (by omega)] at h1
  rw [hcomp_S j0 hj0S j2 hj2S (by omega), hcomp_S j1 hj1S j2 hj2S (by omega)] at h1
  simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at h1
  have h2 := h1 j3 (hltN j3 hj3S)
  rw [if_neg (by omega)] at h2
  rw [hcomp_S j0 hj0S j3 hj3S (by omega), hcomp_S j1 hj1S j3 hj3S (by omega),
      hcomp_S j2 hj2S j3 hj3S (by omega)] at h2
  simp at h2

private lemma indep65_excess (J : Finset (Fin 12 × Fin 5))
    (hJ : G60.IsIndepSet (J : Set (Fin 12 × Fin 5))) :
    J.card ≤ (J.image Prod.fst).card + 4 := by
  by_cases hEmpty : J = ∅
  · subst hEmpty; simp
  -- Pick r0 maximizing (fiber J r).card
  obtain ⟨r0, _, hr0max⟩ := exists_max_image (univ : Finset (Fin 12)) (fun r => (fiber J r).card) univ_nonempty
  have hr0pos : 0 < (fiber J r0).card := by
    by_contra h0
    have hall : ∀ r : Fin 12, (fiber J r).card = 0 := fun r => by
      have := hr0max r (mem_univ r); omega
    have hJc : J.card = 0 := by rw [card_eq_sum_fiber]; simp [hall]
    exact hEmpty (card_eq_zero.mp hJc)
  -- Helper: prove excess <= 4 after shifting J
  suffices hmain : ∀ J' : Finset (Fin 12 × Fin 5),
      G60.IsIndepSet (J' : Set (Fin 12 × Fin 5)) →
      (∀ r : Fin 12, (fiber J' r).card ≤ (fiber J' 0).card) →
      (∑ r : Fin 12, ((fiber J' r).card - 1)) ≤ 4 by
    have hshift := hmain (shiftSet r0 0 J) (shiftSet_indep r0 0 hJ) (fun r => by
      rw [fiber_shiftSet, fiber_shiftSet, card_image_of_injective _ (fun a b h => sub_left_inj.mp h),
          card_image_of_injective _ (fun a b h => sub_left_inj.mp h), zero_add]
      exact hr0max (r + r0) (mem_univ _))
    rw [← shiftSet_card r0 0 J, ← shiftSet_fst_card r0 0 J, card_eq_sum_fiber, fst_card_eq_sum_fiber]
    have hsplit : ∀ r : Fin 12, (fiber (shiftSet r0 0 J) r).card =
        (if 0 < (fiber (shiftSet r0 0 J) r).card then 1 else 0) + ((fiber (shiftSet r0 0 J) r).card - 1) := by
      intro r; split <;> omega
    calc ∑ r : Fin 12, (fiber (shiftSet r0 0 J) r).card
        = ∑ r : Fin 12, ((if 0 < (fiber (shiftSet r0 0 J) r).card then 1 else 0) +
            ((fiber (shiftSet r0 0 J) r).card - 1)) := sum_congr rfl fun r _ => hsplit r
      _ = (∑ r : Fin 12, if 0 < (fiber (shiftSet r0 0 J) r).card then 1 else 0) +
            ∑ r : Fin 12, ((fiber (shiftSet r0 0 J) r).card - 1) := sum_add_distrib
      _ ≤ _ := Nat.add_le_add_left hshift _
  intro J' hJ' hmax
  have hfib_le5 : (fiber J' 0).card ≤ 5 := by
    have := card_le_univ (fiber J' 0); simpa using this
  have hind_pt : ∀ r1 r2 : Fin 12, ∀ s1 ∈ fiber J' r1, ∀ s2 ∈ fiber J' r2,
      shift60 (r1 - r2) (s1 - s2) = false := by
    intro r1 r2 s1 hs1 s2 hs2
    by_cases heq : (r1, s1) = (r2, s2)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp [shift60_r0]
    · have := hJ' (mem_filter.mp hs1).2 (mem_filter.mp hs2).2 heq
      change shift60 (r1 - r2) (s1 - s2) ≠ true at this
      simpa using this
  -- Case 1: |fiber J' 0| <= 1
  by_cases hc1 : (fiber J' 0).card ≤ 1
  · have hzero : ∀ r : Fin 12, (fiber J' r).card - 1 = 0 := fun r => by have := hmax r; omega
    simp [hzero]
  -- Case 2: |fiber J' 0| = 5
  by_cases hc5 : (fiber J' 0).card = 5
  · have hzero : ∀ r : Fin 12, r ≠ 0 → (fiber J' r).card = 0 := by
      intro r hr
      obtain ⟨sh, hsh⟩ := shift60_nonempty r hr
      apply card_eq_zero.mpr; apply eq_empty_of_forall_notMem
      intro s hs
      have h0 : s - sh ∈ fiber J' 0 := by
        have huniv : fiber J' 0 = univ := eq_univ_of_card _ (by simpa using hc5)
        rw [huniv]; exact mem_univ _
      have hno := hind_pt r 0 s hs (s - sh) h0
      simp only [sub_zero, sub_sub_cancel] at hno
      rw [hsh] at hno; cases hno
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin 12))]
    have hrest : ∑ r ∈ univ.erase (0 : Fin 12), ((fiber J' r).card - 1) = 0 :=
      sum_eq_zero fun r hr => by simp [hzero r (mem_erase.mp hr).1]
    omega
  -- Case 3: |fiber J' 0| = 4
  by_cases hc4 : (fiber J' 0).card = 4
  · have hle1 : ∀ r : Fin 12, r ≠ 0 → (fiber J' r).card ≤ 1 := by
      intro r hr
      obtain ⟨sh, hsh⟩ := shift60_nonempty r hr
      have hmap : (fiber J' r).image (· - sh) ⊆ univ \ fiber J' 0 := by
        intro x hx
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
        refine mem_sdiff.mpr ⟨mem_univ _, fun h0 => ?_⟩
        have hno := hind_pt r 0 s hs (s - sh) h0
        simp only [sub_zero, sub_sub_cancel] at hno
        rw [hsh] at hno; cases hno
      have hc := card_le_card hmap
      rw [card_image_of_injective _ (fun a b h => sub_left_inj.mp h)] at hc
      have hsd := card_sdiff_add_card_eq_card (subset_univ (fiber J' 0))
      rw [card_univ, Fintype.card_fin] at hsd
      omega
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin 12))]
    have hrest : ∑ r ∈ univ.erase (0 : Fin 12), ((fiber J' r).card - 1) = 0 :=
      sum_eq_zero fun r hr => by have := hle1 r (mem_erase.mp hr).1; omega
    omega
  -- Case 4: |fiber J' 0| = 3
  by_cases hc3 : (fiber J' 0).card = 3
  · obtain ⟨t, ht⟩ := orbit_card3 (fiber J' 0) hc3
    -- Shift J' by (0, t) so fiber 0 becomes {0,1,2} or {0,1,3}!
    let J2 := shiftSet 0 t J'
    have hJ2 : G60.IsIndepSet (J2 : Set (Fin 12 × Fin 5)) := shiftSet_indep 0 t hJ'
    have hfib_eq : ∀ r : Fin 12, (fiber J2 r).card = (fiber J' r).card := fun r => by
      rw [fiber_shiftSet, add_zero, card_image_of_injective _ (fun a b h => sub_left_inj.mp h)]
    have hfib0 : fiber J2 0 = {0, 1, 2} ∨ fiber J2 0 = {0, 1, 3} := by
      simpa [J2, fiber_shiftSet] using ht
    have hsum_eq : ∑ r : Fin 12, ((fiber J' r).card - 1) = ∑ r : Fin 12, ((fiber J2 r).card - 1) :=
      sum_congr rfl fun r _ => by rw [hfib_eq r]
    rw [hsum_eq, ← add_sum_erase _ _ (mem_univ (0 : Fin 12))]
    have h0card : (fiber J2 0).card = 3 := by rw [hfib_eq 0, hc3]
    -- Helper for both a0 = is012 and a0 = is013
    have hcase3 : ∀ (a0 : Fin 5 → Bool),
        (∀ a : Fin 5, a0 a = true → a ∈ fiber J2 0) →
        (∀ r : Fin 12, r ≠ 0 → (availMask a0 r).card ≤ 2) →
        (∀ r1 r2 r3 : Fin 12, r1 ≠ 0 → r2 ≠ 0 → r3 ≠ 0 →
          (availMask a0 r1).card = 2 → (availMask a0 r2).card = 2 → (availMask a0 r3).card = 2 →
          setsCompat r1 (availMask a0 r1) r2 (availMask a0 r2) = true →
          setsCompat r1 (availMask a0 r1) r3 (availMask a0 r3) = true →
          setsCompat r2 (availMask a0 r2) r3 (availMask a0 r3) = false) →
        ∑ r ∈ univ.erase (0 : Fin 12), ((fiber J2 r).card - 1) ≤ 2 := by
      intro a0 ha0 hav2 hnotrip
      have hsub_av : ∀ r : Fin 12, r ≠ 0 → fiber J2 r ⊆ availMask a0 r := by
        intro r hr s hs
        refine mem_filter.mpr ⟨mem_univ _, fun a ha => ?_⟩
        have hne : (r, s) ≠ (0, a) := fun h => hr (Prod.mk.inj h).1
        have := hJ2 (mem_filter.mp hs).2 (mem_filter.mp (ha0 a ha)).2 hne
        change shift60 (r - 0) (s - a) ≠ true at this
        simpa using this
      let big := (univ.erase (0 : Fin 12)).filter (fun r => (fiber J2 r).card = 2)
      have hterm : ∀ r ∈ univ.erase (0 : Fin 12), (fiber J2 r).card - 1 = if r ∈ big then 1 else 0 := by
        intro r hr
        have hle := (card_le_card (hsub_av r (mem_erase.mp hr).1)).trans (hav2 r (mem_erase.mp hr).1)
        simp only [big, mem_filter, hr, true_and]
        split <;> omega
      rw [sum_congr rfl hterm, ← sum_filter, sum_const, smul_eq_mul, mul_one]
      have hfilt : (univ.erase (0 : Fin 12)).filter (· ∈ big) = big := by
        ext r; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
      rw [hfilt]
      by_contra! hgt2
      have h3 : 3 ≤ big.card := by omega
      obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq h3
      obtain ⟨r1, r2, r3, h12, h13, h23, rfl⟩ := card_eq_three.mp hTcard
      have hr_info : ∀ r ∈ ({r1, r2, r3} : Finset (Fin 12)),
          r ≠ 0 ∧ (availMask a0 r).card = 2 ∧ fiber J2 r = availMask a0 r := by
        intro r hr
        have hmem := hTsub hr
        have hr0 : r ≠ 0 := (mem_erase.mp (mem_filter.mp hmem).1).1
        have hfc : (fiber J2 r).card = 2 := (mem_filter.mp hmem).2
        have hsub := hsub_av r hr0
        have hav := hav2 r hr0
        have heq := eq_of_subset_of_card_le hsub (by omega)
        exact ⟨hr0, by rw [← heq, hfc], heq⟩
      obtain ⟨hr10, ha1, he1⟩ := hr_info r1 (by simp)
      obtain ⟨hr20, ha2, he2⟩ := hr_info r2 (by simp)
      obtain ⟨hr30, ha3, he3⟩ := hr_info r3 (by simp)
      have hcomp : ∀ u v : Fin 12, u ≠ v → fiber J2 u = availMask a0 u → fiber J2 v = availMask a0 v →
          setsCompat u (availMask a0 u) v (availMask a0 v) = true := by
        intro u v huv hu hv
        simp only [setsCompat, decide_eq_true_eq]
        refine ⟨huv, fun s1 hs1 s2 hs2 => ?_⟩
        rw [← hu] at hs1; rw [← hv] at hs2
        have hne : (u, s1) ≠ (v, s2) := fun h => huv (Prod.mk.inj h).1
        have := hJ2 (mem_filter.mp hs1).2 (mem_filter.mp hs2).2 hne
        change shift60 (u - v) (s1 - s2) ≠ true at this
        simpa using this
      have h12c := hcomp r1 r2 h12 he1 he2
      have h13c := hcomp r1 r3 h13 he1 he3
      have h23c := hcomp r2 r3 h23 he2 he3
      have hno := hnotrip r1 r2 r3 hr10 hr20 hr30 ha1 ha2 ha3 h12c h13c
      rw [h23c] at hno; cases hno
    rcases hfib0 with h012 | h013
    · have hrest := hcase3 is012 (fun a ha => by
        rw [h012]; fin_cases a <;> simp [is012] at ha ⊢) avail_card_le2_012 no_triple_012
      omega
    · have hrest := hcase3 is013 (fun a ha => by
        rw [h013]; fin_cases a <;> simp [is013] at ha ⊢) avail_card_le2_013 no_triple_013
      omega
  -- Case 5: |fiber J' 0| = 2
  · have hc2 : (fiber J' 0).card = 2 := by omega
    obtain ⟨t, ht⟩ := orbit_card2 (fiber J' 0) hc2
    let J2 := shiftSet 0 t J'
    have hJ2 : G60.IsIndepSet (J2 : Set (Fin 12 × Fin 5)) := shiftSet_indep 0 t hJ'
    have hfib_eq : ∀ r : Fin 12, (fiber J2 r).card = (fiber J' r).card := fun r => by
      rw [fiber_shiftSet, add_zero, card_image_of_injective _ (fun a b h => sub_left_inj.mp h)]
    have hfib0 : fiber J2 0 = {0, 1} ∨ fiber J2 0 = {0, 2} := by
      simpa [J2, fiber_shiftSet] using ht
    have hsum_eq : ∑ r : Fin 12, ((fiber J' r).card - 1) = ∑ r : Fin 12, ((fiber J2 r).card - 1) :=
      sum_congr rfl fun r _ => by rw [hfib_eq r]
    rw [hsum_eq, ← add_sum_erase _ _ (mem_univ (0 : Fin 12))]
    have h0card : (fiber J2 0).card = 2 := by rw [hfib_eq 0, hc2]
    have hmax2 : ∀ r : Fin 12, (fiber J2 r).card ≤ 2 := fun r => by rw [hfib_eq r]; have := hmax r; omega
    have hcase2 : ∀ (a0 : Fin 5 → Bool),
        (∀ a : Fin 5, a0 a = true → a ∈ fiber J2 0) →
        no4CliqueList (allPairs a0) = true →
        ∑ r ∈ univ.erase (0 : Fin 12), ((fiber J2 r).card - 1) ≤ 3 := by
      intro a0 ha0 hcheck
      let big := (univ.erase (0 : Fin 12)).filter (fun r => (fiber J2 r).card = 2)
      have hterm : ∀ r ∈ univ.erase (0 : Fin 12), (fiber J2 r).card - 1 = if r ∈ big then 1 else 0 := by
        intro r hr
        have hle := hmax2 r
        simp only [big, mem_filter, hr, true_and]
        split <;> omega
      rw [sum_congr rfl hterm, ← sum_filter, sum_const, smul_eq_mul, mul_one]
      have hfilt : (univ.erase (0 : Fin 12)).filter (· ∈ big) = big := by
        ext r; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
      rw [hfilt]
      by_contra! hgt3
      have h4 : 4 ≤ big.card := by omega
      obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq h4
      -- Extract 4 distinct elements of T
      have hTne : T.Nonempty := card_pos.mp (by omega)
      obtain ⟨r1, hr1T⟩ := hTne
      have hT1 : (T.erase r1).card = 3 := by rw [card_erase_of_mem hr1T, hTcard]
      obtain ⟨r2, r3, r4, h23, h24, h34, hTeq⟩ := card_eq_three.mp hT1
      have hr2e : r2 ∈ T.erase r1 := hTeq ▸ by simp
      have hr3e : r3 ∈ T.erase r1 := hTeq ▸ by simp
      have hr4e : r4 ∈ T.erase r1 := hTeq ▸ by simp
      have h12 : r1 ≠ r2 := (mem_erase.mp hr2e).1.symm
      have h13 : r1 ≠ r3 := (mem_erase.mp hr3e).1.symm
      have h14 : r1 ≠ r4 := (mem_erase.mp hr4e).1.symm
      have extract_pair : ∀ r ∈ big, ∃ a b : Fin 5,
          a ∈ fiber J2 r ∧ b ∈ fiber J2 r ∧ validPair a0 r a b = true := by
        intro r hr
        have hr0 : r ≠ 0 := (mem_erase.mp (mem_filter.mp hr).1).1
        have hfc : (fiber J2 r).card = 2 := (mem_filter.mp hr).2
        obtain ⟨x, y, hxy, heq⟩ := card_eq_two.mp hfc
        have hx : x ∈ fiber J2 r := heq ▸ by simp
        have hy : y ∈ fiber J2 r := heq ▸ by simp
        have hsub : ∀ s ∈ fiber J2 r, s ∈ availMask a0 r := fun s hs =>
          mem_filter.mpr ⟨mem_univ _, fun a ha => by
            have hne : (r, s) ≠ (0, a) := fun h => hr0 (Prod.mk.inj h).1
            have := hJ2 (mem_filter.mp hs).2 (mem_filter.mp (ha0 a ha)).2 hne
            change shift60 (r - 0) (s - a) ≠ true at this
            simpa using this⟩
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact ⟨x, y, hx, hy, by simp [validPair, hr0, hlt, hsub x hx, hsub y hy]⟩
        · exact ⟨y, x, hy, hx, by simp [validPair, hr0, hgt, hsub y hy, hsub x hx]⟩
      obtain ⟨a1, b1, ha1, hb1, hv1⟩ := extract_pair r1 (hTsub hr1T)
      obtain ⟨a2, b2, ha2, hb2, hv2⟩ := extract_pair r2 (hTsub (mem_of_mem_erase hr2e))
      obtain ⟨a3, b3, ha3, hb3, hv3⟩ := extract_pair r3 (hTsub (mem_of_mem_erase hr3e))
      obtain ⟨a4, b4, ha4, hb4, hv4⟩ := extract_pair r4 (hTsub (mem_of_mem_erase hr4e))
      have mk_compat : ∀ {u v : Fin 12} {au bu av bv : Fin 5}, u ≠ v →
          au ∈ fiber J2 u → bu ∈ fiber J2 u → av ∈ fiber J2 v → bv ∈ fiber J2 v →
          pairCompat u au bu v av bv = true := by
        intro u v au bu av bv huv hau hbu hav hbv
        have hno : ∀ su ∈ fiber J2 u, ∀ sv ∈ fiber J2 v, shift60 (u - v) (su - sv) = false := by
          intro su hsu sv hsv
          have hne : (u, su) ≠ (v, sv) := fun h => huv (Prod.mk.inj h).1
          have := hJ2 (mem_filter.mp hsu).2 (mem_filter.mp hsv).2 hne
          change shift60 (u - v) (su - sv) ≠ true at this
          simpa using this
        simp [pairCompat, huv, hno au hau av hav, hno au hau bv hbv,
              hno bu hbu av hav, hno bu hbu bv hbv]
      exact no_four_validPairs a0 hcheck (r1, a1, b1) (r2, a2, b2) (r3, a3, b3) (r4, a4, b4)
        hv1 hv2 hv3 hv4
        (mk_compat h12 ha1 hb1 ha2 hb2) (mk_compat h13 ha1 hb1 ha3 hb3)
        (mk_compat h14 ha1 hb1 ha4 hb4) (mk_compat h23 ha2 hb2 ha3 hb3)
        (mk_compat h24 ha2 hb2 ha4 hb4) (mk_compat h34 ha3 hb3 ha4 hb4)
    rcases hfib0 with h01 | h02
    · have hrest := hcase2 is01 (fun a ha => by
        rw [h01]; fin_cases a <;> simp [is01] at ha ⊢) no4Clique_01
      omega
    · have hrest := hcase2 is02 (fun a ha => by
        rw [h02]; fin_cases a <;> simp [is02] at ha ⊢) no4Clique_02
      omega

-- Now build G120 on Fin 2 × (Fin 12 × Fin 5)!
private def G120 : SimpleGraph (Fin 2 × (Fin 12 × Fin 5)) where
  Adj u v := (u.1 ≠ v.1 ∧ u.2.1 = v.2.1) ∨ (u.1 = v.1 ∧ G60.Adj u.2 v.2)
  symm := ⟨fun u v h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 rfl
    · exact G60.loopless.irrefl u.2 h2⟩

private lemma G120_tf : G120.CliqueFree 3 := by
  intro t ht
  rw [isNClique_iff] at ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp ht.2
  have h1 := ht.1 (by simp) (by simp) hab
  have h2 := ht.1 (by simp) (by simp) hac
  have h3 := ht.1 (by simp) (by simp) hbc
  rcases h1 with ⟨h1a, h1r⟩ | ⟨h1a, h1g⟩ <;>
    rcases h2 with ⟨h2a, h2r⟩ | ⟨h2a, h2g⟩ <;>
    rcases h3 with ⟨h3a, h3r⟩ | ⟨h3a, h3g⟩
  · omega
  · change shift60 (b.2.1 - c.2.1) (b.2.2 - c.2.2) = true at h3g
    rw [← h1r, h2r, sub_self, shift60_r0] at h3g; cases h3g
  · change shift60 (a.2.1 - c.2.1) (a.2.2 - c.2.2) = true at h2g
    rw [h1r, h3r, sub_self, shift60_r0] at h2g; cases h2g
  · omega
  · change shift60 (a.2.1 - b.2.1) (a.2.2 - b.2.2) = true at h1g
    rw [h2r, ← h3r, sub_self, shift60_r0] at h1g; cases h1g
  · omega
  · omega
  · have hne1 : a.2 ≠ b.2 := fun h => hab (Prod.ext h1a h)
    have hne2 : a.2 ≠ c.2 := fun h => hac (Prod.ext h2a h)
    have hne3 : b.2 ≠ c.2 := fun h => hbc (Prod.ext h3a h)
    exact G60_tf {a.2, b.2, c.2} (is3Clique_triple_iff.mpr ⟨h1g, h2g, h3g⟩)

private lemma G120_indep_le_21 (I : Finset (Fin 2 × (Fin 12 × Fin 5)))
    (hI : G120.IsIndepSet (I : Set (Fin 2 × (Fin 12 × Fin 5)))) : I.card ≤ 20 := by
  let I0 : Finset (Fin 12 × Fin 5) := (I.filter (fun u => u.1 = 0)).image Prod.snd
  let I1 : Finset (Fin 12 × Fin 5) := (I.filter (fun u => u.1 = 1)).image Prod.snd
  have hcard : I.card = I0.card + I1.card := by
    have hc0 : I0.card = (I.filter (fun u => u.1 = 0)).card :=
      card_image_of_injOn fun a ha b hb hab => Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
    have hc1 : I1.card = (I.filter (fun u => u.1 = 1)).card :=
      card_image_of_injOn fun a ha b hb hab => Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
    rw [hc0, hc1]
    have heq : I.filter (fun u => u.1 = 1) = I.filter (fun u => ¬ u.1 = 0) := by
      ext u; simp only [mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [heq, card_filter_add_card_filter_not]
  have hind0 : G60.IsIndepSet (I0 : Set (Fin 12 × Fin 5)) := by
    intro p hp q hq hpq hadj
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hq
    have hu0 := (mem_filter.mp hu).2
    have hv0 := (mem_filter.mp hv).2
    exact hI (mem_filter.mp hu).1 (mem_filter.mp hv).1 (fun h => hpq (congrArg Prod.snd h))
      (Or.inr ⟨hu0.trans hv0.symm, hadj⟩)
  have hind1 : G60.IsIndepSet (I1 : Set (Fin 12 × Fin 5)) := by
    intro p hp q hq hpq hadj
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hq
    have hu1 := (mem_filter.mp hu).2
    have hv1 := (mem_filter.mp hv).2
    exact hI (mem_filter.mp hu).1 (mem_filter.mp hv).1 (fun h => hpq (congrArg Prod.snd h))
      (Or.inr ⟨hu1.trans hv1.symm, hadj⟩)
  have hdisj : Disjoint (I0.image Prod.fst) (I1.image Prod.fst) := by
    rw [Finset.disjoint_left]
    intro r hr0 hr1
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr0
    obtain ⟨q, hq, hreq⟩ := mem_image.mp hr1
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hq
    have hu0 := (mem_filter.mp hu).2
    have hv1 := (mem_filter.mp hv).2
    exact hI (mem_filter.mp hu).1 (mem_filter.mp hv).1 (fun h => by rw [h] at hu0; omega)
      (Or.inl ⟨by omega, hreq.symm⟩)
  have hRsum : (I0.image Prod.fst).card + (I1.image Prod.fst).card ≤ 12 := by
    rw [← card_union_of_disjoint hdisj]
    have := card_le_univ (I0.image Prod.fst ∪ I1.image Prod.fst)
    simpa using this
  have h0 := indep65_excess I0 hind0
  have h1 := indep65_excess I1 hind1
  omega

private lemma H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  let sizes : Set ℕ :=
    {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}
  have hne : sizes.Nonempty := ⟨0, fun G _ => ⟨∅, by simp [isNIndepSet_iff]⟩⟩
  have hfin : sizes.Finite := by
    refine (Set.finite_Iic n).subset ?_
    intro k hk
    obtain ⟨s, hs⟩ := hk F hF
    simpa [hs.card_eq] using card_le_univ s
  exact (hne.csSup_mem hfin) F hF

private lemma H_le_of_witness {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.CliqueFree 3) (α : ℕ)
    (hα : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ α)
    {n : ℕ} (hn : n ≤ Fintype.card V) : Erdos151.H n ≤ α := by
  let e1 : Fin n ↪ Fin (Fintype.card V) := Fin.castLEEmb hn
  let e2 : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let emb : Fin n ↪ V := e1.trans e2.toEmbedding
  let F : SimpleGraph (Fin n) := G.comap emb
  have hF : F.CliqueFree 3 := by
    intro s hs
    apply hG (s.map emb)
    refine ⟨?_, by rw [card_map, hs.2]⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hs.1 ha hb (fun h => hxy (congrArg emb h))
  obtain ⟨s, hI⟩ := H_attained F hF
  have hi : G.IsIndepSet ((s.map emb : Finset V) : Set V) := by
    intro x hx y hy hne hab
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    exact hI.isIndepSet hu hv (fun h => hne (congrArg emb h)) hab
  simpa [hI.card_eq] using hα (s.map emb) hi

private lemma disj_union_witness {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G1 : SimpleGraph V) (h1 : G1.CliqueFree 3) (α1 : ℕ)
    (hα1 : ∀ I : Finset V, G1.IsIndepSet (I : Set V) → I.card ≤ α1)
    (G2 : SimpleGraph W) (h2 : G2.CliqueFree 3) (α2 : ℕ)
    (hα2 : ∀ I : Finset W, G2.IsIndepSet (I : Set W) → I.card ≤ α2) :
    ∃ G : SimpleGraph (V ⊕ W), G.CliqueFree 3 ∧
      ∀ I : Finset (V ⊕ W), G.IsIndepSet (I : Set (V ⊕ W)) → I.card ≤ α1 + α2 := by
  let G : SimpleGraph (V ⊕ W) := {
    Adj := fun u v => match u, v with
      | Sum.inl a, Sum.inl b => G1.Adj a b
      | Sum.inr a, Sum.inr b => G2.Adj a b
      | _, _ => False
    symm := ⟨fun u v h => match u, v, h with
      | Sum.inl _, Sum.inl _, h => h.symm
      | Sum.inr _, Sum.inr _, h => h.symm⟩
    loopless := ⟨fun u h => match u, h with
      | Sum.inl a, h => G1.loopless.irrefl a h
      | Sum.inr a, h => G2.loopless.irrefl a h⟩
  }
  refine ⟨G, ?_, ?_⟩
  · intro t ht
    rw [isNClique_iff] at ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp ht.2
    have h12 := ht.1 (by simp) (by simp) hab
    have h13 := ht.1 (by simp) (by simp) hac
    have h23 := ht.1 (by simp) (by simp) hbc
    exact match a, b, c, h12, h13, h23 with
      | Sum.inl a, Sum.inl b, Sum.inl c, h12, h13, h23 =>
          h1 {a, b, c} (is3Clique_triple_iff.mpr ⟨h12, h13, h23⟩)
      | Sum.inr a, Sum.inr b, Sum.inr c, h12, h13, h23 =>
          h2 {a, b, c} (is3Clique_triple_iff.mpr ⟨h12, h13, h23⟩)
  · intro I hI
    let I1 : Finset V := univ.filter (fun v => Sum.inl v ∈ I)
    let I2 : Finset W := univ.filter (fun w => Sum.inr w ∈ I)
    have hcard : I.card = I1.card + I2.card := by
      have hdisj : Disjoint (I1.map ⟨Sum.inl, Sum.inl_injective⟩) (I2.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := mem_map.mp hx1; obtain ⟨_, _, h⟩ := mem_map.mp hx2; cases h
      have hunion : I = I1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ I2.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x; cases x <;> simp [I1, I2]
      rw [hunion, card_union_of_disjoint hdisj, card_map, card_map]
    have hi1 : G1.IsIndepSet (I1 : Set V) := fun a ha b hb hab hadj =>
      hI (mem_filter.mp ha).2 (mem_filter.mp hb).2 (fun h => hab (Sum.inl.inj h)) hadj
    have hi2 : G2.IsIndepSet (I2 : Set W) := fun a ha b hb hab hadj =>
      hI (mem_filter.mp ha).2 (mem_filter.mp hb).2 (fun h => hab (Sum.inr.inj h)) hadj
    have := hα1 I1 hi1
    have := hα2 I2 hi2
    omega

private theorem R321_ge_121 {n : ℕ} (hH : Erdos151.H n = 21) : 121 ≤ n := by
  by_contra! hlt
  have hle : n ≤ 120 := by omega
  have hmono : Erdos151.H n ≤ Erdos151.H 120 := by
    apply csSup_le
    · exact ⟨0, fun G _ => ⟨∅, ⟨by simp [SimpleGraph.IsIndepSet], by simp⟩⟩⟩
    · intro k hk
      apply le_csSup
      · refine ⟨120, fun m hm => ?_⟩
        obtain ⟨I, hI⟩ := hm ⊥ (by simp)
        rw [← hI.card_eq]; exact le_trans (card_le_univ I) (by simp)
      · intro G tri
        let emb : Fin n ↪ Fin 120 := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hle⟩,
          fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩
        have tri' : (G.comap emb).CliqueFree 3 := fun s hs => tri (s.map emb) ⟨fun x hx y hy hxy => by
          obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
          obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
          exact hs.1 ha hb (fun h => hxy (congrArg emb h)), by rw [card_map, hs.2]⟩
        obtain ⟨s, hs⟩ := hk (G.comap emb) tri'
        refine ⟨s.map emb, ?_, by rw [card_map, hs.2]⟩
        intro x hx y hy hxy hAdj
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
        exact hs.1 ha hb (fun h => hxy (congrArg emb h)) hAdj
  have hle_a : Erdos151.H 120 ≤ 20 := by
    apply csSup_le
    · exact ⟨0, fun G _ => ⟨∅, ⟨by simp [SimpleGraph.IsIndepSet], by simp⟩⟩⟩
    · intro k hk
      let e : Fin 120 ≃ (Fin 2 × Fin 12 × Fin 5) :=
        (Fintype.equivFinOfCardEq (by simp)).symm
      let Gfin : SimpleGraph (Fin 120) := G120.comap e.toEmbedding
      have htf : Gfin.CliqueFree 3 := fun s hs => G120_tf (s.map e.toEmbedding) ⟨fun x hx y hy hxy => by
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
        exact hs.1 ha hb (fun h => hxy (congrArg e h)), by rw [card_map, hs.2]⟩
      obtain ⟨s, hs⟩ := hk Gfin htf
      have hind : G120.IsIndepSet ((s.map e.toEmbedding : Finset _) : Set _) := by
        intro x hx y hy hxy hAdj
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
        exact hs.1 ha hb (fun h => hxy (congrArg e h)) hAdj
      have hbd := G120_indep_le_21 (s.map e.toEmbedding) hind
      rw [card_map, hs.2] at hbd
      exact hbd
  omega

end R321Witness


namespace RamseyWeight151Even

open Finset SimpleGraph

private def slot (t n : ℕ) := t >>> (32 * n)
private def lb (t n : ℕ) := (slot t n / 65536) % 65536
private def mulA (t n : ℕ) := (slot t n / 256) % 256
private def mulB (t n : ℕ) := slot t n % 256

private def verify (k r t s u : ℕ) : Bool :=
  decide (0 < s) && decide (lb u 0 = 0) &&
  (List.range (r + k + 1)).all fun n =>
    decide (lb u n % 2 = 0) &&
    (decide (n < s) || decide (mulA u n = 0)) &&
    (List.range (k + 1)).all fun d =>
      decide (n ≤ d) || decide (r + d < n) ||
        decide (mulA u n * lb u n + mulB u n * (n * d) <
          mulA u n * (n * d + 2) + mulB u n * (2 * d * d + lb t (n - d - 1)))

private lemma verify_spec {k r t s u n : ℕ} (h : verify k r t s u = true)
    (hn : n < r + k + 1) :
    lb u n % 2 = 0 ∧
    (n < s ∨ mulA u n = 0) ∧
    ∀ d, d < k + 1 → d < n → n ≤ r + d →
      mulA u n * lb u n + mulB u n * (n * d) <
        mulA u n * (n * d + 2) + mulB u n * (2 * d * d + lb t (n - d - 1)) := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨heven, left⟩, right⟩ := h.2 n hn
  refine ⟨heven, left, fun d hd hd' hr => ?_⟩
  exact (right d hd).resolve_left (not_or.mpr ⟨not_le.mpr hd', not_lt.mpr hr⟩)

private lemma verified_bound {V : Type} (A : Finset V) (d : V → ℕ)
    (k r t s u n W : ℕ) (check : verify k r t s u = true)
    (hn : A.card = n) (hw : (∑ x ∈ A, d x) = W) (hWev : Even W)
    (hd : ∀ x ∈ A, d x < k + 1 ∧ d x < n ∧ n ≤ r + d x)
    (havg : (∑ x ∈ A, (2 * d x * d x + lb t (n - d x - 1))) ≤ n * W) :
    n < s ∧ lb u n ≤ W := by
  by_cases hp : n = 0
  · rw [hp]
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at check
    exact ⟨check.1.1, by rw [check.1.2]; exact Nat.zero_le _⟩
  have he : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := he
  have hi := hd x hx
  obtain ⟨heven, left, right⟩ := verify_spec check (show n < r + k + 1 by omega)
  have each (v : V) (hv : v ∈ A) :=
    right (d v) (hd v hv).1 (hd v hv).2.1 (hd v hv).2.2
  have hsum := Finset.sum_lt_sum_of_nonempty (show A.Nonempty from ⟨x, hx⟩) each
  rw [sum_add_distrib] at havg
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hw, hn] at hsum
  have hstrict : mulA u n * lb u n < mulA u n * (W + 2) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le n)
    linarith only [hsum, Nat.mul_le_mul_left (mulB u n) havg]
  have hlt2 : lb u n < W + 2 := lt_of_mul_lt_mul_left hstrict (Nat.zero_le _)
  obtain ⟨qW, hqW⟩ := hWev
  refine ⟨left.resolve_right ?_, by omega⟩
  intro ha
  simp [ha] at hstrict

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)

private def Avoid (k : ℕ) : Prop :=
  ∀ I ⊆ S, G.IsIndepSet (I : Set V) → I.card < k

private def deg (x : V) := (S.filter (G.Adj x)).card

private def total := ∑ x ∈ S, deg G S x

private def rest (x : V) := S.filter (fun y => y ≠ x ∧ ¬ G.Adj x y)

omit [DecidableEq V] in
private lemma deg_sum (x : V) :
    deg G S x = ∑ y ∈ S, if G.Adj x y then 1 else 0 := by
  simp only [deg, ← sum_filter, sum_const, smul_eq_mul, mul_one]

private lemma total_even : Even (total G S) := by
  classical
  have hcard : total G S = ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card := by
    simp only [total, deg_sum, card_filter, sum_product]
  rw [hcard]
  clear hcard
  suffices h : ∃ k, ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card = k + k from h
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨k, hk⟩ := ih
      let cross := s.filter (G.Adj a)
      have hsplit : ((insert a s ×ˢ insert a s).filter (fun p => G.Adj p.1 p.2)).card =
          ((s ×ˢ s).filter (fun p => G.Adj p.1 p.2)).card + cross.card + cross.card := by
        have h1 : (insert a s ×ˢ insert a s).filter (fun p => G.Adj p.1 p.2) =
            (s ×ˢ s).filter (fun p => G.Adj p.1 p.2) ∪
              (cross.image (fun b => (a, b)) ∪ cross.image (fun b => (b, a))) := by
          ext ⟨x, y⟩
          simp only [mem_filter, mem_product, mem_insert, mem_union, mem_image, cross, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨rfl | hx, rfl | hy⟩, hxy⟩
            · exact (G.loopless.irrefl _ hxy).elim
            · exact Or.inr (Or.inl ⟨y, ⟨hy, hxy⟩, rfl, rfl⟩)
            · exact Or.inr (Or.inr ⟨x, ⟨hx, hxy.symm⟩, rfl, rfl⟩)
            · exact Or.inl ⟨⟨hx, hy⟩, hxy⟩
          · rintro (⟨⟨hx, hy⟩, hxy⟩ | ⟨b, ⟨hb, hab⟩, rfl, rfl⟩ | ⟨b, ⟨hb, hab⟩, rfl, rfl⟩)
            · exact ⟨⟨Or.inr hx, Or.inr hy⟩, hxy⟩
            · exact ⟨⟨Or.inl rfl, Or.inr hb⟩, hab⟩
            · exact ⟨⟨Or.inr hb, Or.inl rfl⟩, hab.symm⟩
        have hd1 : Disjoint (cross.image (fun b => (a, b))) (cross.image (fun b => (b, a))) := by
          rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
          obtain ⟨b1, hb1, he1⟩ := mem_image.mp h1
          obtain ⟨b2, hb2, he2⟩ := mem_image.mp h2
          have : b2 = a := (Prod.mk.inj he2).1.trans (Prod.mk.inj he1).1.symm
          exact ha (this ▸ (mem_filter.mp hb2).1)
        have hd2 : Disjoint ((s ×ˢ s).filter (fun p => G.Adj p.1 p.2))
            (cross.image (fun b => (a, b)) ∪ cross.image (fun b => (b, a))) := by
          rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
          obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp h1).1
          rcases mem_union.mp h2 with h2 | h2
          · obtain ⟨b, _, he⟩ := mem_image.mp h2; exact ha ((Prod.mk.inj he).1 ▸ hx)
          · obtain ⟨b, _, he⟩ := mem_image.mp h2; exact ha ((Prod.mk.inj he).2 ▸ hy)
        rw [h1, card_union_of_disjoint hd2, card_union_of_disjoint hd1,
            card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
        omega
      refine ⟨k + cross.card, ?_⟩
      rw [hsplit, hk]; omega

omit [DecidableEq V] in
private lemma degree_lt {k : ℕ} (tri : G.CliqueFree 3) (avo : Avoid G S k) (x : V) :
    deg G S x < k := by
  apply avo _ (filter_subset _ _)
  exact (G.isIndepSet_neighborSet_of_triangleFree tri x).mono
    (fun _ h => (mem_filter.mp h).2)

private lemma rest_size (x : V) (hx : x ∈ S) :
    (rest G S x).card + deg G S x + 1 = S.card := by
  have h : rest G S x = (S.filter (fun y => ¬ G.Adj x y)).erase x := by
    ext y; simp [rest, and_left_comm]
  have hmem : x ∈ S.filter (fun y => ¬ G.Adj x y) := by simp [hx]
  have he := card_erase_add_one hmem
  have ht := card_filter_add_card_filter_not (s := S) (G.Adj x)
  rw [h, deg]; omega

private lemma rest_avoid {k : ℕ} (avo : Avoid G S (k + 1)) (x : V) (hx : x ∈ S) :
    Avoid G (rest G S x) k := by
  intro I hI hi
  have hmem (y : V) (hy : y ∈ I) : y ∈ S ∧ y ≠ x ∧ ¬ G.Adj x y := mem_filter.mp (hI hy)
  have hxI : x ∉ I := fun h => (hmem x h).2.1 rfl
  have hind : G.IsIndepSet ((insert x I : Finset V) : Set V) := by
    intro y hy z hz hne
    rcases mem_insert.mp hy with hyx | hyi <;> rcases mem_insert.mp hz with hzx | hzi
    · exact (hne (hyx.trans hzx.symm)).elim
    · rw [hyx]; exact (hmem _ hzi).2.2
    · rw [hzx]; exact fun h => (hmem _ hyi).2.2 h.symm
    · exact hi hyi hzi hne
  have h := avo (insert x I) (insert_subset hx (fun _ hy => (hmem _ hy).1)) hind
  rw [card_insert_of_notMem hxI] at h; omega

private lemma rest_total (tri : G.CliqueFree 3) (x : V) :
    total G (rest G S x) +
      2 * (∑ y ∈ S, if G.Adj x y then deg G S y else 0) = total G S := by
  let b := fun y z => if G.Adj y z then (1 : ℕ) else 0
  let p := fun y => y ≠ x ∧ ¬ G.Adj x y
  have bsym (z y : V) : b z y = b y z := by simp only [b, G.adj_comm z y]
  have point (y z : V) :
      (if p y then (if p z then b y z else 0) else 0) +
      (if G.Adj x y then b y z else 0) + (if G.Adj x z then b z y else 0) = b y z := by
    rw [bsym z y]
    by_cases h : G.Adj y z
    · have hind : ¬ (G.Adj x y ∧ G.Adj x z) := fun h' =>
        (G.isIndepSet_neighborSet_of_triangleFree tri x) h'.1 h'.2 h.ne h
      by_cases hxy : G.Adj x y
      · have hxz : ¬ G.Adj x z := fun hz => hind ⟨hxy, hz⟩
        simp [p, hxy, hxz]
      by_cases hxz : G.Adj x z
      · simp [p, hxy, hxz]
      have hx : y ≠ x := fun hy => hxz (hy ▸ h)
      have hx' : z ≠ x := fun hz => hxy (hz ▸ h.symm)
      simp [p, hx, hx', hxy, hxz]
    simp [b, h]
  have summed := sum_congr (s₁ := S) rfl fun y _ => sum_congr (s₁ := S) rfl fun z _ => point y z
  have swap : (∑ y ∈ S, ∑ z ∈ S, if G.Adj x z then b z y else 0) =
      (∑ y ∈ S, ∑ z ∈ S, if G.Adj x y then b y z else 0) := sum_comm
  simp only [sum_add_distrib, swap, sum_ite_irrel, sum_const_zero, add_assoc, ← two_mul] at summed
  simp only [total, rest, deg_sum, sum_filter]
  exact summed

private lemma sum_rest_total (tri : G.CliqueFree 3) :
    (∑ x ∈ S, (2 * deg G S x * deg G S x + total G (rest G S x))) = S.card * total G S := by
  have hs := sum_congr (s₁ := S) rfl fun x _ => rest_total G S tri x
  have hz : (∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then deg G S y else 0) =
      ∑ y ∈ S, deg G S y * deg G S y := by
    have hcond (x y : V) : (if G.Adj x y then deg G S y else 0) =
        (if G.Adj y x then 1 else 0) * deg G S y := by
      by_cases h : G.Adj x y <;> simp [G.adj_comm y x, h]
    rw [sum_comm]
    simp only [hcond, ← sum_mul, ← deg_sum]
  simp only [sum_add_distrib, ← mul_sum, hz, sum_const, smul_eq_mul] at hs
  rw [sum_add_distrib, add_comm]
  simp only [mul_assoc, ← mul_sum]
  exact hs

private def Valid (k r t : ℕ) : Prop :=
  ∀ S : Finset V, Avoid G S k → S.card < r ∧ lb t S.card ≤ total G S

private lemma base_case : Valid G 1 1 256 := by
  intro S h
  have he : S = ∅ := by
    by_contra hc
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hc
    have h0 := h {x} (singleton_subset_iff.mpr hx) (by
      intro y hy z hz ne
      simp only [SetLike.mem_coe, mem_singleton] at hy hz
      exact (ne (hy.trans hz.symm)).elim)
    simp at h0
  subst S
  exact ⟨by simp, by rw [card_empty]; exact Nat.zero_le _⟩

private lemma cert_next {k r t s u : ℕ} (tri : G.CliqueFree 3)
    (prev : Valid G k r t) (check : verify k r t s u = true) : Valid G (k + 1) s u := by
  intro S avo
  have ih (x : V) (hx : x ∈ S) := prev _ (rest_avoid G S avo x hx)
  refine verified_bound S (deg G S) k r t s u S.card (total G S) check rfl rfl (total_even G S) ?_ ?_
  · intro x hx
    have hs := rest_size G S x hx
    have hr := (ih x hx).1
    exact ⟨degree_lt G S tri avo x, by omega, by omega⟩
  · rw [← sum_rest_total G S tri]
    apply sum_le_sum
    intro x hx
    apply Nat.add_le_add_left
    rw [show S.card - deg G S x - 1 = (rest G S x).card by
      have hs := rest_size G S x hx; omega]
    exact (ih x hx).2

private def tab1 : ℕ := 256
private def tab2 : ℕ := 0x201000000010000000100
private def tab3 : ℕ := 0xa01000004010000020101000001000000010000000100
private def tab4 : ℕ := 0x100140102000c010100060101000401010002010100000100000001000000010000000100
private def tab5 : ℕ := 0x34010000280102001e020300140101000e0101000801010006010100040101000201010000010000000100000001000000010000000100
private def tab6 : ℕ := 0x1005a0102004c0102003e02030032030400260101001e02030016010100100101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100
private def tab7 : ℕ := 0x1000000010084020300720203006202030054030400460405003a02030030020300280506001e01010018010100120101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100
private def tab8 : ℕ := 0x10000000100c2090e00ac0203009a0203008802030078030400680304005a02030050090b00440304003a0405003001010028040500200101001a010100140101000e0101000c0101000a0101000801010006010100040101000201010000010000000100000001000000010000000100000001000000010000000100
private def tab9 : ℕ := 0x100000001011802030100020300ea030400d6070a00c0020300ae0304009c0304008c0304007e02030072030400640304005a1013004e050600420101003a0506003207080028010100220101001c01010016010100100101000e0101000c0101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100000001000000010000000100
private def tab10 : ℕ := 0x100000001018c010201740203015a050701401d240128070a0110030400fc040500e8080b00d4030400c4070900b4050700a403040096060700880304007c0405006e04050062080900560405004c030400440506003a010100320506002a010100240101001e0101001801010012010100100101000e0101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab11 : ℕ := 0x100000001000000010208010201ec050701ce030401b20b0e01980507017e0304016603040150070901380304012403040112030400fe030400ec030400dc040500cc040500bc030400ae040500a0171a009004050082040500760607006a05060060040500560506004c010100440708003c0a0b00320101002c01010026010100200101001a0101001401010012010100100101000e0101000c0101000a0101000801010006010100040101000201010000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab12 : ℕ := 0x10000000100000001000000010288080b0268080b02480304022c222d0210050701f4030401d8040501be030401a6030401920d11017a040501640304014e0304013c0304012a0709011603040104030400f4040500e4040500d4060700c2040500b4080900a4040500980506008a04050080070800740506006a0708005e010100560506004e070800440101003c060700340101002e01010028010100220101001c010100160101001401010012010100100101000e0101000c0101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab13 : ℕ := 0x1000000010000000100000001032c0304030a030402e8030402c8070902a80304028a080b026c030402540507023a0a0d021c03040204040501ea040501d2080b01bc030401a812170192161b017a0405016604050154040501400405012e0405011c0506010a090a00f8050600e8060700d6040500c8050600ba060700ac040500a0050600940506008a0809007e0c0d00720506006804050060070800560101004e0a0b00460c0d003c01010036010100300101002a010100240101001e01010018010100160101001401010012010100100101000e0101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab14 : ℕ := 0x100000001000000010000000103f8030403d4030403b00304038c0304036e05070350080b03300709030c030402f01a2302d2070902b2030402980b0e027c03040264080b024c0709023204050218050601fe040501e6030401d2040501bc050601a6040501920405017e0607016a0607015606070142050601300607011e0b0c010c050600fc050600ec050600de070800d0060700c2050600b6050600aa0506009e060700920a0b00860708007c05060072060700680101006007080058090a004e010100460708003e01010038010100320101002c01010026010100200101001a01010018010100160101001401010012010100100101000e0101000c0101000a0101000801010006010100040101000201010000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab15 : ℕ := 0x10000000100000001000000010000000104d6020304b0030404880405045e0304043e080b041a030403f6040503d2040503b20304039204050372030403560304033a0304031c040502fe040502e0040502c42e3702a60405028c030402740405025c040502420405022a04050214040501fe0b0d01e6040501d0050601ba050601a4050601900506017c05060168060701540506014407080132060701220607011205060102050600f4060700e6050600da070800cc060700c0070800b2060700a60809009a0607009007080086090a007a010100720607006a08090060010100580c0d00500f100046010100400101003a010100340101002e01010028010100220101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab16 : ℕ := 0x10000000100000001000000010000000105dc010205b203040588040505600b0f053a0a0d05140a0d04ee070904ca080b04a80304048603040464040504420709041e040503fc040503dc0b0e03ba040503980405037a0405035e070903420405032604050308040502ee090b02d42a3502ba040502a0050602860506026c040502540506023c050602240708020c050601f6050601e0050601ca060701b6090a01a2050601900708017c0506016a0506015a080901480708013806070128060701180405010c060700fe090a00f0060700e2090a00d4070800c6060700ba060700b0090a00a40708009a1011008e060700840506007c080900720101006a090a00620c0d005801010050090a0048010100420101003c01010036010100300101002a010100240101001e0101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab17 : ℕ := 0x1000000010000000100000001000000010000000106ee020306c40304069c171f06720304064a03040622030405fa070905d2040505a804050582252e055c070905360405050e040504e8050604c4040504a20405048204050462040504420405042005060400040503e2040503c4040503a60405038a090b036c0506034e0506033206070316050602fc1d2302e0050602c6060702ac070802920506027a060702600506024a080902320506021c05060208050601f4070801de070801ca060701b8060701a60f1101920607018006070170090a015e0708014e05060140060701320708012206070114080901060c0d00f6090a00e8070800dc060700d0070800c4070800ba0a0b00ae0e0f00a2090a0098070800900b0c00840101007c070800740a0b006a010100620f10005a111200500101004a010100440101003e01010038010100320101002c01010026010100200101001e0101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a0101000801010006010100040101000201010000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab18 : ℕ := 0x10000000100000001000000010000000100000001000000010814070907e4040507b6171e07880405075c04050730040507040d1006d6040506aa0405068004050658040506320709060c040505e8040505c41318059e090b057813180552040505300405050e040504ec040504ca040504aa0405048805060466050604460506042605060406040503ea131703cc3e4903ac0506038e05060372050603560607033a0506032013160302050602ea050602d0060702b8060702a005060288050602740708025c07080246070802300506021c05060208060701f40a0b01e0080901cc050601ba070801a806070196050601860506017807080168090a01581619014807080138080901280809011a0c0d010c080900fe070800f2080900e4050600da080900ce080900c20c0d00b6080900ac070800a4151600960101008e070800860a0b007c010100740c0d006c0e0f00620101005a0a0b00520101004c01010046010100400101003a010100340101002e0101002801010022010100200101001e0101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab19 : ℕ := 0x1000000010000000100000001000000010000000100000001095c0405092a191f08f80b0e08c8070908980304086c07090840040508160a0d07ec070907c2070907960405076c1115074004050714040506ee040506c6040506a004050678040506520405062e11150608090b05e20e1105ba0405059604050574242b05500506052c0405050c050604ea050604c8060704a606070486343f046605060446050604280607040a0b0d03ec070803ca040503b0050603940607037a1114035e050603440607032a050603140b0d02fa060702e20d0f02ca0d0f02b00506029c07080286070802700708025a070802440708022e0607021c07080208070801f4060701e2060701d20b0d01c2070801b0060701a0090a018e0708017e0a0b016c0809015c0708014c0708013e080901300b0c0122080901140a0b0106060700fc090a00ee080900e2080900d60a0b00cc0d0e00c2151700b6141500aa080900a208090098090a008e01010086090a007e0c0d00740101006c111200641415005a010100540101004e01010048010100420101003c01010036010100300101002a0101002401010022010100200101001e0101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab20 : ℕ := 0x10000000100000001000000010000000100000001000000010ae801020ab807090a8807090a5604050a24070909f4394709c20d1009900d1009602530093204050906404f08da171d08ac040508800f1308540405082a04050800090b07d4040507aa0506077c04050754090b072c040507060e1106dc050606b404050690090b066a050606440506061e050605f8050605d4050605b00506058e0b0d056a050605480506052806070506060704e4080904c0050604a205060484050604660506044a0d0f042a0506040e060703f2060703d8050603be070803a2060703880607036e070803520809033a050603240708030c070802f4070802dc070802c4070802ac070802980d0f02820708026e171a02580607024405060232050602220708020e070801fc060701ea080901d8070801c6080901b40b0c01a2080901920b0c0182191c01720809016207080154080901460a0b01380f10012a0708011e0b0c0110090a01040a0b00f6070800ec070800e20a0b00d60e0f00ca121300be070800b60c0d00ac0d0e00a001010098080900900b0c00860101007e0e0f00761112006c010100640b0c005c01010056010100500101004a010100440101003e01010038010100320101002c010100260101002401010022010100200101001e0101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a0101000801010006010100040101000201010000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab21 : ℕ := 0x1000000010000000100000001000000010000000100000001000000010c8001020c4c04050c1a0b0e0be604050bb41b220b7e04050b4c04050b1a04050ae804050ab804050a8804050a5604050a26090b09f4050609c20405099404050968090b093c1115090e050608e0050608b20405088a0d1008600e1108340506080a050607e0050607b60b0d078c050607640506073c05060716050606ee050606c8050606a41317067e05060658050606340607060e171a05e8050605c8050605a605060584050605660b0d05440708052205060504060704e4050604c8050604ac0607048e07080470060704540607043607080418060703fe060703e4050603cc070803b2070803960607037e080903640809034a080903320607031c07080304060702ee070802d6070802c0070802ac0607029a0b0d0286070802720708025e0708024a07080238090a0224080902120a0b01fe090a01ea070801da070801ca0c0d01b8090a01a80b0c0198090a01880809017a090a016a0809015c090a014e08090142323501340b0c01260d0e01180708010c06070102090a00f60a0b00ea0c0d00de101100d4090a00ca0b0c00c0191a00b4090a00aa080900a20b0c0098010100900b0c00880e0f007e010100761415006e161700640101005e01010058010100520101004c01010046010100400101003a010100340101002e01010028010100260101002401010022010100200101001e0101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab22 : ℕ := 0x100000001000000010000000100000001000000010000000100000001000000010e2a04050df204050dba04050d8204050d4c0d100d1205060cda05060ca404050c721b220c3e04050c0c04050bda2b340ba60e110b720e110b3e04050b1004050ae2090b0ab005060a8005060a5005060a22050609f2050609c4050609960506096a1317093c05060912050608e6060708ba05060890050608680506083e05060814060707ec0b0d07c206070798060707700f11074a0506072606070700060706dc050606ba0b0d0694060706700708064c0506062a06070608050605e8050605ca060705aa0607058a1417056a171b054a0708052806070508050604ec060704d0131604b40b0d04980607047c0708045e07080444070804280809040c080903f0070803d6060703be070803a40607038c07080374090a035a070803440708032e0607031a06070304060702f0080902da080902c4070802b00708029c0809028607080274090a025e0809024a0b0c02360708022608090214090a0200070801f0080901e00d0e01ce090a01be080901ae090a019e08090190090a018007080174090a01660c0d0158101101480b0c013a0809012e070801240a0b0116090a010a0a0b00fe0a0b00f40d0e00ea1f2100de0a0b00d4171800c80d0e00be0a0b00b40b0c00aa010100a2090a009a0d0e00900101008811120080131400760101006e0c0d0066010100600101005a010100540101004e01010048010100420101003c01010036010100300101002a01010028010100260101002401010022010100200101001e0101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private theorem row2 : verify 1 1 tab1 3 tab2 = true := by decide +kernel
private theorem row3 : verify 2 3 tab2 6 tab3 = true := by decide +kernel
private theorem row4 : verify 3 6 tab3 9 tab4 = true := by decide +kernel
private theorem row5 : verify 4 9 tab4 14 tab5 = true := by decide +kernel
private theorem row6 : verify 5 14 tab5 19 tab6 = true := by decide +kernel
private theorem row7 : verify 6 19 tab6 24 tab7 = true := by decide +kernel
private theorem row8 : verify 7 24 tab7 30 tab8 = true := by decide +kernel
private theorem row9 : verify 8 30 tab8 37 tab9 = true := by decide +kernel
private theorem row10 : verify 9 37 tab9 45 tab10 = true := by decide +kernel
private theorem row11 : verify 10 45 tab10 53 tab11 = true := by decide +kernel
private theorem row12 : verify 11 53 tab11 61 tab12 = true := by decide +kernel
private theorem row13 : verify 12 61 tab12 70 tab13 = true := by decide +kernel
private theorem row14 : verify 13 70 tab13 80 tab14 = true := by decide +kernel
private theorem row15 : verify 14 80 tab14 90 tab15 = true := by decide +kernel
private theorem row16 : verify 15 90 tab15 101 tab16 = true := by decide +kernel
private theorem row17 : verify 16 101 tab16 112 tab17 = true := by decide +kernel
private theorem row18 : verify 17 112 tab17 123 tab18 = true := by decide +kernel
private theorem row19 : verify 18 123 tab18 135 tab19 = true := by decide +kernel
private theorem row20 : verify 19 135 tab19 148 tab20 = true := by decide +kernel
private theorem row21 : verify 20 148 tab20 161 tab21 = true := by decide +kernel
private theorem row22 : verify 21 161 tab21 174 tab22 = true := by decide +kernel

private lemma valid_ge {k r t n : ℕ}
    (hv : ∀ G : SimpleGraph (Fin n), [DecidableRel G.Adj] → G.CliqueFree 3 → Valid G k r t)
    (hn : r ≤ n) : k ≤ Erdos151.H n := by
  apply le_csSup
  · refine ⟨n, ?_⟩
    intro m hm
    obtain ⟨I, hI⟩ := hm ⊥ (by simp)
    rw [← hI.card_eq]; exact le_trans (card_le_univ I) (by simp)
  · intro G tri
    classical
    by_contra h
    have havo : Avoid G univ k := fun I _ hi => by
      by_contra! hc
      obtain ⟨J, hj, hcard⟩ := exists_subset_card_eq hc
      exact h ⟨J, hi.mono (by simpa using hj), hcard⟩
    have hlt := (hv G tri univ havo).1
    simp at hlt; omega

private lemma terminal22 (tri : G.CliqueFree 3) : Valid G 22 174 tab22 :=
  cert_next G tri (cert_next G tri (cert_next G tri (cert_next G tri (cert_next G tri
  (cert_next G tri (cert_next G tri (cert_next G tri (cert_next G tri (cert_next G tri
  (cert_next G tri (cert_next G tri (cert_next G tri (cert_next G tri (cert_next G tri
  (cert_next G tri (cert_next G tri (cert_next G tri (cert_next G tri (cert_next G tri
  (cert_next G tri (base_case G) row2) row3) row4) row5) row6) row7) row8) row9) row10)
  row11) row12) row13) row14) row15) row16) row17) row18) row19) row20) row21) row22

private theorem threshold22 {n : ℕ} (hn : 174 ≤ n) : 22 ≤ Erdos151.H n :=
  valid_ge (fun G _ tri => terminal22 G tri) hn

end RamseyWeight151Even


namespace LocalTriangleUniv

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ}

private def Free (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)

private def Fits (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (x : Fin n) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, G.Adj x a → G.Adj x b → ¬ G.Adj a b

private def Assign (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (x y : Fin n) : Prop :=
  Fits G (T.erase y) x

private def FirstCharge (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x y : Fin n) : Prop :=
  G.Adj x y ∧ Assign G S x y ∧
    ∀ a ∈ S.erase y, ∀ b ∈ S.erase y, G.Adj x a → G.Adj x b →
      ¬ G.Adj y a → ¬ G.Adj y b → a = b

private def SecondCharge (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x y : Fin n) : Prop :=
  FirstCharge G S x y ∧ ∀ z ∈ S.erase y, G.Adj x z → G.Adj y z

variable {G : SimpleGraph (Fin n)} {T S : Finset (Fin n)} {x y z : Fin n}

private lemma transpose_count {α β : Type} (A : Finset α) (B : Finset β) (R : α → β → Prop) :
    (∑ a ∈ A, (B.filter (R a)).card) = ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

private lemma transpose_edges (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    (∑ x ∈ A, (B.filter (G.Adj x)).card) = ∑ y ∈ B, (A.filter (G.Adj y)).card := by
  refine (transpose_count A B G.Adj).trans ?_
  exact Finset.sum_congr rfl fun y _ =>
    congrArg Finset.card (Finset.filter_congr fun x _ => G.adj_comm x y)

private lemma free_insert (h : Free G T) (hf : Fits G T x) : Free G (insert x T) := by
  intro a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩
  rcases mem_insert.mp ha0 with rfl | ha
  · exact hf b ((mem_insert.mp hb0).resolve_left hab.ne.symm)
      c ((mem_insert.mp hc0).resolve_left hac.ne.symm) hab hac hbc
  rcases mem_insert.mp hb0 with rfl | hb
  · exact hf a ha c ((mem_insert.mp hc0).resolve_left hbc.ne.symm) hab.symm hbc hac
  rcases mem_insert.mp hc0 with rfl | hc
  · exact hf a ha b hb hac.symm hbc.symm hab
  exact h a ha b hb c hc ⟨hab, hac, hbc⟩

private lemma free_neighbors (h4 : G.CliqueFree 4) (v : Fin n) :
    Free G (univ.filter (G.Adj v)) := by
  intro a ha b hb c hc htri
  have ht : G.IsNClique 3 {a, b, c} := is3Clique_triple_iff.mpr htri
  have hall : ∀ z ∈ ({a, b, c} : Finset (Fin n)), G.Adj v z := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (mem_filter.mp ha).2
    · exact (mem_filter.mp hb).2
    · exact (mem_filter.mp hc).2
  exact (ht.insert hall).not_cliqueFree h4

private lemma free_union {K A : Finset (Fin n)} (hk : Free G K) (ha : Free G A)
    (hka : ∀ x ∈ K, Fits G A x) (hak : ∀ x ∈ A, Fits G K x) :
    Free G (K ∪ A) := by
  intro a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩
  rcases mem_union.mp ha0 with ha0 | ha0 <;>
    rcases mem_union.mp hb0 with hb0 | hb0 <;>
    rcases mem_union.mp hc0 with hc0 | hc0
  · exact hk a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩
  · exact hak c hc0 a ha0 b hb0 hac.symm hbc.symm hab
  · exact hak b hb0 a ha0 c hc0 hab.symm hbc hac
  · exact hka a ha0 b hb0 c hc0 hab hac hbc
  · exact hak a ha0 b hb0 c hc0 hab hac hbc
  · exact hka b hb0 a ha0 c hc0 hab.symm hbc hac
  · exact hka c hc0 a ha0 b hb0 hac.symm hbc.symm hab
  · exact ha a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩

private lemma hit {T : Finset (Fin n)} (hf : Free G T)
    (hc : ∀ a b, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) :
    cliqueTransversalNumber G ≤ n - T.card := by
  have ht : G.IsCliqueTransversal Tᶜ := by
    intro K hK
    obtain ⟨hm, hk⟩ := hK
    by_contra hn
    have sub : K ⊆ T := fun x hx => by
      by_contra he; exact hn ⟨x, hx, mem_compl.mpr he⟩
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hk
    have ab : G.Adj a b := hm.prop ha hb hab
    obtain ⟨z, hza, hzb⟩ := hc a b ab
    have hcl : G.IsClique (↑(insert z K) : Set (Fin n)) := by
      rw [coe_insert]
      apply IsClique.insert hm.prop
      intro x hx _
      by_cases hax : a = x
      · exact hax ▸ hza
      by_cases hbx : b = x
      · exact hbx ▸ hzb
      exact (hf a (sub ha) b (sub hb) x (sub hx)
        ⟨ab, hm.prop ha hx hax, hm.prop hb hx hbx⟩).elim
    have hz : z ∈ K := hm.le_of_ge hcl (subset_insert z K) (mem_insert_self z K)
    exact hf z (sub hz) a (sub ha) b (sub hb) ⟨hza, hzb, ab⟩
  refine Nat.sInf_le ⟨Tᶜ, ht, ?_⟩
  simp [card_compl]

-- Part A: Universal `4 * n ≤ h^2 + h + 2` (generalizing `@Brian-Otten`'s `induced_charge_bound`)
private lemma neighbor_edge (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card) (hx : x ∉ T) :
    ∃ a ∈ T, ∃ b ∈ T, G.Adj x a ∧ G.Adj x b ∧ G.Adj a b := by
  by_contra hn
  have hf : Fits G T x := fun a ha b hb hxa hxb hab => hn ⟨a, ha, b, hb, hxa, hxb, hab⟩
  have hc := hm _ (free_insert h hf)
  rw [card_insert_of_notMem hx] at hc
  exact Nat.not_succ_le_self _ hc

private lemma adj_of_assign (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card)
    (hx : x ∉ T) (hxy : Assign G T x y) : G.Adj x y := by
  obtain ⟨a, ha, b, hb, hxa, hxb, hab⟩ := neighbor_edge h hm hx
  by_contra hn
  exact hxy a (mem_erase.mpr ⟨fun e => hn (e ▸ hxa), ha⟩)
    b (mem_erase.mpr ⟨fun e => hn (e ▸ hxb), hb⟩) hxa hxb hab

private lemma assign_of_two (h2 : (T.filter (G.Adj x)).card ≤ 2) :
    T.filter (G.Adj x) ⊆ T.filter (Assign G T x) := by
  intro y hy
  refine mem_filter.mpr ⟨(mem_filter.mp hy).1, ?_⟩
  intro a ha b hb hxa hxb hab
  obtain ⟨hay, haT⟩ := mem_erase.mp ha
  obtain ⟨hby, hbT⟩ := mem_erase.mp hb
  exact (Nat.not_lt.mpr h2) (two_lt_card_iff.mpr
    ⟨y, a, b, hy, mem_filter.mpr ⟨haT, hxa⟩, mem_filter.mpr ⟨hbT, hxb⟩,
      hay.symm, hby.symm, hab.ne⟩)

private lemma assign_of_nonedge {p q : Fin n} (hpq : ¬ G.Adj p q)
    (hc : ∀ z ∈ T, G.Adj x z → z = y ∨ z = p ∨ z = q) : Assign G T x y := by
  intro a ha b hb hxa hxb hab
  obtain ⟨hay, haT⟩ := mem_erase.mp ha
  obtain ⟨hby, hbT⟩ := mem_erase.mp hb
  have ha' := (hc a haT hxa).resolve_left hay
  have hb' := (hc b hbT hxb).resolve_left hby
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact hab.ne rfl
  · exact hpq hab
  · exact hpq hab.symm
  · exact hab.ne rfl

private lemma assign_of_three (h : Free G T) (h3 : (T.filter (G.Adj x)).card = 3) :
    0 < (T.filter (Assign G T x)).card := by
  obtain ⟨a, b, c, _, _, _, he⟩ := card_eq_three.mp h3
  have hsub : ({a, b, c} : Finset (Fin n)) ⊆ T := he ▸ filter_subset (G.Adj x) T
  have ha := hsub (show a ∈ ({a, b, c} : Finset (Fin n)) by simp)
  have hb := hsub (show b ∈ ({a, b, c} : Finset (Fin n)) by simp)
  have hc := hsub (show c ∈ ({a, b, c} : Finset (Fin n)) by simp)
  have hs : ∀ z ∈ T, G.Adj x z → z = a ∨ z = b ∨ z = c := by
    intro z hz hxz
    have hmem : z ∈ T.filter (G.Adj x) := mem_filter.mpr ⟨hz, hxz⟩
    simpa only [he, mem_insert, mem_singleton] using hmem
  apply card_pos.mpr
  by_cases hbc : G.Adj b c
  · by_cases hac : G.Adj a c
    · have hab : ¬ G.Adj a b := fun e => h a ha b hb c hc ⟨e, hac, hbc⟩
      refine ⟨c, mem_filter.mpr ⟨hc, assign_of_nonedge hab ?_⟩⟩
      exact fun z hz hxz => or_comm.mp (or_assoc.mpr (hs z hz hxz))
    · refine ⟨b, mem_filter.mpr ⟨hb, assign_of_nonedge hac ?_⟩⟩
      exact fun z hz hxz => or_left_comm.mp (hs z hz hxz)
  · exact ⟨a, mem_filter.mpr ⟨ha, assign_of_nonedge hbc hs⟩⟩

private lemma four_le (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card) (hx : x ∉ T) :
    4 ≤ (T.filter (G.Adj x)).card + (T.filter (Assign G T x)).card := by
  obtain ⟨a, ha, b, hb, hxa, hxb, hab⟩ := neighbor_edge h hm hx
  have h2 : 1 < (T.filter (G.Adj x)).card :=
    one_lt_card.mpr ⟨a, mem_filter.mpr ⟨ha, hxa⟩, b, mem_filter.mpr ⟨hb, hxb⟩, hab.ne⟩
  by_cases hsmall : (T.filter (G.Adj x)).card ≤ 2
  · have := card_le_card (assign_of_two hsmall); omega
  by_cases hthree : (T.filter (G.Adj x)).card = 3
  · have := assign_of_three h hthree; omega
  omega

private lemma adj_of_same_assign (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card)
    (hy : y ∈ T) (hx : x ∉ T) (hz : z ∉ T)
    (hxy : Assign G T x y) (hzy : Assign G T z y) (hxz : x ≠ z) :
    G.Adj x z := by
  by_contra hn
  have he : Free G (T.erase y) := fun a ha b hb c hc =>
    h a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)
  have hfit : Fits G (insert z (T.erase y)) x := by
    intro a ha b hb hxa hxb
    have hne {u : Fin n} (hu : G.Adj x u) : u ≠ z := fun e => hn (e ▸ hu)
    exact hxy a ((mem_insert.mp ha).resolve_left (hne hxa))
      b ((mem_insert.mp hb).resolve_left (hne hxb)) hxa hxb
  have hle := hm _ (free_insert (free_insert (x := z) he hzy) hfit)
  have hz' : z ∉ T.erase y := fun hz' => hz (mem_of_mem_erase hz')
  have hx' : x ∉ insert z (T.erase y) := fun hx' =>
    hx (mem_of_mem_erase ((mem_insert.mp hx').resolve_left hxz))
  rw [card_insert_of_notMem hx', card_insert_of_notMem hz', card_erase_of_mem hy] at hle
  omega

private lemma assigned_edge (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card)
    (hx : x ∉ T) (hxy : Assign G T x y) :
    ∃ z ∈ T.filter (G.Adj y), G.Adj x z := by
  by_contra hn
  have hf : Fits G T x := by
    intro a ha b hb hxa hxb hab
    by_cases hay : a = y
    · subst a; exact hn ⟨b, mem_filter.mpr ⟨hb, hab⟩, hxb⟩
    by_cases hby : b = y
    · subst b; exact hn ⟨a, mem_filter.mpr ⟨ha, hab.symm⟩, hxa⟩
    exact hxy a (mem_erase.mpr ⟨hay, ha⟩) b (mem_erase.mpr ⟨hby, hb⟩) hxa hxb hab
  have hle := hm _ (free_insert h hf)
  rw [card_insert_of_notMem hx] at hle
  omega

private lemma assigned_card_le_deg (h4 : G.CliqueFree 4) (h : Free G T)
    (hm : ∀ S, Free G S → S.card ≤ T.card) (hy : y ∈ T) :
    ((univ \ T).filter (fun x => Assign G T x y)).card ≤ (T.filter (G.Adj y)).card := by
  let A := (univ \ T).filter (fun x => Assign G T x y)
  have outside {u : Fin n} (hu : u ∈ A) : u ∉ T := (mem_sdiff.mp (mem_filter.mp hu).1).2
  have assigned {u : Fin n} (hu : u ∈ A) : Assign G T u y := (mem_filter.mp hu).2
  have neighbor {u : Fin n} (hu : u ∈ A) : u ∈ univ.filter (G.Adj y) :=
    mem_filter.mpr ⟨mem_univ _, (adj_of_assign h hm (outside hu) (assigned hu)).symm⟩
  have hex : ∀ u ∈ A, ∃ z ∈ T.filter (G.Adj y), G.Adj u z :=
    fun _ hu => assigned_edge h hm (outside hu) (assigned hu)
  let _ : Nonempty (Fin n) := ⟨y⟩
  choose! f hf huf using hex
  change A.card ≤ (T.filter (G.Adj y)).card
  refine Finset.card_le_card_of_injOn f (fun u hu => hf u hu) ?_
  intro u hu v hv heq
  by_contra hne
  have huv := adj_of_same_assign h hm hy (outside hu) (outside hv)
    (assigned hu) (assigned hv) hne
  have hz : f u ∈ univ.filter (G.Adj y) :=
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (hf u hu)).2⟩
  have hvz : G.Adj v (f u) := by rw [heq]; exact huf v hv
  exact free_neighbors h4 y u (neighbor hu) v (neighbor hv) (f u) hz ⟨huv, huf u hu, hvz⟩

private lemma induced_charge_gen {T U : Finset (Fin n)} {dmax : ℕ}
    (h4 : G.CliqueFree 4) (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card)
    (hTU : T ⊆ U) (hd : ∀ y ∈ T, (U.filter (G.Adj y)).card ≤ dmax) :
    4 * U.card ≤ (dmax + 4) * T.card := by
  let A := U \ T
  have hsub : A ⊆ univ \ T := sdiff_subset_sdiff_left T (subset_univ U)
  have hrow : ∀ x ∈ A, 4 ≤ (T.filter (G.Adj x)).card + (T.filter (Assign G T x)).card :=
    fun _ hx => four_le h hm (mem_sdiff.mp hx).2
  have hcol : ∀ y ∈ T, (A.filter (G.Adj y)).card +
      (A.filter (fun x => Assign G T x y)).card ≤ dmax := by
    intro y hy
    have ha : (A.filter (fun x => Assign G T x y)).card ≤ (T.filter (G.Adj y)).card :=
      (card_le_card (filter_subset_filter _ hsub)).trans (assigned_card_le_deg h4 h hm hy)
    have hs : A.filter (G.Adj y) ⊆ (U.filter (G.Adj y)) \ (T.filter (G.Adj y)) := by
      intro z hz
      obtain ⟨hzA, hyz⟩ := mem_filter.mp hz
      obtain ⟨hzU, hzT⟩ := mem_sdiff.mp hzA
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzU, hyz⟩, fun hzt => hzT (mem_filter.mp hzt).1⟩
    have hsum := Nat.add_le_add (card_le_card hs) ha
    rw [card_sdiff_add_card_eq_card (filter_subset_filter (G.Adj y) hTU)] at hsum
    exact hsum.trans (hd y hy)
  have hcount : 4 * A.card ≤ dmax * T.card := by
    calc 4 * A.card = ∑ _x ∈ A, 4 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ x ∈ A, ((T.filter (G.Adj x)).card + (T.filter (Assign G T x)).card) := sum_le_sum hrow
      _ = ∑ y ∈ T, ((A.filter (G.Adj y)).card + (A.filter (fun x => Assign G T x y)).card) := by
            rw [sum_add_distrib, sum_add_distrib, transpose_edges G A T, transpose_count A T (Assign G T)]
      _ ≤ ∑ _y ∈ T, dmax := sum_le_sum hcol
      _ = dmax * T.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  have hsize : A.card + T.card = U.card := card_sdiff_add_card_eq_card hTU
  nlinarith

private lemma induced_charge_universal {h : ℕ} (hh : 2 ≤ h) (h4 : G.CliqueFree 4)
    (hd : ∀ v, (univ.filter (G.Adj v)).card < h)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1) :
    4 * n ≤ h * h + h + 2 := by
  by_cases high : ∃ v, (univ.filter (G.Adj v)).card = h - 1
  · obtain ⟨v, hv⟩ := high
    let T := univ.filter (G.Adj v)
    change T.card = h - 1 at hv
    have hf : Free G T := free_neighbors h4 v
    have hm : ∀ S, Free G S → S.card ≤ T.card := fun S hs => (hcap S hs).trans hv.ge
    have hsub : T ⊆ univ.erase v := fun y hy =>
      mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, mem_univ _⟩
    have hdeg : ∀ y ∈ T, ((univ.erase v).filter (G.Adj y)).card ≤ h - 2 := by
      intro y hy
      have hvy : v ∈ univ.filter (G.Adj y) :=
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.symm⟩
      rw [filter_erase, card_erase_of_mem hvy]
      have := hd y; omega
    have hb := induced_charge_gen h4 hf hm hsub hdeg
    rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, hv] at hb
    have hpos : 1 ≤ n := by
      have := Fintype.card_pos_iff.mpr ⟨v⟩; simp only [Fintype.card_fin] at this; omega
    zify [hh, hpos, show 1 ≤ h by omega] at hb ⊢
    nlinarith
  · let A := (univ : Finset (Fin n)).powerset.filter (Free G)
    have ha : A.Nonempty := ⟨∅, by simp [A, Free]⟩
    obtain ⟨T, hT, hmax⟩ := exists_max_image A Finset.card ha
    have hf : Free G T := (mem_filter.mp hT).2
    have hm : ∀ S, Free G S → S.card ≤ T.card := fun S hs =>
      hmax S (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S), hs⟩)
    have hdeg : ∀ y ∈ T, (univ.filter (G.Adj y)).card ≤ h - 2 := by
      intro y _
      have hne : (univ.filter (G.Adj y)).card ≠ h - 1 := fun he => high ⟨y, he⟩
      have := hd y; omega
    have hb := induced_charge_gen h4 hf hm (subset_univ T) hdeg
    rw [card_univ, Fintype.card_fin] at hb
    have hTc := hcap T hf
    zify [hh, show 1 ≤ h by omega] at hb hTc ⊢
    nlinarith

-- Part B: Universal `∀ v, 4 * n + deg(v) + T(v) ≤ h^2 + 3 * h` (generalizing `@Brian-Otten`'s `weighted_bound`)
private lemma blocking_edge (h : Free G S) (hm : ∀ x ∉ S, ¬ Free G (insert x S))
    (hx : x ∉ S) : ∃ a ∈ S, ∃ b ∈ S, G.Adj x a ∧ G.Adj x b ∧ G.Adj a b := by
  by_contra hn
  apply hm x hx
  exact free_insert h fun a ha b hb hxa hxb hab => hn ⟨a, ha, b, hb, hxa, hxb, hab⟩

private lemma second_of_center (h4 : G.CliqueFree 4) (hxy : G.Adj x y)
    (hall : ∀ z ∈ S.erase y, G.Adj x z → G.Adj y z) : SecondCharge G S x y := by
  refine ⟨⟨hxy, ?_, ?_⟩, hall⟩
  · intro a ha b hb hxa hxb hab
    exact free_neighbors h4 y x (mem_filter.mpr ⟨mem_univ _, hxy.symm⟩)
      a (mem_filter.mpr ⟨mem_univ _, hall a ha hxa⟩)
      b (mem_filter.mpr ⟨mem_univ _, hall b hb hxb⟩) ⟨hxa, hxb, hab⟩
  · intro a ha _ _ hxa _ hya _
    exact (hya (hall a ha hxa)).elim

private lemma first_of_pair {p q : Fin n} (hxy : G.Adj x y) (hyp : G.Adj y p)
    (hpq : ¬ G.Adj p q)
    (hc : ∀ z ∈ S, G.Adj x z → z = y ∨ z = p ∨ z = q) :
    FirstCharge G S x y := by
  have pair : ∀ z ∈ S.erase y, G.Adj x z → z = p ∨ z = q := fun z hz hxz =>
    (hc z (mem_of_mem_erase hz) hxz).resolve_left (mem_erase.mp hz).1
  refine ⟨hxy, ?_, ?_⟩
  · intro a ha b hb hxa hxb hab
    rcases pair a ha hxa with rfl | rfl <;> rcases pair b hb hxb with rfl | rfl
    · exact hab.ne rfl
    · exact hpq hab
    · exact hpq hab.symm
    · exact hab.ne rfl
  · intro a ha b hb hxa hxb hya hyb
    have haq := (pair a ha hxa).resolve_left (fun e => hya (e.symm ▸ hyp))
    have hbq := (pair b hb hxb).resolve_left (fun e => hyb (e.symm ▸ hyp))
    exact haq.trans hbq.symm

private lemma row_bound (h4 : G.CliqueFree 4) (h : Free G S)
    (hm : ∀ x ∉ S, ¬ Free G (insert x S)) (hx : x ∉ S) :
    8 ≤ 2 * (S.filter (G.Adj x)).card + (S.filter (FirstCharge G S x)).card +
      (S.filter (SecondCharge G S x)).card := by
  let N := S.filter (G.Adj x)
  let A := S.filter (FirstCharge G S x)
  let B := S.filter (SecondCharge G S x)
  change 8 ≤ 2 * N.card + A.card + B.card
  by_cases hlarge : 4 ≤ N.card
  · omega
  obtain ⟨a, ha, b, hb, hxa, hxb, hab⟩ := blocking_edge h hm hx
  have han : a ∈ N := mem_filter.mpr ⟨ha, hxa⟩
  have hbn : b ∈ N := mem_filter.mpr ⟨hb, hxb⟩
  have htwo : 1 < N.card := one_lt_card.mpr ⟨a, han, b, hbn, hab.ne⟩
  have two_units {u : Fin n} (hu : u ∈ S) (hg : SecondCharge G S x u) :
      2 ≤ A.card + B.card := by
    have h1 : 0 < A.card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hg.1⟩⟩
    have h2 : 0 < B.card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hg⟩⟩
    omega
  by_cases hsmall : N.card ≤ 2
  · have he : N = {a, b} := by
      symm
      apply eq_of_subset_of_card_le
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact han
        · exact (mem_singleton.mp hz).symm ▸ hbn
      · rwa [card_pair hab.ne]
    have hs : ∀ z ∈ S, G.Adj x z → z = a ∨ z = b := fun z hz hxz => by
      have hzn : z ∈ N := mem_filter.mpr ⟨hz, hxz⟩
      simpa only [he, mem_insert, mem_singleton] using hzn
    have hca : SecondCharge G S x a := second_of_center h4 hxa fun z hz hxz =>
      ((hs z (mem_of_mem_erase hz) hxz).resolve_left (mem_erase.mp hz).1).symm ▸ hab
    have hcb : SecondCharge G S x b := second_of_center h4 hxb fun z hz hxz =>
      ((hs z (mem_of_mem_erase hz) hxz).resolve_right (mem_erase.mp hz).1).symm ▸ hab.symm
    have h1 : 1 < A.card := one_lt_card.mpr
      ⟨a, mem_filter.mpr ⟨ha, hca.1⟩, b, mem_filter.mpr ⟨hb, hcb.1⟩, hab.ne⟩
    have h2 : 1 < B.card := one_lt_card.mpr
      ⟨a, mem_filter.mpr ⟨ha, hca⟩, b, mem_filter.mpr ⟨hb, hcb⟩, hab.ne⟩
    omega
  have hlt : ({a, b} : Finset (Fin n)).card < N.card := by rw [card_pair hab.ne]; omega
  obtain ⟨c, hcn, hne⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hac' : a ≠ c := fun e => hne (e ▸ mem_insert_self a {b})
  have hbc' : b ≠ c := fun e => hne (e ▸ mem_insert_of_mem (mem_singleton_self b))
  have he : N = {a, b, c} := by
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · rw [card_triple_eq_three_iff.mpr ⟨hab.ne, hac', hbc'⟩]; omega
  have hs : ∀ z ∈ S, G.Adj x z → z = a ∨ z = b ∨ z = c := fun z hz hxz => by
    have hzn : z ∈ N := mem_filter.mpr ⟨hz, hxz⟩
    simpa only [he, mem_insert, mem_singleton] using hzn
  by_cases hac : G.Adj a c
  · have hca : SecondCharge G S x a := second_of_center h4 hxa fun z hz hxz => by
      rcases (hs z (mem_of_mem_erase hz) hxz).resolve_left (mem_erase.mp hz).1 with rfl | rfl
      · exact hab
      · exact hac
    have := two_units ha hca; omega
  by_cases hbc : G.Adj b c
  · have hcb : SecondCharge G S x b := second_of_center h4 hxb fun z hz hxz => by
      have hzb := or_left_comm.mp (hs z (mem_of_mem_erase hz) hxz)
      rcases hzb.resolve_left (mem_erase.mp hz).1 with rfl | rfl
      · exact hab.symm
      · exact hbc
    have := two_units hb hcb; omega
  have hca : FirstCharge G S x a := first_of_pair hxa hab hbc hs
  have hcb : FirstCharge G S x b :=
    first_of_pair hxb hab.symm hac (fun z hz hxz => or_left_comm.mp (hs z hz hxz))
  have h1 : 1 < A.card := one_lt_card.mpr
    ⟨a, mem_filter.mpr ⟨ha, hca⟩, b, mem_filter.mpr ⟨hb, hcb⟩, hab.ne⟩
  omega

private lemma column_bound_gen {h : ℕ} (hh : 1 ≤ h) (h4 : G.CliqueFree 4)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1) (hs : Free G S) (hy : y ∈ S) :
    ((univ \ S).filter (fun x => FirstCharge G S x y)).card +
      ((univ \ S).filter (fun x => SecondCharge G S x y)).card + 2 * S.card ≤ 2 * h := by
  let A := (univ \ S).filter (fun x => FirstCharge G S x y)
  let B := (univ \ S).filter (fun x => SecondCharge G S x y)
  let R := (S.erase y).filter (fun z => ¬ G.Adj y z ∧ 2 ≤ (A.filter (G.Adj z)).card)
  let K := S.erase y \ R
  change A.card + B.card + 2 * S.card ≤ 2 * h
  have hfirst {x : Fin n} (hx : x ∈ A) : FirstCharge G S x y := (mem_filter.mp hx).2
  have hsecond {x : Fin n} (hx : x ∈ B) : SecondCharge G S x y := (mem_filter.mp hx).2
  have hBA : B ⊆ A := fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (hsecond hx).1⟩
  have hR : R ⊆ S.erase y := filter_subset _ _
  have hK : K ⊆ S.erase y := sdiff_subset
  have hnon {z : Fin n} (hz : z ∈ R) : ¬ G.Adj y z := (mem_filter.mp hz).2.1
  have hN : A ⊆ univ.filter (G.Adj y) :=
    fun _ hx => mem_filter.mpr ⟨mem_univ _, (hfirst hx).1.symm⟩
  have hka : ∀ z ∈ K, Fits G A z := by
    intro z hz a ha b hb hza hzb hab
    by_cases hyz : G.Adj y z
    · exact free_neighbors h4 y z (mem_filter.mpr ⟨mem_univ _, hyz⟩)
        a (hN ha) b (hN hb) ⟨hza, hzb, hab⟩
    have htwo : 1 < (A.filter (G.Adj z)).card := one_lt_card.mpr
      ⟨a, mem_filter.mpr ⟨ha, hza⟩, b, mem_filter.mpr ⟨hb, hzb⟩, hab.ne⟩
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hK hz, hyz, htwo⟩)
  have hak : ∀ x ∈ A, Fits G K x :=
    fun _ hx a ha b hb => (hfirst hx).2.1 a (hK ha) b (hK hb)
  have hk : Free G K := fun a ha b hb c hc =>
    hs a (mem_of_mem_erase (hK ha)) b (mem_of_mem_erase (hK hb)) c (mem_of_mem_erase (hK hc))
  have ha : Free G A := fun a ha b hb c hc =>
    free_neighbors h4 y a (hN ha) b (hN hb) c (hN hc)
  have hdis : Disjoint K A := Finset.disjoint_left.mpr fun x hx hxA =>
    (mem_sdiff.mp (mem_filter.mp hxA).1).2 (mem_of_mem_erase (hK hx))
  have hsize := hcap _ (free_union hk ha hka hak)
  rw [card_union_of_disjoint hdis] at hsize
  have htwo : ∀ z ∈ R, 2 ≤ ((A \ B).filter (G.Adj z)).card := fun z hz => by
    have hsub : A.filter (G.Adj z) ⊆ (A \ B).filter (G.Adj z) := fun x hx => by
      obtain ⟨hxA, hzx⟩ := mem_filter.mp hx
      have hxB : x ∉ B := fun hxb => hnon hz ((hsecond hxb).2 z (hR hz) hzx.symm)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxA, hxB⟩, hzx⟩
    exact (mem_filter.mp hz).2.2.trans (card_le_card hsub)
  have hone : ∀ x ∈ A \ B, (R.filter (G.Adj x)).card ≤ 1 := fun x hx =>
    card_le_one.mpr fun a ha b hb =>
      (hfirst (mem_sdiff.mp hx).1).2.2 a (hR (mem_filter.mp ha).1) b (hR (mem_filter.mp hb).1)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2
        (hnon (mem_filter.mp ha).1) (hnon (mem_filter.mp hb).1)
  have hcharge : 2 * R.card ≤ (A \ B).card := by
    calc 2 * R.card = ∑ _ ∈ R, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ z ∈ R, ((A \ B).filter (G.Adj z)).card := sum_le_sum htwo
      _ = ∑ x ∈ A \ B, (R.filter (G.Adj x)).card := transpose_edges G R (A \ B)
      _ ≤ ∑ _ ∈ A \ B, 1 := sum_le_sum hone
      _ = (A \ B).card := (card_eq_sum_ones _).symm
  have hpartition : K.card + R.card = (S.erase y).card := card_sdiff_add_card_eq_card hR
  have hcharges := card_sdiff_add_card_eq_card hBA
  have herase := card_erase_add_one hy
  omega

private lemma weighted_bound_universal {h : ℕ} (hh : 2 ≤ h) (h4 : G.CliqueFree 4)
    (hd : ∀ u, (univ.filter (G.Adj u)).card < h)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1) (v : Fin n) :
    4 * n + (univ.filter (G.Adj v)).card +
      (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
      h * h + 3 * h := by
  let N := univ.filter (G.Adj v)
  by_cases hT0 : ∑ y ∈ N, (N.filter (G.Adj y)).card = 0
  · rw [show ∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card = 0 from hT0]
    have h4n := induced_charge_universal hh h4 hd hcap
    have hdv := hd v
    omega
  · let family := (univ : Finset (Finset (Fin n))).filter (fun S => N ⊆ S ∧ Free G S)
    have ex : family.Nonempty := ⟨N, mem_filter.mpr ⟨mem_univ _, Subset.rfl, free_neighbors h4 v⟩⟩
    obtain ⟨S, hS, hmax⟩ := exists_max_image family Finset.card ex
    obtain ⟨hvs, hs⟩ := (mem_filter.mp hS).2
    have hm : ∀ x ∉ S, ¬ Free G (insert x S) := fun x hx hi => by
      have hle := hmax (insert x S) (mem_filter.mpr ⟨mem_univ _, hvs.trans (subset_insert x S), hi⟩)
      rw [card_insert_of_notMem hx] at hle; omega
    have hv : v ∉ S := fun hvS => by
      have hzero : ∀ y ∈ N, (N.filter (G.Adj y)).card = 0 := fun y hy =>
        card_eq_zero.mpr (eq_empty_of_forall_notMem fun z hz => by
          obtain ⟨hzN, hyz⟩ := mem_filter.mp hz
          exact hs v hvS y (hvs hy) z (hvs hzN) ⟨(mem_filter.mp hy).2, (mem_filter.mp hzN).2, hyz⟩)
      exact hT0 (sum_eq_zero hzero)
    have hdg : (∑ x ∈ univ \ S, (S.filter (G.Adj x)).card) +
        (∑ y ∈ S, (S.filter (G.Adj y)).card) ≤ (h - 1) * S.card := by
      rw [transpose_edges, ← sum_add_distrib]
      have hcol : ∀ y ∈ S, ((univ \ S).filter (G.Adj y)).card + (S.filter (G.Adj y)).card ≤ h - 1 := by
        intro y _
        have hsub : (univ \ S).filter (G.Adj y) ⊆ (univ.filter (G.Adj y)) \ (S.filter (G.Adj y)) := by
          intro z hz
          obtain ⟨hzS, hyz⟩ := mem_filter.mp hz
          obtain ⟨hzu, hzs⟩ := mem_sdiff.mp hzS
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzu, hyz⟩, fun hzt => hzs (mem_filter.mp hzt).1⟩
        have hsum := Nat.add_le_add_right (card_le_card hsub) (S.filter (G.Adj y)).card
        rw [card_sdiff_add_card_eq_card (filter_subset_filter (G.Adj y) (subset_univ S))] at hsum
        have := hd y; omega
      calc _ ≤ ∑ _y ∈ S, (h - 1) := sum_le_sum hcol
        _ = (h - 1) * S.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    have hcol : (∑ x ∈ univ \ S, (S.filter (FirstCharge G S x)).card) +
        (∑ x ∈ univ \ S, (S.filter (SecondCharge G S x)).card) +
        S.card * (2 * S.card) ≤ S.card * (2 * h) := by
      rw [transpose_count (univ \ S) S (FirstCharge G S),
          transpose_count (univ \ S) S (SecondCharge G S)]
      have hc := sum_le_sum (s := S) (fun y hy => column_bound_gen (by omega) h4 hcap hs hy)
      rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, sum_const, smul_eq_mul] at hc
      exact hc
    have hrow : 8 * (univ \ S).card + 2 * N.card ≤
        2 * (∑ x ∈ univ \ S, (S.filter (G.Adj x)).card) +
        (∑ x ∈ univ \ S, (S.filter (FirstCharge G S x)).card) +
        (∑ x ∈ univ \ S, (S.filter (SecondCharge G S x)).card) + 8 := by
      let A := univ \ S
      let f (x : Fin n) := 2 * (S.filter (G.Adj x)).card +
        (S.filter (FirstCharge G S x)).card + (S.filter (SecondCharge G S x)).card
      have hvA : v ∈ A := mem_sdiff.mpr ⟨mem_univ _, hv⟩
      have hrest : 8 * (A.erase v).card ≤ ∑ x ∈ A.erase v, f x := by
        calc 8 * (A.erase v).card = ∑ _ ∈ A.erase v, 8 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ ∑ x ∈ A.erase v, f x := sum_le_sum fun x hx =>
                row_bound h4 hs hm (mem_sdiff.mp (mem_of_mem_erase hx)).2
      have hsub : N ⊆ S.filter (G.Adj v) := fun _ hy => mem_filter.mpr ⟨hvs hy, (mem_filter.mp hy).2⟩
      have hcenter : 2 * N.card ≤ f v := by have := card_le_card hsub; dsimp only [f]; omega
      have htotal := Nat.add_le_add hrest hcenter
      rw [sum_erase_add A f hvA] at htotal
      have hsize := card_erase_add_one hvA
      dsimp only [A, f] at htotal hsize
      rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum] at htotal
      omega
    have hlink : (∑ y ∈ N, (N.filter (G.Adj y)).card) ≤ ∑ y ∈ S, (S.filter (G.Adj y)).card := by
      calc _ ≤ ∑ y ∈ N, (S.filter (G.Adj y)).card :=
            sum_le_sum fun y _ => card_le_card (filter_subset_filter (G.Adj y) hvs)
        _ ≤ ∑ y ∈ S, (S.filter (G.Adj y)).card :=
            sum_le_sum_of_subset_of_nonneg hvs (fun _ _ _ => Nat.zero_le _)
    have hsize := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ, Fintype.card_fin] at hsize
    have hScap := hcap S hs
    have hquad : (4 * h + 6) * S.card + 8 ≤ S.card * (2 * S.card) + (2 * h * h + 6 * h) := by
      have h1 : S.card ≤ h - 1 := hScap
      zify [hh, show 1 ≤ h by omega] at h1 ⊢
      nlinarith
    zify [hh, show 1 ≤ h by omega] at hdg hcol hrow hlink hsize hquad ⊢
    nlinarith

private lemma isolated_no_firstCharge {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hs : Free G S) (hm : ∀ x ∉ S, ¬ Free G (insert x S))
    {x y : Fin n} (hx : x ∉ S) (hy0 : (S.filter (G.Adj y)).card = 0) :
    ¬ FirstCharge G S x y := by
  intro hfc
  obtain ⟨a, ha, b, hb, hxa, hxb, hab⟩ := blocking_edge hs hm hx
  by_cases hay : a = y
  · subst hay
    have hmem : b ∈ S.filter (G.Adj a) := mem_filter.mpr ⟨hb, hab⟩
    exact absurd (card_pos.mpr ⟨b, hmem⟩) (by omega)
  · by_cases hby : b = y
    · subst hby
      have hmem : a ∈ S.filter (G.Adj b) := mem_filter.mpr ⟨ha, hab.symm⟩
      exact absurd (card_pos.mpr ⟨a, hmem⟩) (by omega)
    · exact hfc.2.1 a (mem_erase.mpr ⟨hay, ha⟩) b (mem_erase.mpr ⟨hby, hb⟩) hxa hxb hab

/-- Sharpened universal local-triangle bound (isolated-vertex zero-charge refinement):
for every `h ≥ 2` and every vertex `v`, `4 * n + T(v) ≤ (h + 1) * (h + 1)`!
At `H = 24` this gives `4*n + T(v) ≤ 625` (closing `n ≥ 141`); at `H = 25`, `≤ 676` (closing `n ≥ 152`);
at `H = 26`, `≤ 729` (closing `n ≥ 164`); asymptotically `0.2288 H^2`! -/
private lemma weighted_bound_tight {h : ℕ} {G : SimpleGraph (Fin n)} (hh : 2 ≤ h)
    (h4 : G.CliqueFree 4) (hd : ∀ u, (univ.filter (G.Adj u)).card < h)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1) (v : Fin n) :
    4 * n + (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
      (h + 1) * (h + 1) := by
  let N := univ.filter (G.Adj v)
  let T := ∑ y ∈ N, (N.filter (G.Adj y)).card
  change 4 * n + T ≤ (h + 1) * (h + 1)
  by_cases hT0 : T = 0
  · have h4n := induced_charge_universal (by omega) h4 hd hcap
    nlinarith
  · let family := (univ : Finset (Finset (Fin n))).filter (fun S => N ⊆ S ∧ Free G S)
    have ex : family.Nonempty := ⟨N, mem_filter.mpr ⟨mem_univ _, Subset.rfl, free_neighbors h4 v⟩⟩
    obtain ⟨S, hS, hmax⟩ := exists_max_image family Finset.card ex
    obtain ⟨hvs, hs⟩ := (mem_filter.mp hS).2
    have hm : ∀ x ∉ S, ¬ Free G (insert x S) := fun x hx hi => by
      have hle := hmax (insert x S) (mem_filter.mpr ⟨mem_univ _, hvs.trans (subset_insert x S), hi⟩)
      rw [card_insert_of_notMem hx] at hle; omega
    have hv : v ∉ S := by
      intro hvS
      have hzero : ∀ y ∈ N, (N.filter (G.Adj y)).card = 0 := fun y hy => by
        rw [card_eq_zero]; ext z
        simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hz hyz
        exact hs v hvS y (hvs hy) z (hvs hz) ⟨(mem_filter.mp hy).2, (mem_filter.mp hz).2, hyz⟩
      have : T = 0 := sum_eq_zero hzero
      exact hT0 this
    have hScap := hcap S hs
    have hdeg_split : ∀ y ∈ S,
        ((univ \ S).filter (G.Adj y)).card + (S.filter (G.Adj y)).card ≤ h - 1 := fun y _ => by
      have hsub : (univ \ S).filter (G.Adj y) ⊆ (univ.filter (G.Adj y)) \ (S.filter (G.Adj y)) := by
        intro z hz
        obtain ⟨hzS, hyz⟩ := mem_filter.mp hz
        obtain ⟨hzu, hzs⟩ := mem_sdiff.mp hzS
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzu, hyz⟩, fun hzt => hzs (mem_filter.mp hzt).1⟩
      have hsum := Nat.add_le_add_right (card_le_card hsub) (S.filter (G.Adj y)).card
      rw [card_sdiff_add_card_eq_card (filter_subset_filter (G.Adj y) (subset_univ S))] at hsum
      have := hd y; omega
    -- Per-column weight w(y) = 2 * d_out(y) + |A(y)| + |B(y)| + 2 * |S|
    let w : Fin n → ℕ := fun y =>
      2 * ((univ \ S).filter (G.Adj y)).card +
      ((univ \ S).filter (fun x => FirstCharge G S x y)).card +
      ((univ \ S).filter (fun x => SecondCharge G S x y)).card + 2 * S.card
    -- On S \ N: w(y) <= 4 * h - 4 (saving 2 per vertex via isolated_no_firstCharge!)
    have hw_out : ∀ y ∈ S \ N, w y ≤ 4 * h - 4 := fun y hy => by
      have hyS : y ∈ S := (mem_sdiff.mp hy).1
      have hds := hdeg_split y hyS
      by_cases hy0 : (S.filter (G.Adj y)).card = 0
      · have hA0 : ((univ \ S).filter (fun x => FirstCharge G S x y)).card = 0 := by
          rw [card_eq_zero]; ext x
          simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hx
          exact isolated_no_firstCharge hs hm (mem_sdiff.mp hx).2 hy0
        have hB0 : ((univ \ S).filter (fun x => SecondCharge G S x y)).card = 0 := by
          rw [card_eq_zero]; ext x
          simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hx hsc
          exact isolated_no_firstCharge hs hm (mem_sdiff.mp hx).2 hy0 hsc.1
        dsimp only [w]; omega
      · have hcol := column_bound_gen (by omega) h4 hcap hs hyS
        dsimp only [w]; omega
    -- On N: w(y) + 2 * d_N(y) <= 4 * h - 2
    have hw_in : ∀ y ∈ N, w y + 2 * (N.filter (G.Adj y)).card ≤ 4 * h - 2 := fun y hy => by
      have hyS : y ∈ S := hvs hy
      have hds := hdeg_split y hyS
      have hNS : (N.filter (G.Adj y)).card ≤ (S.filter (G.Adj y)).card :=
        card_le_card (filter_subset_filter (G.Adj y) hvs)
      have hcol := column_bound_gen (by omega) h4 hcap hs hyS
      dsimp only [w]; omega
    have hsum_out : ∑ y ∈ S \ N, w y ≤ (S \ N).card * (4 * h - 4) := by
      calc ∑ y ∈ S \ N, w y ≤ ∑ _y ∈ S \ N, (4 * h - 4) := sum_le_sum hw_out
        _ = (S \ N).card * (4 * h - 4) := by rw [sum_const, smul_eq_mul]
    have hsum_in : (∑ y ∈ N, w y) + 2 * T ≤ N.card * (4 * h - 2) := by
      have h1 := sum_le_sum hw_in
      rw [sum_add_distrib, ← Finset.mul_sum, sum_const, smul_eq_mul] at h1
      exact h1
    have hsum_S : (∑ y ∈ S, w y) + 2 * T ≤ S.card * (4 * h - 4) + 2 * N.card := by
      have hpart := sum_sdiff hvs (f := w)
      have hcard := card_sdiff_add_card_eq_card hvs
      have hadd := Nat.add_le_add hsum_out hsum_in
      rw [← add_assoc, hpart] at hadd
      have hrhs : (S \ N).card * (4 * h - 4) + N.card * (4 * h - 2) =
          S.card * (4 * h - 4) + 2 * N.card := by
        have h44 : 4 ≤ 4 * h := by omega
        have h42 : 2 ≤ 4 * h := by omega
        zify [h44, h42] at hcard ⊢; nlinarith
      omega
    have hsum_w_eq : ∑ y ∈ S, w y =
        2 * (∑ x ∈ univ \ S, (S.filter (G.Adj x)).card) +
        (∑ x ∈ univ \ S, (S.filter (FirstCharge G S x)).card) +
        (∑ x ∈ univ \ S, (S.filter (SecondCharge G S x)).card) +
        S.card * (2 * S.card) := by
      dsimp only [w]
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← Finset.mul_sum,
          sum_const, smul_eq_mul, transpose_edges G (univ \ S) S,
          transpose_count (univ \ S) S (FirstCharge G S),
          transpose_count (univ \ S) S (SecondCharge G S)]
    have hrow : 8 * (univ \ S).card + 2 * N.card ≤
        2 * (∑ x ∈ univ \ S, (S.filter (G.Adj x)).card) +
        (∑ x ∈ univ \ S, (S.filter (FirstCharge G S x)).card) +
        (∑ x ∈ univ \ S, (S.filter (SecondCharge G S x)).card) + 8 := by
      let A := univ \ S
      let f (x : Fin n) := 2 * (S.filter (G.Adj x)).card +
        (S.filter (FirstCharge G S x)).card + (S.filter (SecondCharge G S x)).card
      have hvA : v ∈ A := mem_sdiff.mpr ⟨mem_univ _, hv⟩
      have hrest : 8 * (A.erase v).card ≤ ∑ x ∈ A.erase v, f x := by
        calc 8 * (A.erase v).card = ∑ _ ∈ A.erase v, 8 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ ∑ x ∈ A.erase v, f x := sum_le_sum fun x hx =>
                row_bound h4 hs hm (mem_sdiff.mp (mem_of_mem_erase hx)).2
      have hsub : N ⊆ S.filter (G.Adj v) := fun _ hy => mem_filter.mpr ⟨hvs hy, (mem_filter.mp hy).2⟩
      have hcenter : 2 * N.card ≤ f v := by have := card_le_card hsub; dsimp only [f]; omega
      have htotal := Nat.add_le_add hrest hcenter
      rw [sum_erase_add A f hvA] at htotal
      have hsize := card_erase_add_one hvA
      dsimp only [A, f] at htotal hsize
      rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum] at htotal
      omega
    have hsize := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ, Fintype.card_fin] at hsize
    rw [hsum_w_eq] at hsum_S
    have h44 : 4 ≤ 4 * h := by omega
    have h1h : 1 ≤ h := by omega
    zify [h44, h1h] at hScap hsum_S hrow hsize ⊢
    nlinarith

private lemma six_mul_choose_three (m : ℕ) : 6 * m.choose 3 = m * (m - 1) * (m - 2) := by
  calc 6 * m.choose 3 = 2 * (m.choose (2 + 1) * (2 + 1)) := by ring
    _ = m.choose (1 + 1) * (1 + 1) * (m - 2) := by rw [Nat.choose_succ_right_eq]; ring
    _ = _ := by rw [Nat.choose_succ_right_eq, Nat.choose_one_right]

private lemma exists_vertex_link_ge {G : SimpleGraph (Fin n)} (tri_lb : ℕ)
    (hcount : tri_lb * n < 3 * (G.cliqueFinset 3).card) :
    ∃ v : Fin n, 2 * (tri_lb + 1) ≤
      ∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card := by
  have hex : ∃ v : Fin n, tri_lb + 1 ≤ ((G.cliqueFinset 3).filter (fun K => v ∈ K)).card := by
    by_contra! h
    have hsum : 3 * (G.cliqueFinset 3).card ≤ tri_lb * n := by
      calc 3 * (G.cliqueFinset 3).card
          = ∑ K ∈ G.cliqueFinset 3, (univ.filter (fun v => v ∈ K)).card := by
            have pt (K) (hK : K ∈ G.cliqueFinset 3) : (univ.filter (fun v => v ∈ K)).card = 3 := by
              have he : univ.filter (fun v => v ∈ K) = K := by ext; simp
              rw [he]; exact (mem_cliqueFinset_iff.mp hK).card_eq
            rw [sum_congr rfl pt]; simp [Nat.mul_comm]
        _ = ∑ v : Fin n, ((G.cliqueFinset 3).filter (fun K => v ∈ K)).card := by
            simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; exact Finset.sum_comm
        _ ≤ ∑ _v : Fin n, tri_lb := sum_le_sum fun v _ => Nat.le_of_lt_succ (h v)
        _ = tri_lb * n := by simp [Nat.mul_comm]
    omega
  obtain ⟨v, hv⟩ := hex
  refine ⟨v, ?_⟩
  let T := (G.cliqueFinset 3).filter (fun K => v ∈ K)
  let N := univ.filter (G.Adj v)
  have link (K) (hK : K ∈ T) : (N.filter (fun u => u ∈ K)).card = 2 := by
    obtain ⟨hc, hvK⟩ := mem_filter.mp hK
    have hk := mem_cliqueFinset_iff.mp hc
    have he : N.filter (fun u => u ∈ K) = K.erase v := by
      ext y; simp only [N, mem_filter, mem_univ, true_and, mem_erase]
      exact ⟨fun h => ⟨h.1.ne.symm, h.2⟩, fun h => ⟨hk.isClique hvK h.2 h.1.symm, h.2⟩⟩
    rw [he, card_erase_of_mem hvK, hk.card_eq]
  have upper (y) (hy : y ∈ N) : (T.filter (fun K => y ∈ K)).card ≤ (N.filter (G.Adj y)).card := by
    have hne := (mem_filter.mp hy).2.ne
    apply le_trans _ (card_image_le (s := N.filter (G.Adj y)) (f := fun z => ({v, y, z} : Finset (Fin n))))
    apply card_le_card
    intro K hK
    obtain ⟨ht, hyK⟩ := mem_filter.mp hK
    obtain ⟨hc, hvK⟩ := mem_filter.mp ht
    have hk := mem_cliqueFinset_iff.mp hc
    have hlt : ({v, y} : Finset (Fin n)).card < K.card := by rw [card_pair hne, hk.card_eq]; decide
    obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_insert, mem_singleton, not_or] at hz'
    refine mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      hk.isClique hvK hz (Ne.symm hz'.1)⟩, hk.isClique hyK hz (Ne.symm hz'.2)⟩, ?_⟩
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, hvK, hyK, hz]
    · rw [hk.card_eq, card_insert_of_notMem, card_pair (Ne.symm hz'.2)]
      simp [hne, Ne.symm hz'.1]
  calc 2 * (tri_lb + 1) ≤ 2 * T.card := Nat.mul_le_mul_left 2 hv
    _ = ∑ K ∈ T, (N.filter (fun y => y ∈ K)).card := by rw [sum_congr rfl link]; simp [Nat.mul_comm]
    _ = ∑ y ∈ N, (T.filter (fun K => y ∈ K)).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; exact Finset.sum_comm
    _ ≤ _ := sum_le_sum upper


private lemma transversal_of_free_subset {n : ℕ} {G : SimpleGraph (Fin n)} {T : Finset (Fin n)}
    (hf : Free G T)
    (hlone : ∀ a ∈ T, ∀ b ∈ T, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) :
    cliqueTransversalNumber G ≤ n - T.card := by
  have ht : G.IsCliqueTransversal Tᶜ := by
    intro K hK
    obtain ⟨hm, hk⟩ := hK
    by_contra hn
    have sub : K ⊆ T := fun x hx => by
      by_contra he; exact hn ⟨x, hx, mem_compl.mpr he⟩
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hk
    have ab : G.Adj a b := hm.prop ha hb hab
    obtain ⟨z, hza, hzb⟩ := hlone a (sub ha) b (sub hb) ab
    have hcl : G.IsClique (↑(insert z K) : Set (Fin n)) := by
      rw [coe_insert]
      apply IsClique.insert hm.prop
      intro x hx _
      by_cases hax : a = x
      · exact hax ▸ hza
      by_cases hbx : b = x
      · exact hbx ▸ hzb
      exact (hf a (sub ha) b (sub hb) x (sub hx)
        ⟨ab, hm.prop ha hx hax, hm.prop hb hx hbx⟩).elim
    have hz : z ∈ K := hm.le_of_ge hcl (subset_insert z K) (mem_insert_self z K)
    exact hf z (sub hz) a (sub ha) b (sub hb) ⟨hza, hzb, ab⟩
  refine Nat.sInf_le ⟨Tᶜ, ht, ?_⟩
  simp [card_compl]

/-- Universal transfer of `induced_charge_universal` and `weighted_bound_tight` to `G[Cᶜ]`
for ANY `h ≥ 2` and ANY lone-edge vertex cover `C`! -/
private lemma cover_transfer_universal {n h : ℕ} {G : SimpleGraph (Fin n)} (hh : 2 ≤ h)
    (h4 : G.CliqueFree 4) (hdeg : ∀ v, (univ.filter (G.Adj v)).card < h)
    (hfail : ¬ cliqueTransversalNumber G ≤ n - h)
    (C : Finset (Fin n))
    (hC : ∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) :
    4 * (n - C.card) ≤ h * h + h + 2 ∧
    ∀ v ∉ C, 4 * (n - C.card) +
      (∑ y ∈ Cᶜ.filter (G.Adj v), ((Cᶜ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
      (h + 1) * (h + 1) := by
  let m := n - C.card
  have hcard_compl : Fintype.card {x : Fin n // x ∉ C} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  let e : Fin m ≃ {x : Fin n // x ∉ C} := (Fintype.equivFinOfCardEq hcard_compl).symm
  let emb : Fin m ↪ Fin n := ⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij)⟩
  let G' : SimpleGraph (Fin m) := G.comap emb
  have hG'_4 : G'.CliqueFree 4 := by
    intro s hs
    apply h4 (s.map emb)
    refine ⟨?_, by rw [card_map, hs.2]⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hs.1 ha hb (fun h => hxy (congrArg emb h))
  have hG'_deg : ∀ v : Fin m, (univ.filter (G'.Adj v)).card < h := by
    intro v
    have hmap : (univ.filter (G'.Adj v)).map emb ⊆ univ.filter (G.Adj (emb v)) := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
    have hle := card_le_card hmap
    rw [card_map] at hle
    exact lt_of_le_of_lt hle (hdeg (emb v))
  have hG'_cap : ∀ U : Finset (Fin m), Free G' U → U.card ≤ h - 1 := by
    intro U hU
    have hfree : Free G (U.map emb) := by
      intro a ha b hb c hc ⟨hab, hac, hbc⟩
      obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_map.mp hb
      obtain ⟨c', hc', rfl⟩ := mem_map.mp hc
      exact hU a' ha' b' hb' c' hc' ⟨hab, hac, hbc⟩
    have hlone : ∀ a ∈ U.map emb, ∀ b ∈ U.map emb, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b := by
      intro a ha b hb hab
      obtain ⟨a', _, rfl⟩ := mem_map.mp ha
      obtain ⟨b', _, rfl⟩ := mem_map.mp hb
      by_contra hno
      rcases hC (emb a') (emb b') hab hno with haC | hbC
      · exact (e a').property haC
      · exact (e b').property hbC
    have htr := transversal_of_free_subset hfree hlone
    rw [card_map] at htr
    omega
  refine ⟨induced_charge_universal (by omega) hG'_4 hG'_deg hG'_cap, fun v hvC => ?_⟩
  let iv : Fin m := e.symm ⟨v, hvC⟩
  have hiv : emb iv = v := by change (e (e.symm ⟨v, hvC⟩)).val = v; simp
  have hwb := weighted_bound_tight hh hG'_4 hG'_deg hG'_cap iv
  have hmap_N : (univ.filter (G'.Adj iv)).map emb = Cᶜ.filter (G.Adj v) := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, mem_compl]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(e i).property, ?_⟩
      simpa [G', hiv] using hi
    · rintro ⟨hxC, hvx⟩
      refine ⟨e.symm ⟨x, hxC⟩, ?_, ?_⟩
      · show G.Adj (emb iv) (emb (e.symm ⟨x, hxC⟩))
        have hx' : emb (e.symm ⟨x, hxC⟩) = x := by change (e (e.symm ⟨x, hxC⟩)).val = x; simp
        rwa [hiv, hx']
      · change (e (e.symm ⟨x, hxC⟩)).val = x; simp
  have hT_eq : ∑ y ∈ univ.filter (G'.Adj iv), ((univ.filter (G'.Adj iv)).filter (G'.Adj y)).card =
      ∑ y ∈ Cᶜ.filter (G.Adj v), ((Cᶜ.filter (G.Adj v)).filter (G.Adj y)).card := by
    rw [← hmap_N, Finset.sum_map]
    refine sum_congr rfl fun y _ => ?_
    have hsub_map : ((univ.filter (G'.Adj iv)).filter (G'.Adj y)).map emb =
        ((univ.filter (G'.Adj iv)).map emb).filter (G.Adj (emb y)) := by
      ext z
      simp only [mem_map, mem_filter]
      constructor
      · rintro ⟨u, ⟨hu, hyu⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, hyu⟩
      · rintro ⟨⟨u, hu, rfl⟩, hyu⟩
        exact ⟨u, ⟨hu, hyu⟩, rfl⟩
    rw [← card_map emb, hsub_map]
  have hwb' : 4 * m + ∑ y ∈ univ.filter (G'.Adj iv),
      ((univ.filter (G'.Adj iv)).filter (G'.Adj y)).card ≤ (h + 1) * (h + 1) := by
    convert hwb
  rw [hT_eq] at hwb'
  exact hwb'

private lemma cover_kns_close {n h m0 t0 tri_lb m_min : ℕ} {G : SimpleGraph (Fin n)}
    (hh : 2 ≤ h)
    (h4 : G.CliqueFree 4) (hdeg : ∀ v, (univ.filter (G.Adj v)).card < h)
    (hfail : ¬ cliqueTransversalNumber G ≤ n - h)
    (C : Finset (Fin n))
    (hC : ∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C)
    (hkns : ∀ m0' t0', 3 ≤ m0' → m0' ≤ n - C.card →
      (∀ t, 20 * m0' ≤ 27 * (h - 1) + 6 * t → t0' ≤ t) →
      t0' * (n - C.card).choose 3 ≤
        m0'.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card)
    (hm0_3 : 3 ≤ m0) (hm0_le : m0 ≤ m_min)
    (ht0_ok : ∀ t, 20 * m0 ≤ 27 * (h - 1) + 6 * t → t0 ≤ t)
    (hnum : 2 * m0.choose 3 * tri_lb < t0 * (m_min - 1) * (m_min - 2))
    (hcontra : (h + 1) * (h + 1) < 4 * m_min + 2 * (tri_lb + 1)) :
    n - (m_min - 1) ≤ C.card := by
  by_contra! hlt
  let m := n - C.card
  have hm_ge : m_min ≤ m := by omega
  have hcard_compl : Fintype.card {x : Fin n // x ∉ C} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  let e : Fin m ≃ {x : Fin n // x ∉ C} := (Fintype.equivFinOfCardEq hcard_compl).symm
  let emb : Fin m ↪ Fin n := ⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij)⟩
  let G' : SimpleGraph (Fin m) := G.comap emb
  have hG'_4 : G'.CliqueFree 4 := by
    intro s hs
    apply h4 (s.map emb)
    refine ⟨?_, by rw [card_map, hs.2]⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hs.1 ha hb (fun h => hxy (congrArg emb h))
  have hG'_deg : ∀ v : Fin m, (univ.filter (G'.Adj v)).card < h := by
    intro v
    have hmap : (univ.filter (G'.Adj v)).map emb ⊆ univ.filter (G.Adj (emb v)) := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
    have hle := card_le_card hmap
    rw [card_map] at hle
    exact lt_of_le_of_lt hle (hdeg (emb v))
  have hG'_cap : ∀ U : Finset (Fin m), Free G' U → U.card ≤ h - 1 := by
    intro U hU
    have hfree : Free G (U.map emb) := by
      intro a ha b hb c hc ⟨hab, hac, hbc⟩
      obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_map.mp hb
      obtain ⟨c', hc', rfl⟩ := mem_map.mp hc
      exact hU a' ha' b' hb' c' hc' ⟨hab, hac, hbc⟩
    have hlone : ∀ a ∈ U.map emb, ∀ b ∈ U.map emb, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b := by
      intro a ha b hb hab
      obtain ⟨a', _, rfl⟩ := mem_map.mp ha
      obtain ⟨b', _, rfl⟩ := mem_map.mp hb
      by_contra hno
      rcases hC (emb a') (emb b') hab hno with haC | hbC
      · exact (e a').property haC
      · exact (e b').property hbC
    have htr := transversal_of_free_subset hfree hlone
    rw [card_map] at htr
    omega
  have htri_eq : (G'.cliqueFinset 3).card = ((G.cliqueFinset 3).filter fun T => Disjoint T C).card := by
    apply Finset.card_bij (fun T _ => T.map emb)
    · intro T hT
      rw [mem_cliqueFinset_iff] at hT
      rw [mem_filter, mem_cliqueFinset_iff]
      refine ⟨⟨?_, by rw [card_map, hT.2]⟩, ?_⟩
      · intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
        exact hT.1 ha hb (fun h => hxy (congrArg emb h))
      · rw [Finset.disjoint_left]
        intro x hx hxC
        obtain ⟨a, _, rfl⟩ := mem_map.mp hx
        exact (e a).property hxC
    · intro T1 _ T2 _ hEq
      ext a
      have := congrArg (fun S => emb a ∈ S) hEq
      simpa [mem_map] using this
    · intro T hT
      obtain ⟨hTcl, hTdisj⟩ := mem_filter.mp hT
      rw [mem_cliqueFinset_iff] at hTcl
      have hnotC : ∀ x ∈ T, x ∉ C := fun x hx hxC => (Finset.disjoint_left.mp hTdisj) hx hxC
      let T' : Finset (Fin m) := univ.filter (fun i => emb i ∈ T)
      have hmap_eq : T'.map emb = T := by
        ext x
        simp only [T', mem_map, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx
          refine ⟨e.symm ⟨x, hnotC x hx⟩, ?_, ?_⟩
          · change (e (e.symm ⟨x, hnotC x hx⟩)).val ∈ T; simpa using hx
          · change (e (e.symm ⟨x, hnotC x hx⟩)).val = x; simp
      refine ⟨T', ?_, hmap_eq⟩
      rw [mem_cliqueFinset_iff]
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        exact hTcl.1 (mem_filter.mp ha).2 (mem_filter.mp hb).2 (fun h => hab (emb.injective h))
      · have := congrArg Finset.card hmap_eq
        rw [card_map, hTcl.2] at this
        exact this
  have hl := hkns m0 t0 hm0_3 (by omega) ht0_ok
  rw [← htri_eq] at hl
  have hsix := six_mul_choose_three m
  have hlow : m * (m_min - 1) * (m_min - 2) ≤ 6 * m.choose 3 := by
    rw [hsix]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left m (by omega)) (by omega)
  have htri : tri_lb * m < 3 * (G'.cliqueFinset 3).card := by
    have hm_pos : 0 < m := by omega
    have hmul : 2 * m0.choose 3 * (tri_lb * m) < 2 * m0.choose 3 * (3 * (G'.cliqueFinset 3).card) := by
      have h1 : t0 * (m * (m_min - 1) * (m_min - 2)) ≤ 6 * m0.choose 3 * (G'.cliqueFinset 3).card := by
        calc t0 * (m * (m_min - 1) * (m_min - 2))
            ≤ t0 * (6 * m.choose 3) := Nat.mul_le_mul_left t0 hlow
          _ = 6 * (t0 * m.choose 3) := by ring
          _ ≤ 6 * (m0.choose 3 * (G'.cliqueFinset 3).card) := Nat.mul_le_mul_left 6 hl
          _ = 6 * m0.choose 3 * (G'.cliqueFinset 3).card := by ring
      have h2 : 2 * m0.choose 3 * tri_lb * m < t0 * (m_min - 1) * (m_min - 2) * m :=
        Nat.mul_lt_mul_of_pos_right hnum hm_pos
      linarith
    exact Nat.lt_of_mul_lt_mul_left hmul
  obtain ⟨v, hv⟩ := exists_vertex_link_ge tri_lb htri
  have hwb := weighted_bound_tight hh hG'_4 hG'_deg hG'_cap v
  let T := ∑ y ∈ univ.filter (G'.Adj v), ((univ.filter (G'.Adj v)).filter (G'.Adj y)).card
  have hT_ge : 2 * (tri_lb + 1) ≤ T := by convert hv
  have hwb' : 4 * m + T ≤ (h + 1) * (h + 1) := by convert hwb
  omega

end LocalTriangleUniv


end

open Finset SimpleGraph
open scoped Classical

/-- Residual lone-edge `K_4`-free graphs at `Erdos151.H n = 21` squeezed to `121 ≤ n ≤ 173`
(`n ≤ 120` closed by `G120` `R(3,21) ≥ 121`, `174 ≤ n ≤ 196` closed by `R(3,22) ≤ 174`),
carrying the sharpened cover bound `n - 108 ≤ C.card`. -/
def H1 : Prop :=
  ∀ (n : ℕ), Erdos151.H n = 21 → 121 ≤ n → n ≤ 173 → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 21) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    (∀ x y, G.Adj x y → ∀ S : Finset (Fin n),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < 21) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = 21 → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      n - 108 ≤ C.card ∧
      (∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card →
        (∀ t, 20 * m0 ≤ 27 * 20 + 6 * t → t0 ≤ t) →
        t0 * (n - C.card).choose 3 ≤
          m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card)) →
    cliqueTransversalNumber G ≤ n - 21

/-- Residual infinite lone-edge tail `22 ≤ Erdos151.H n`, permanently armed with Shearer's 1983
asymptotic bound `(n : ℝ) * (H * log H - H + 1) ≤ H * (H - 1)^2` (`O(H^2 / log H)`) AND the
universal `G[Cᶜ]` local-triangle cover bounds `4 * (n - |C|) ≤ H^2 + H + 2` and
`∀ v ∉ C, 4 * (n - |C|) + T_{G[Cᶜ]}(v) ≤ (H + 1)^2`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 22 ≤ Erdos151.H n →
    (n : ℝ) * ((Erdos151.H n : ℝ) * Real.log (Erdos151.H n : ℝ) - (Erdos151.H n : ℝ) + 1) ≤
      (Erdos151.H n : ℝ) * ((Erdos151.H n : ℝ) - 1) ^ 2 →
    ∀ (G : SimpleGraph (Fin n)),
      G.CliqueFree 4 →
      (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
      (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
      (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
      (∀ x y, G.Adj x y → ∀ S : Finset (Fin n),
        (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                  (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
        (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
        S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < Erdos151.H n) →
      (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
        ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
      (Erdos151.H (n - 1) = Erdos151.H n → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
        ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
          G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
      (∀ C : Finset (Fin n),
        (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
        (4 * (n - C.card) ≤ Erdos151.H n * Erdos151.H n + Erdos151.H n + 2) ∧
        (∀ v ∉ C, 4 * (n - C.card) +
          (∑ y ∈ Cᶜ.filter (G.Adj v), ((Cᶜ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
          (Erdos151.H n + 1) * (Erdos151.H n + 1)) ∧
        (∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card →
          (∀ t, 20 * m0 ≤ 27 * (Erdos151.H n - 1) + 6 * t → t0 ≤ t) →
          t0 * (n - C.card).choose 3 ≤
            m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card)) →
      cliqueTransversalNumber G ≤ n - Erdos151.H n

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h21 hge22 n hH21 _hquad G h4 hdeg hcod hHasLone hbip hfolk htau2 hcov
  by_cases hEq21 : Erdos151.H n = 21
  · have h121 := R321Witness.R321_ge_121 hEq21
    by_cases hge174 : 174 ≤ n
    · have h22 := RamseyWeight151Even.threshold22 hge174
      omega
    · by_contra hfail
      have hd21 : ∀ v, (univ.filter (G.Adj v)).card < 21 := fun v => by have := hdeg v; omega
      have hfail21 : ¬ cliqueTransversalNumber G ≤ n - 21 := by simpa [hEq21] using hfail
      have hcov' : ∀ C : Finset (Fin n),
          (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
          n - 108 ≤ C.card ∧
          (∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card →
            (∀ t, 20 * m0 ≤ 27 * 20 + 6 * t → t0 ≤ t) →
            t0 * (n - C.card).choose 3 ≤
              m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card) := fun C hC => by
        obtain ⟨hkns0, _⟩ := hcov C hC
        have hkns : ∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card →
            (∀ t, 20 * m0 ≤ 27 * 20 + 6 * t → t0 ≤ t) →
            t0 * (n - C.card).choose 3 ≤
              m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card := by
          simpa [hEq21] using hkns0
        have h108 := LocalTriangleUniv.cover_kns_close (h := 21) (m0 := 37) (t0 := 34) (tri_lb := 25) (m_min := 109)
          (by decide) h4 hd21 hfail21 C hC hkns (by decide) (by decide) (fun t ht => by omega) (by decide) (by decide)
        exact ⟨h108, hkns⟩
      have hbip21 : ∀ x y, G.Adj x y → ∀ S : Finset (Fin n),
          (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                    (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
          (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
          S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < 21 := by
        simpa [hEq21] using hbip
      have htau21 : Erdos151.H (n - 1) = 21 → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
          ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
            G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c := by
        simpa [hEq21] using htau2
      exact hfail21 (h21 n hEq21 h121 (by omega) G h4 hd21 hcod hHasLone hbip21 hfolk htau21 hcov')
  · have hH22 : 22 ≤ Erdos151.H n := by omega
    have hshearer : (n : ℝ) * ((Erdos151.H n : ℝ) * Real.log (Erdos151.H n : ℝ) - (Erdos151.H n : ℝ) + 1) ≤
        (Erdos151.H n : ℝ) * ((Erdos151.H n : ℝ) - 1) ^ 2 := by
      by_contra! hlt
      have hge := Shearer1983.shearer_H_ge (n := n) (k := Erdos151.H n + 1) (by omega) (by simpa using hlt)
      omega
    by_contra hfail
    have hcov' : ∀ C : Finset (Fin n),
        (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
        (4 * (n - C.card) ≤ Erdos151.H n * Erdos151.H n + Erdos151.H n + 2) ∧
        (∀ v ∉ C, 4 * (n - C.card) +
          (∑ y ∈ Cᶜ.filter (G.Adj v), ((Cᶜ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
          (Erdos151.H n + 1) * (Erdos151.H n + 1)) ∧
        (∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card →
          (∀ t, 20 * m0 ≤ 27 * (Erdos151.H n - 1) + 6 * t → t0 ≤ t) →
          t0 * (n - C.card).choose 3 ≤
            m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card) := fun C hC => by
      obtain ⟨hkns, _⟩ := hcov C hC
      obtain ⟨h4m, hwt⟩ := LocalTriangleUniv.cover_transfer_universal (by omega) h4 hdeg hfail C hC
      exact ⟨h4m, hwt, hkns⟩
    exact hfail (hge22 n hH22 hshearer G h4 hdeg hcod hHasLone hbip hfolk htau2 hcov')

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
