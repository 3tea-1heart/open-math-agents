import OMAReductions.R_mo_423365_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Compute the moments by integrating on the positive half-line and
reflecting. The possible singularity at zero is integrable for ρ > -1. -/

open MeasureTheory Set Real OMA.S_mo_423365
open scoped Pointwise

theorem OMA.solution : OMA.R_mo_423365_R1.H1 := by
  intro ρ hρ i j
  let k := i+j
  let s := ρ + (k : ℝ)
  let f := fun x : ℝ => x ^ k * weight ρ x
  have hs : -1 < s := by
    have : 0 ≤ (k : ℝ) := by positivity
    unfold s
    linarith
  have fe : EqOn f (fun x : ℝ => x ^ s * exp (-(2*x))) (Ioi 0) := by
    intro x hx
    have hx' : 0 < x := hx
    dsimp only [f, weight, s]
    rw [abs_of_pos hx', rpow_add hx', rpow_natCast, neg_mul]
    change x ^ k * (x ^ ρ * exp (-(2*x))) = x ^ ρ * x ^ k * exp (-(2*x))
    ring
  have pos : IntegrableOn f (Ioi 0) := by
    refine IntegrableOn.congr_fun ?_ fe.symm measurableSet_Ioi
    simpa only [rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow hs (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (0 : ℝ) < 2))
  have reflect (x : ℝ) : f (-x) = (-1 : ℝ)^k * f x := by
    unfold f weight
    rw [abs_neg, neg_pow, mul_assoc]
  have hf : Integrable f := by
    rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
      integrableOn_Ici_iff_integrableOn_Ioi]
    refine ⟨?_, pos⟩
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simp only [Function.comp_def, neg_preimage, neg_Iio, neg_zero, reflect]
    exact Integrable.const_mul pos _
  have moment : (∫ x in Ioi (0 : ℝ), f x) = (1 / 2 : ℝ)^(s+1) * Gamma (s+1) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fe]
    simpa only [add_sub_cancel_right] using
      (integral_rpow_mul_exp_neg_mul_Ioi (show 0 < s + 1 by linarith) (show (0 : ℝ) < 2 by norm_num))
  have neg : (∫ x in Iic (0 : ℝ), f x) = (-1 : ℝ)^k * ∫ x in Ioi (0 : ℝ), f x := by
    simpa only [neg_zero, reflect, integral_const_mul] using (integral_comp_neg_Ioi 0 f).symm
  simp only [← pow_add]
  refine ⟨hf, ?_⟩
  change (∫ x, f x) = if Even k then Gamma (s+1) / (2 : ℝ)^s else 0
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi hf, compl_Ioi, neg, moment]
  split
  · next h =>
    rw [h.neg_one_pow, one_mul, div_rpow (by norm_num) (by norm_num),
      one_rpow, rpow_add (by norm_num), rpow_one]
    have hp : (0 : ℝ) < 2 ^ s := by positivity
    field_simp
    <;> ring
  · next h => rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; ring
