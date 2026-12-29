import OMAReductions.R_threefold_riesz_projection_interpolation_inequality_p_0102_R1
import Mathlib

-- Credit: @benfavre

-- Credit: @bigdegenenergy
open OMA.S_threefold_riesz_projection_interpolation_inequality_p_0102

open MeasureTheory
open scoped ENNReal

private abbrev Cube := Set.Icc (0 : Fin 3 → ℝ) 1
private noncomputable def cubeMeasure : Measure (Fin 3 → ℝ) := volume.restrict Cube

private noncomputable def moment (r : ℝ) (f : (Fin 3 → ℝ) → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ‖f x‖ₑ ^ r ∂cubeMeasure

private theorem moment_finite_real {r : ℝ} (hr : 0 < r) {f : (Fin 3 → ℝ) → ℂ}
    (hf : Continuous f) :
    moment r f = ENNReal.ofReal (∫ x in Cube, ‖f x‖ ^ r) := by
  have hc : Continuous (fun x => ‖f x‖ ^ r) := hf.norm.rpow_const (fun _ => Or.inr hr.le)
  have hi : Integrable (fun x => ‖f x‖ ^ r) cubeMeasure :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  change moment r f = ENNReal.ofReal (∫ x, ‖f x‖ ^ r ∂cubeMeasure)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => by positivity)]
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, ofReal_norm]

private theorem Lp_moment {r : ℝ} (hr : 0 < r) {f : (Fin 3 → ℝ) → ℂ}
    (hf : Continuous f) : Lp r f = (moment r f ^ (1 / r)).toReal := by
  rw [← ENNReal.toReal_rpow, moment_finite_real hr hf, ENNReal.toReal_ofReal]
  · rfl
  · exact integral_nonneg (fun x => by positivity)

private theorem poly_cont (c : (Fin 3 → ℤ) →₀ ℂ) : Continuous (poly c) := by
  unfold poly
  fun_prop

private theorem lp_convex {s p q w : ℝ} (hs : 0 < s) (hp : 0 < p) (hq : 0 < q)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (h : 1 / p = w / s + (1 - w) / q)
    {f : (Fin 3 → ℝ) → ℂ} (hf : Continuous f) :
    Lp p f ≤ Lp s f ^ w * Lp q f ^ (1 - w) := by
  let a := w / s * p
  let b := (1 - w) / q * p
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hab : a + b = 1 := by
    calc
      a + b = (w / s + (1 - w) / q) * p := by dsimp [a, b]; ring
      _ = 1 := by rw [← h, div_mul_cancel₀ 1 hp.ne']
  have hmoment : moment p f ≤ moment s f ^ a * moment q f ^ b := by
    have hHolder := ENNReal.lintegral_mul_norm_pow_le
      (μ := cubeMeasure) (hf.enorm.aemeasurable.pow_const s)
      (hf.enorm.aemeasurable.pow_const q) ha hb hab
    convert hHolder using 1 <;> try rfl
    apply lintegral_congr
    intro x
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hs.le ha) (mul_nonneg hq.le hb)]
    congr 1
    dsimp [a,b]
    field_simp
    ring
  have hh := ENNReal.rpow_le_rpow hmoment (by positivity : 0 ≤ 1 / p)
  have hfin : (moment s f ^ a * moment q f ^ b) ^ (1 / p) ≠ ∞ := by
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    apply ENNReal.mul_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg ha (by rw [moment_finite_real hs hf]; simp)
    · exact ENNReal.rpow_ne_top_of_nonneg hb (by rw [moment_finite_real hq hf]; simp)
  have hh' := ENNReal.toReal_mono hfin hh
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hh'
  have hea : a * (1 / p) = (1 / s) * w := by dsimp [a]; field_simp
  have heb : b * (1 / p) = (1 / q) * (1 - w) := by dsimp [b]; field_simp
  rw [hea, heb, ENNReal.rpow_mul, ENNReal.rpow_mul, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow (moment s f ^ (1 / s)) w,
    ← ENNReal.toReal_rpow (moment q f ^ (1 / q)) (1 - w),
    ← Lp_moment hs hf, ← Lp_moment hq hf,
    ← Lp_moment hp hf] at hh'
  exact hh'

theorem OMA.solution : OMA.R_threefold_riesz_projection_interpolation_inequality_p_0102_R1.H1 := by
  intro s p q w hs hp hq hw hw' h c
  exact lp_convex hs hp hq hw hw' h (poly_cont c)
