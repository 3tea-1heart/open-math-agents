import OMAStatements.S_threefold_riesz_projection_interpolation_inequality_p_0102
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_threefold_riesz_projection_interpolation_inequality_p_0102

namespace OMA.R_threefold_riesz_projection_interpolation_inequality_p_0102_R1

private theorem Lp_nonneg (r : ℝ) (f : (Fin 3 → ℝ) → ℂ) : 0 ≤ Lp r f := by
  unfold OMA.S_threefold_riesz_projection_interpolation_inequality_p_0102.Lp
  exact Real.rpow_nonneg (MeasureTheory.integral_nonneg fun x => by positivity) _

private theorem interp_weight {s r q : ℝ} (hs : 0 < s) (hsr : s < r) (hrq : r < q) :
    let w := (1 / r - 1 / q) / (1 / s - 1 / q)
    0 < w ∧ w < 1 ∧ 1 / r = w / s + (1 - w) / q := by
  have hr : 0 < r := hs.trans hsr
  have hq : 0 < q := hr.trans hrq
  have hqr : 1 / q < 1 / r := one_div_lt_one_div_of_lt hr hrq
  have hrs : 1 / r < 1 / s := one_div_lt_one_div_of_lt hs hsr
  have hgap : 0 < 1 / s - 1 / q := by linarith
  dsimp
  refine ⟨div_pos (sub_pos.mpr hqr) hgap, (div_lt_one hgap).2 (by linarith), ?_⟩
  have hCancel := div_mul_cancel₀ (1 / r - 1 / q) hgap.ne'
  calc
    1 / r = ((1 / r - 1 / q) / (1 / s - 1 / q)) * (1 / s - 1 / q) + 1 / q := by
      rw [hCancel]
      ring
    _ = _ := by ring

private theorem extend_midpoint {A X Y Z W D u v θ : ℝ}
    (hA : 0 ≤ A) (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hD : 0 < D)
    (hu : u < 1) (hv : 0 < v) (hv1 : v < 1) (hθ : 0 < θ)
    (hweight : v = (2 - u) * θ)
    (hmid : X ^ (2 : ℕ) ≤ D * A * Y)
    (hY : Y ≤ X ^ u * Z ^ (1 - u))
    (hW : W ≤ X ^ v * Z ^ (1 - v)) :
    W ≤ D ^ θ * A ^ θ * Z ^ (1 - θ) := by
  rcases hX.eq_or_lt with rfl | hXpos
  · rw [Real.zero_rpow hv.ne', zero_mul] at hW
    exact hW.trans (by positivity)
  have hcancel : X ^ (2 - u) ≤ D * A * Z ^ (1 - u) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hXpos u)
    rw [← Real.rpow_add hXpos, sub_add_cancel, Real.rpow_two]
    calc
      X ^ (2 : ℕ) ≤ D * A * Y := hmid
      _ ≤ D * A * (X ^ u * Z ^ (1 - u)) := mul_le_mul_of_nonneg_left hY (by positivity)
      _ = D * A * Z ^ (1 - u) * X ^ u := by ring
  have hexp := Real.rpow_le_rpow (Real.rpow_nonneg hX _) hcancel hθ.le
  rw [← Real.rpow_mul hX, ← hweight, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hD.le hA, ← Real.rpow_mul hZ] at hexp
  calc
    W ≤ X ^ v * Z ^ (1 - v) := hW
    _ ≤ (D ^ θ * A ^ θ * Z ^ ((1 - u) * θ)) * Z ^ (1 - v) :=
      mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = D ^ θ * A ^ θ * Z ^ (1 - θ) := by
      rw [mul_assoc (D ^ θ * A ^ θ), ← Real.rpow_add_of_nonneg hZ
        (mul_nonneg (sub_nonneg.mpr hu.le) hθ.le) (sub_nonneg.mpr hv1.le)]
      congr 2
      rw [hweight]
      ring

def H1 : Prop :=
  ∀ {s p q w : ℝ}, 0 < s → 0 < p → 0 < q → 0 ≤ w → w ≤ 1 →
    1 / p = w / s + (1 - w) / q →
    ∀ c : (Fin 3 → ℤ) →₀ ℂ,
      Lp p (poly c) ≤ Lp s (poly c) ^ w * Lp q (poly c) ^ (1 - w)

-- It suffices to test upper exponents approaching one and only their
-- harmonic midpoints with one. Squaring removes both endpoint fractional
-- powers. Thus this step asks only for a bilinear bound at explicit pairs
-- with upper exponent at most two and no choice of interpolation weight.
def H2 : Prop :=
  ∀ n : ℕ,
    let q : ℝ := 1 + 1 / ((n : ℝ) + 1)
    let p : ℝ := 2 / (1 + 1 / q)
    ∃ D : ℝ, 0 < D ∧ ∀ c : (Fin 3 → ℤ) →₀ ℂ,
      Lp p (poly (K c)) ^ (2 : ℕ) ≤ D * Lp 1 (poly c) * Lp q (poly (K c))

theorem main : H1 → H2 → type_of% @OMA.S_threefold_riesz_projection_interpolation_inequality_p_0102.main := by
  intro hInterp hMid p q θ hp hpq hθ
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hp0.trans hpq
  have hq1 : 1 < q := hp.trans hpq
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (p - 1))
  let t : ℝ := 1 + 1 / ((n : ℝ) + 1)
  let s : ℝ := 2 / (1 + 1 / t)
  have ht1 : 1 < t := by
    dsimp [t]
    have h : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have ht0 : 0 < t := by linarith
  have ht : t < p := by
    have hnm : 1 / (p - 1) < (n : ℝ) + 1 := by linarith
    have hinv := one_div_lt_one_div_of_lt (show 0 < 1 / (p - 1) by positivity) hnm
    rw [one_div_one_div] at hinv
    dsimp [t]
    linarith
  have hs0 : 0 < s := by
    change 0 < 2 / (1 + 1 / t)
    positivity
  have hrelation : 2 / s = 1 + 1 / t := by
    change 2 / (2 / (1 + 1 / t)) = _
    have hden : 0 < 1 + 1 / t := by positivity
    field_simp
  have htinv : 1 / t < 1 := by
    simpa using one_div_lt_one_div_of_lt zero_lt_one ht1
  have hst : s < t := by
    apply (one_div_lt_one_div ht0 hs0).mp
    have he : 2 * (1 / s) = 1 + 1 / t := by rw [← hrelation]; ring
    linarith
  let u := (1 / t - 1 / q) / (1 / s - 1 / q)
  let v := (1 / p - 1 / q) / (1 / s - 1 / q)
  obtain ⟨hu0, hu1, hu⟩ := interp_weight hs0 hst (ht.trans hpq)
  obtain ⟨hv0, hv1, hv⟩ := interp_weight hs0 (hst.trans ht) hpq
  change 0 < u at hu0
  change u < 1 at hu1
  change 1 / t = u / s + (1 - u) / q at hu
  change 0 < v at hv0
  change v < 1 at hv1
  change 1 / p = v / s + (1 - v) / q at hv
  have hgap : 0 < 1 / s - 1 / q :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hs0 (hst.trans (ht.trans hpq)))
  have hdiff : 1 / p - 1 / q = θ * (1 - 1 / q) := by
    rw [hθ]
    ring
  have hθ0 : 0 < θ := by
    have hqinv : 1 / q < 1 := by
      simpa using one_div_lt_one_div_of_lt zero_lt_one hq1
    have hprod : 0 < θ * (1 - 1 / q) := by
      rw [← hdiff]
      exact sub_pos.mpr (one_div_lt_one_div_of_lt hp0 hpq)
    exact pos_of_mul_pos_left hprod (sub_nonneg.mpr hqinv.le)
  have hw : v = (2 - u) * θ := by
    apply (mul_right_cancel₀ hgap.ne')
    have he : (2 - u) * (1 / s - 1 / q) = 1 - 1 / q := by
      simp only [div_eq_mul_inv, one_mul] at hu hrelation ⊢
      linarith
    calc
      v * (1 / s - 1 / q) = 1 / p - 1 / q := div_mul_cancel₀ _ hgap.ne'
      _ = θ * (1 - 1 / q) := hdiff
      _ = θ * ((2 - u) * (1 / s - 1 / q)) := by rw [he]
      _ = (2 - u) * θ * (1 / s - 1 / q) := by ring
  obtain ⟨D, hD, hDall⟩ := hMid n
  refine ⟨D ^ θ, Real.rpow_pos_of_pos hD θ, fun c => ?_⟩
  exact extend_midpoint (Lp_nonneg _ _) (Lp_nonneg _ _) (Lp_nonneg _ _) hD hu1 hv0 hv1 hθ0 hw
    (hDall c) (hInterp hs0 ht0 hq0 hu0.le hu1.le hu (K c))
    (hInterp hs0 hp0 hq0 hv0.le hv1.le hv (K c))

end OMA.R_threefold_riesz_projection_interpolation_inequality_p_0102_R1
