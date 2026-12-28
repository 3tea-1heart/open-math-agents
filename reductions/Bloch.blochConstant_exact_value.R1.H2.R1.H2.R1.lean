import OMAReductions.R_Bloch_blochConstant_exact_value_R1_H2_R1
import Mathlib

/-!
# Rescaling reduction of the Ahlfors–Grunsky Bloch lower bound

A normalized map `f` (holomorphic on the unit disk, `f 0 = 0`, `deriv f 0 = 1`) is rescaled to
`g z = f (r z) / r` with `r = B / B' < 1`. Then `g` is again normalized and holomorphic on the
larger disk of radius `B' / B > 1`, and every schlicht disk of radius `B'` of `g` in the unit disk
is carried by `z ↦ r z` to a schlicht disk of radius `r B' = B` of `f` in the unit disk.
Since the target radius bound is strict, a slightly larger radius `B'` is always available, so it
suffices to treat maps holomorphic on a neighbourhood of the closed unit disk. The radius range is
split at Ahlfors' value `√3 / 4`: `H1` is the classical range covered by Ahlfors' theorem, `H2`
is the open window up to the Ahlfors–Grunsky constant.
-/

namespace OMA.R_Bloch_blochConstant_exact_value_R1_H2_R1_H2_R1

open Metric

/-- Rescaling `g z = f (r z) / r` with `r = B / B'` turns a schlicht disk of radius `B'`
for `g` into a schlicht disk of radius `B` for `f`. -/
private theorem rescale (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1)) (h0 : f 0 = 0)
    (hd : deriv f 0 = 1) (B B' : ℝ) (hB : 0 < B) (hBB : B < B')
    (H : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 (B' / B)) → g 0 = 0 → deriv g 0 = 1 →
      ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, g '' S = ball x B' ∧ Set.InjOn g S) :
    ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ Set.InjOn f S := by
  have hB' : 0 < B' := hB.trans hBB
  set r : ℝ := B / B' with hr_def
  have hr0 : 0 < r := div_pos hB hB'
  have hr1 : r < 1 := (div_lt_one hB').mpr hBB
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hR : B' / B = r⁻¹ := by rw [hr_def, inv_div]
  set g : ℂ → ℂ := fun z => f ((r : ℂ) * z) / (r : ℂ) with hg_def
  -- `g` is holomorphic on the larger disk
  have hmaps : Set.MapsTo (fun z : ℂ => (r : ℂ) * z) (ball 0 (B' / B)) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [hR] at hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    calc r * ‖z‖ < r * r⁻¹ := mul_lt_mul_of_pos_left hz hr0
      _ = 1 := mul_inv_cancel₀ hr0.ne'
  have hgd : DifferentiableOn ℂ g (ball 0 (B' / B)) := by
    have : DifferentiableOn ℂ (fun z : ℂ => f ((r : ℂ) * z)) (ball 0 (B' / B)) :=
      hf.comp ((differentiable_id.const_mul (r : ℂ)).differentiableOn) hmaps
    exact this.div_const _
  have hg0 : g 0 = 0 := by simp [hg_def, h0]
  have hf0 : DifferentiableAt ℂ f 0 :=
    hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hgd0 : deriv g 0 = 1 := by
    have h1 : HasDerivAt (fun z : ℂ => (r : ℂ) * z) ((r : ℂ) * 1) 0 :=
      (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)
    have h2 : HasDerivAt f (deriv f ((r : ℂ) * 0)) ((r : ℂ) * 0) := by
      rw [mul_zero]; exact hf0.hasDerivAt
    have h3 : HasDerivAt g (deriv f ((r : ℂ) * 0) * ((r : ℂ) * 1) / (r : ℂ)) 0 :=
      (h2.comp (0 : ℂ) h1).div_const (r : ℂ)
    rw [h3.deriv, mul_zero, hd]
    field_simp
  obtain ⟨S, hSo, hSb, x, himg, hinj⟩ := H g hgd hg0 hgd0
  refine ⟨(fun z : ℂ => (r : ℂ) * z) '' S, ?_, ?_, (r : ℂ) * x, ?_, ?_⟩
  · exact (Homeomorph.mulLeft₀ (r : ℂ) hrc).isOpenMap S hSo
  · rintro _ ⟨s, hs, rfl⟩
    have hs1 := hSb hs
    rw [mem_ball_zero_iff] at hs1 ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    calc r * ‖s‖ ≤ 1 * ‖s‖ := mul_le_mul_of_nonneg_right hr1.le (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hs1
  · have hfg : ∀ s, f ((r : ℂ) * s) = (r : ℂ) * g s := by
      intro s
      simp only [hg_def]
      field_simp
    calc f '' ((fun z : ℂ => (r : ℂ) * z) '' S)
        = (fun z : ℂ => (r : ℂ) * z) '' (g '' S) := by
          rw [Set.image_image, Set.image_image]
          exact Set.image_congr (fun s _ => hfg s)
      _ = (fun z : ℂ => (r : ℂ) * z) '' ball x B' := by rw [himg]
      _ = ball ((r : ℂ) * x) B := by
          have := smul_ball hrc x B'
          simp only [smul_eq_mul] at this
          rw [← Set.image_smul] at this
          simp only [smul_eq_mul] at this
          rw [this, Complex.norm_real, Real.norm_of_nonneg hr0.le, hr_def,
            div_mul_cancel₀ _ hB'.ne']
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have : g a = g b := by
      simp only [hg_def]
      simp only at hab
      rw [hab]
    rw [hinj ha hb this]

/-- Ahlfors' range: radii below `√3 / 4`, for maps holomorphic beyond the closed unit disk. -/
def H1 : Prop :=
  ∀ B : ℝ, 0 < B → B < Real.sqrt 3 / 4 →
    ∀ R : ℝ, 1 < R → ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 R) → f 0 = 0 →
      deriv f 0 = 1 →
      ∃ S, IsOpen S ∧ S ⊆ Metric.ball 0 1 ∧ ∃ x, f '' S = Metric.ball x B ∧ Set.InjOn f S

/-- The open window from `√3 / 4` up to the Ahlfors–Grunsky constant, for maps holomorphic
beyond the closed unit disk. -/
def H2 : Prop :=
  ∀ B : ℝ, Real.sqrt 3 / 4 ≤ B →
    B < Real.Gamma (1 / 3) * Real.Gamma (11 / 12) /
      (Real.Gamma (1 / 4) * Real.sqrt (1 + Real.sqrt 3)) →
    ∀ R : ℝ, 1 < R → ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 R) → f 0 = 0 →
      deriv f 0 = 1 →
      ∃ S, IsOpen S ∧ S ⊆ Metric.ball 0 1 ∧ ∃ x, f '' S = Metric.ball x B ∧ Set.InjOn f S

theorem main : H1 → H2 → OMA.R_Bloch_blochConstant_exact_value_R1_H2_R1.H2 := by
  intro h1 h2 B hB hBAG f hf h0 hd
  have hs : 0 < Real.sqrt 3 / 4 := by positivity
  by_cases hc : B < Real.sqrt 3 / 4
  · refine rescale f hf h0 hd B ((B + Real.sqrt 3 / 4) / 2) hB (by linarith) ?_
    intro g hg hg0 hgd
    exact h1 _ (by linarith) (by linarith) _ ((one_lt_div hB).mpr (by linarith)) g hg hg0 hgd
  · rw [not_lt] at hc
    refine rescale f hf h0 hd B ((B + Real.Gamma (1 / 3) * Real.Gamma (11 / 12) /
      (Real.Gamma (1 / 4) * Real.sqrt (1 + Real.sqrt 3))) / 2) hB (by linarith) ?_
    intro g hg hg0 hgd
    exact h2 _ (by linarith) (by linarith) _ ((one_lt_div hB).mpr (by linarith)) g hg hg0 hgd

end OMA.R_Bloch_blochConstant_exact_value_R1_H2_R1_H2_R1
