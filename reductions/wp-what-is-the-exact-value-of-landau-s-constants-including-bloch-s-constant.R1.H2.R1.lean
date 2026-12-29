import OMAReductions.R_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant_R1
import Mathlib

/-!
# Landau's constant: extremal map, classical range, and the open window

Write `Λ = Γ(1/3) Γ(5/6) / Γ(1/6)` for Rademacher's value. The equality `L = Λ` splits into the
two inequalities, and both are unfolded from the `ℝ≥0∞`-valued infimum/supremum to statements
about single maps and single disks.

* Upper bound. `L ≤ Λ` follows from one normalized map all of whose image disks have radius at
  most `Λ` (`H1`). Rademacher's covering map of the disk onto the plane minus a hexagonal
  lattice is such a map.
* Lower bound. It suffices to cover a disk of every radius `r < Λ`, and only for maps with
  `f 0 = 0` that are holomorphic on a disk of radius `R > 1`. Given a general normalized `f`,
  the map `g z = (f (ρ z) - f 0) / ρ`, with `ρ = r / r'` and `r < r' < Λ`, is normalized, vanishes
  at `0` and is holomorphic on the disk of radius `1 / ρ > 1`. A disk of radius `r'` in the image
  of `g` is carried by `w ↦ f 0 + ρ w` onto a disk of radius `r` in the image of `f`.
  The radius range is split at `1 / 2`: `H2` is the classical range (Landau's constant is at
  least `1 / 2`), and `H3` is the open window from `1 / 2` up to `Λ`.
-/

namespace OMA.R_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant_R1_H2_R1

open OMA.S_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant
open Metric

/-- Rescaling `g z = (f (ρ z) - f 0) / ρ` with `ρ = r / r'`: a disk of radius `r'` in the image
of the unit disk under `g` gives a disk of radius `r` in the image under `f`. -/
private theorem rescale (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1)) (hd : deriv f 0 = 1)
    (r r' : ℝ) (hr : 0 < r) (hrr : r < r')
    (H : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 (r' / r)) → g 0 = 0 → deriv g 0 = 1 →
      ∃ c : ℂ, ball c r' ⊆ g '' ball 0 1) :
    ∃ c : ℂ, ball c r ⊆ f '' ball 0 1 := by
  have hr' : 0 < r' := hr.trans hrr
  set ρ : ℝ := r / r' with hρ_def
  have hρ0 : 0 < ρ := div_pos hr hr'
  have hρ1 : ρ < 1 := (div_lt_one hr').mpr hrr
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  have hR : r' / r = ρ⁻¹ := by rw [hρ_def, inv_div]
  set g : ℂ → ℂ := fun z => (f ((ρ : ℂ) * z) - f 0) / (ρ : ℂ) with hg_def
  have hmaps : Set.MapsTo (fun z : ℂ => (ρ : ℂ) * z) (ball 0 (r' / r)) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [hR] at hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    calc ρ * ‖z‖ < ρ * ρ⁻¹ := mul_lt_mul_of_pos_left hz hρ0
      _ = 1 := mul_inv_cancel₀ hρ0.ne'
  have hgd : DifferentiableOn ℂ g (ball 0 (r' / r)) := by
    have : DifferentiableOn ℂ (fun z : ℂ => f ((ρ : ℂ) * z)) (ball 0 (r' / r)) :=
      hf.comp ((differentiable_id.const_mul (ρ : ℂ)).differentiableOn) hmaps
    exact (this.sub_const _).div_const _
  have hg0 : g 0 = 0 := by simp [hg_def]
  have hf0 : DifferentiableAt ℂ f 0 :=
    hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hgd0 : deriv g 0 = 1 := by
    have h1 : HasDerivAt (fun z : ℂ => (ρ : ℂ) * z) ((ρ : ℂ) * 1) 0 :=
      (hasDerivAt_id (0 : ℂ)).const_mul (ρ : ℂ)
    have h2 : HasDerivAt f (deriv f ((ρ : ℂ) * 0)) ((ρ : ℂ) * 0) := by
      rw [mul_zero]; exact hf0.hasDerivAt
    have h3 : HasDerivAt g (deriv f ((ρ : ℂ) * 0) * ((ρ : ℂ) * 1) / (ρ : ℂ)) 0 :=
      ((h2.comp (0 : ℂ) h1).sub_const (f 0)).div_const (ρ : ℂ)
    rw [h3.deriv, mul_zero, hd]
    field_simp
  obtain ⟨c, hc⟩ := H g hgd hg0 hgd0
  refine ⟨f 0 + (ρ : ℂ) * c, ?_⟩
  intro w hw
  have hu : (w - f 0) / (ρ : ℂ) ∈ ball c r' := by
    rw [mem_ball, dist_eq_norm] at hw ⊢
    have : (w - f 0) / (ρ : ℂ) - c = (w - (f 0 + (ρ : ℂ) * c)) / (ρ : ℂ) := by
      field_simp
      ring
    rw [this, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ0.le, div_lt_iff₀ hρ0,
      hρ_def, mul_div_cancel₀ _ hr'.ne']
    exact hw
  obtain ⟨z, hz, hgz⟩ := hc hu
  refine ⟨(ρ : ℂ) * z, ?_, ?_⟩
  · rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    calc ρ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hρ1.le (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hz
  · simp only [hg_def] at hgz
    rw [div_eq_div_iff hρc hρc] at hgz
    have := mul_right_cancel₀ hρc hgz
    linear_combination this

/-- Rademacher's extremal map: a normalized map all of whose image disks have radius at most
`Γ(1/3) Γ(5/6) / Γ(1/6)`. -/
def H1 : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) ∧ deriv f 0 = 1 ∧
    ∀ (c : ℂ) (r : ℝ), 0 < r → Metric.ball c r ⊆ f '' Metric.ball 0 1 →
      r ≤ Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6)

/-- The classical range: radii below `1 / 2`, for maps with `f 0 = 0`, `f' 0 = 1` that are
holomorphic beyond the closed unit disk. -/
def H2 : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 / 2 →
    ∀ R : ℝ, 1 < R → ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 R) → f 0 = 0 →
      deriv f 0 = 1 → ∃ c : ℂ, Metric.ball c r ⊆ f '' Metric.ball 0 1

/-- The open window from `1 / 2` up to Rademacher's value, for maps with `f 0 = 0`, `f' 0 = 1`
that are holomorphic beyond the closed unit disk. -/
def H3 : Prop :=
  ∀ r : ℝ, 1 / 2 ≤ r → r < Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6) →
    ∀ R : ℝ, 1 < R → ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 R) → f 0 = 0 →
      deriv f 0 = 1 → ∃ c : ℂ, Metric.ball c r ⊆ f '' Metric.ball 0 1

/-- Every normalized map covers a disk of each radius below Rademacher's value. -/
theorem covers (h2 : H2) (h3 : H3) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hd : deriv f 0 = 1) (r : ℝ) (hr : 0 < r)
    (hrΛ : r < Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6)) :
    ∃ c : ℂ, ball c r ⊆ f '' ball 0 1 := by
  by_cases hc : r < 1 / 2
  · refine rescale f hf hd r ((r + 1 / 2) / 2) hr (by linarith) ?_
    intro g hg hg0 hgd
    exact h2 _ (by linarith) (by linarith) _ ((one_lt_div hr).mpr (by linarith)) g hg hg0 hgd
  · rw [not_lt] at hc
    refine rescale f hf hd r ((r + Real.Gamma (1 / 3) * Real.Gamma (5 / 6) /
      Real.Gamma (1 / 6)) / 2) hr (by linarith) ?_
    intro g hg hg0 hgd
    exact h3 _ (by linarith) (by linarith) _ ((one_lt_div hr).mpr (by linarith)) g hg hg0 hgd

theorem main : H1 → H2 → H3 →
    OMA.R_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant_R1.H2 := by
  intro h1 h2 h3
  show L = ENNReal.ofReal (Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6))
  apply le_antisymm
  · obtain ⟨f, hf, hd, hbd⟩ := h1
    refine (iInf₂_le f ⟨hf, hd⟩).trans ?_
    refine iSup₂_le fun r hr => ?_
    obtain ⟨c, hc⟩ := hr
    rcases le_or_gt r 0 with h | h
    · rw [ENNReal.ofReal_of_nonpos h]
      exact bot_le
    · exact ENNReal.ofReal_le_ofReal (hbd c r h hc)
  · refine le_iInf₂ fun f hfn => ?_
    obtain ⟨hf, hd⟩ := hfn
    refine le_of_forall_lt fun a ha => ?_
    have hat : a ≠ ⊤ := ne_top_of_lt ha
    have hΛ : a.toReal < Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6) := by
      have := ENNReal.toReal_lt_of_lt_ofReal ha
      exact this
    set Λ := Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6) with hΛ_def
    have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
    set r : ℝ := (a.toReal + Λ) / 2 with hr_def
    have hr0 : 0 < r := by rw [hr_def]; linarith
    have hrΛ : r < Λ := by rw [hr_def]; linarith
    have har : a.toReal < r := by rw [hr_def]; linarith
    obtain ⟨c, hc⟩ := covers h2 h3 f hf hd r hr0 hrΛ
    calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal hat).symm
      _ < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff hr0).mpr har
      _ ≤ landauRadius f := le_iSup₂_of_le r ⟨c, hc⟩ le_rfl

end OMA.R_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant_R1_H2_R1
