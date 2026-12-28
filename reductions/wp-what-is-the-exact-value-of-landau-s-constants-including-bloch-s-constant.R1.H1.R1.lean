import OMAReductions.R_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant_R1
import Mathlib

/-!
# Bloch's constant: extremal map, Ahlfors' range, and the open window

Write `β = Γ(1/3) Γ(11/12) / (√(√3 + 1) Γ(1/4))` for the Ahlfors–Grunsky value. The equality
`B = β` splits into the two inequalities. Both are unfolded from the `ℝ≥0∞`-valued
infimum/supremum to statements about single maps and single schlicht disks.

* Upper bound. `B ≤ β` follows from one normalized map all of whose schlicht disks have radius
  at most `β` (`H1`). The Ahlfors–Grunsky extremal map is such a map.
* Lower bound. It suffices to find a schlicht disk of every radius `r < β`, and only for maps
  with `f 0 = 0` that are holomorphic on a disk of radius `R > 1`. Given a general normalized
  `f`, the map `g z = (f (ρ z) - f 0) / ρ`, with `ρ = r / r'` and `r < r' < β`, is normalized,
  vanishes at `0` and is holomorphic on the disk of radius `1 / ρ > 1`. A schlicht disk of
  radius `r'` of `g` over an open `U` in the unit disk becomes a schlicht disk of radius `r` of
  `f` over `ρ U`.
  The radius range is split at Ahlfors' value `√3 / 4`: `H2` is the classical range (Ahlfors'
  theorem `B ≥ √3 / 4`), and `H3` is the open window from `√3 / 4` up to `β`.
-/

namespace OMA.R_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant_R1_H1_R1

open OMA.S_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant
open Metric

/-- Rescaling `g z = (f (ρ z) - f 0) / ρ` with `ρ = r / r'`: a schlicht disk of radius `r'` of
`g` gives a schlicht disk of radius `r` of `f`. -/
private theorem rescale (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1)) (hd : deriv f 0 = 1)
    (r r' : ℝ) (hr : 0 < r) (hrr : r < r')
    (H : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 (r' / r)) → g 0 = 0 → deriv g 0 = 1 →
      ∃ (U : Set ℂ) (c : ℂ), IsOpen U ∧ U ⊆ ball 0 1 ∧ Set.InjOn g U ∧ g '' U = ball c r') :
    ∃ (U : Set ℂ) (c : ℂ), IsOpen U ∧ U ⊆ ball 0 1 ∧ Set.InjOn f U ∧ f '' U = ball c r := by
  have hr' : 0 < r' := hr.trans hrr
  set ρ : ℝ := r / r' with hρ_def
  have hρ0 : 0 < ρ := div_pos hr hr'
  have hρ1 : ρ < 1 := (div_lt_one hr').mpr hrr
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  have hR : r' / r = ρ⁻¹ := by rw [hρ_def, inv_div]
  have hρr : ρ * r' = r := by rw [hρ_def, div_mul_cancel₀ _ hr'.ne']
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
  have hfg : ∀ s, f ((ρ : ℂ) * s) = f 0 + (ρ : ℂ) * g s := by
    intro s
    simp only [hg_def]
    field_simp
    ring
  obtain ⟨U, c, hUo, hUb, hinj, himg⟩ := H g hgd hg0 hgd0
  refine ⟨(fun z : ℂ => (ρ : ℂ) * z) '' U, f 0 + (ρ : ℂ) * c, ?_, ?_, ?_, ?_⟩
  · exact (Homeomorph.mulLeft₀ (ρ : ℂ) hρc).isOpenMap U hUo
  · rintro _ ⟨s, hs, rfl⟩
    have hs1 := hUb hs
    rw [mem_ball_zero_iff] at hs1 ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    calc ρ * ‖s‖ ≤ 1 * ‖s‖ := mul_le_mul_of_nonneg_right hρ1.le (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hs1
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have hab' : f 0 + (ρ : ℂ) * g a = f 0 + (ρ : ℂ) * g b := by
      rw [← hfg, ← hfg]; exact hab
    have : g a = g b := mul_left_cancel₀ hρc (add_left_cancel hab')
    simp only
    rw [hinj ha hb this]
  · ext w
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      have hgs : g s ∈ ball c r' := himg ▸ Set.mem_image_of_mem g hs
      rw [mem_ball, dist_eq_norm] at hgs ⊢
      rw [hfg s, show f 0 + (ρ : ℂ) * g s - (f 0 + (ρ : ℂ) * c) = (ρ : ℂ) * (g s - c) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, ← hρr]
      exact mul_lt_mul_of_pos_left hgs hρ0
    · intro hw
      have hu : (w - f 0) / (ρ : ℂ) ∈ ball c r' := by
        rw [mem_ball, dist_eq_norm] at hw ⊢
        have : (w - f 0) / (ρ : ℂ) - c = (w - (f 0 + (ρ : ℂ) * c)) / (ρ : ℂ) := by
          field_simp
          ring
        rw [this, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ0.le, div_lt_iff₀ hρ0,
          mul_comm r' ρ, hρr]
        exact hw
      rw [← himg] at hu
      obtain ⟨s, hs, hgs⟩ := hu
      refine ⟨(ρ : ℂ) * s, ⟨s, hs, rfl⟩, ?_⟩
      rw [hfg s, hgs]
      field_simp
      ring

/-- The Ahlfors–Grunsky extremal map: a normalized map all of whose schlicht disks have radius
at most `Γ(1/3) Γ(11/12) / (√(√3 + 1) Γ(1/4))`. -/
def H1 : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) ∧ deriv f 0 = 1 ∧
    ∀ (U : Set ℂ) (c : ℂ) (r : ℝ), 0 < r → IsOpen U → U ⊆ Metric.ball 0 1 → Set.InjOn f U →
      f '' U = Metric.ball c r →
      r ≤ Real.Gamma (1 / 3) * Real.Gamma (11 / 12) /
        (Real.sqrt (Real.sqrt 3 + 1) * Real.Gamma (1 / 4))

/-- Ahlfors' range: radii below `√3 / 4`, for maps with `f 0 = 0`, `f' 0 = 1` that are
holomorphic beyond the closed unit disk. -/
def H2 : Prop :=
  ∀ r : ℝ, 0 < r → r < Real.sqrt 3 / 4 →
    ∀ R : ℝ, 1 < R → ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 R) → f 0 = 0 →
      deriv f 0 = 1 → ∃ (U : Set ℂ) (c : ℂ), IsOpen U ∧ U ⊆ Metric.ball 0 1 ∧
        Set.InjOn f U ∧ f '' U = Metric.ball c r

/-- The open window from `√3 / 4` up to the Ahlfors–Grunsky value, for maps with `f 0 = 0`,
`f' 0 = 1` that are holomorphic beyond the closed unit disk. -/
def H3 : Prop :=
  ∀ r : ℝ, Real.sqrt 3 / 4 ≤ r →
    r < Real.Gamma (1 / 3) * Real.Gamma (11 / 12) /
      (Real.sqrt (Real.sqrt 3 + 1) * Real.Gamma (1 / 4)) →
    ∀ R : ℝ, 1 < R → ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 R) → f 0 = 0 →
      deriv f 0 = 1 → ∃ (U : Set ℂ) (c : ℂ), IsOpen U ∧ U ⊆ Metric.ball 0 1 ∧
        Set.InjOn f U ∧ f '' U = Metric.ball c r

/-- Every normalized map has a schlicht disk of each radius below the Ahlfors–Grunsky value. -/
theorem schlicht (h2 : H2) (h3 : H3) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hd : deriv f 0 = 1) (r : ℝ) (hr : 0 < r)
    (hrβ : r < Real.Gamma (1 / 3) * Real.Gamma (11 / 12) /
      (Real.sqrt (Real.sqrt 3 + 1) * Real.Gamma (1 / 4))) :
    ∃ (U : Set ℂ) (c : ℂ), IsOpen U ∧ U ⊆ ball 0 1 ∧ Set.InjOn f U ∧ f '' U = ball c r := by
  by_cases hc : r < Real.sqrt 3 / 4
  · refine rescale f hf hd r ((r + Real.sqrt 3 / 4) / 2) hr (by linarith) ?_
    intro g hg hg0 hgd
    exact h2 _ (by linarith) (by linarith) _ ((one_lt_div hr).mpr (by linarith)) g hg hg0 hgd
  · rw [not_lt] at hc
    refine rescale f hf hd r ((r + Real.Gamma (1 / 3) * Real.Gamma (11 / 12) /
      (Real.sqrt (Real.sqrt 3 + 1) * Real.Gamma (1 / 4))) / 2) hr (by linarith) ?_
    intro g hg hg0 hgd
    exact h3 _ (by linarith) (by linarith) _ ((one_lt_div hr).mpr (by linarith)) g hg hg0 hgd

theorem main : H1 → H2 → H3 →
    OMA.R_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant_R1.H1 := by
  intro h1 h2 h3
  show B = ENNReal.ofReal (Real.Gamma (1 / 3) * Real.Gamma (11 / 12) /
    (Real.sqrt (Real.sqrt 3 + 1) * Real.Gamma (1 / 4)))
  apply le_antisymm
  · obtain ⟨f, hf, hd, hbd⟩ := h1
    refine (iInf₂_le f ⟨hf, hd⟩).trans ?_
    refine iSup₂_le fun r hr => ?_
    obtain ⟨U, c, hUo, hUb, hinj, himg⟩ := hr
    rcases le_or_gt r 0 with h | h
    · rw [ENNReal.ofReal_of_nonpos h]
      exact bot_le
    · exact ENNReal.ofReal_le_ofReal (hbd U c r h hUo hUb hinj himg)
  · refine le_iInf₂ fun f hfn => ?_
    obtain ⟨hf, hd⟩ := hfn
    refine le_of_forall_lt fun a ha => ?_
    have hat : a ≠ ⊤ := ne_top_of_lt ha
    have hβ := ENNReal.toReal_lt_of_lt_ofReal ha
    set β := Real.Gamma (1 / 3) * Real.Gamma (11 / 12) /
      (Real.sqrt (Real.sqrt 3 + 1) * Real.Gamma (1 / 4)) with hβ_def
    have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
    set r : ℝ := (a.toReal + β) / 2 with hr_def
    have hr0 : 0 < r := by rw [hr_def]; linarith
    have hrβ : r < β := by rw [hr_def]; linarith
    have har : a.toReal < r := by rw [hr_def]; linarith
    obtain ⟨U, c, hUo, hUb, hinj, himg⟩ := schlicht h2 h3 f hf hd r hr0 hrβ
    calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal hat).symm
      _ < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff hr0).mpr har
      _ ≤ schlichtRadius f := le_iSup₂_of_le r ⟨U, c, hUo, hUb, hinj, himg⟩ le_rfl

end OMA.R_wp_what_is_the_exact_value_of_landau_s_constants_including_bloch_s_constant_R1_H1_R1
