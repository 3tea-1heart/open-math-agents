import OMAReductions.R_mo_334162_R1_H2_R1
import Mathlib

-- Credit: @benfavre

open MeasureTheory Metric Module
open scoped ENNReal

theorem OMA.solution :
    OMA.R_mo_334162_R1_H2_R1.H1 := by
  intro d hd p w hw t ht

  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hfr : finrank ℝ (OMA.S_mo_334162.Space d) = d := finrank_euclideanSpace_fin
  have hnt : Nontrivial (OMA.S_mo_334162.Space d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfr]; exact hd)
  set c := volume (ball (0 : OMA.S_mo_334162.Space d) 1) with hcdef
  have hc0 : c ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
  have hctop : c ≠ ⊤ := measure_ball_lt_top.ne
  have hcr : 0 < c.toReal := ENNReal.toReal_pos hc0 hctop
  have hwr : 0 ≤ w.toReal := ENNReal.toReal_nonneg
  set u : ℝ := 8 * w.toReal / (t * c.toReal) with hudef
  have hu0 : 0 ≤ u := by
    rw [hudef]; positivity
  set ρ : ℝ := u ^ ((d : ℝ)⁻¹) with hrdef
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hu0 _
  have hρd : ρ ^ d = u := by
    rw [hrdef, ← Real.rpow_natCast (u ^ ((d : ℝ)⁻¹)) d, ← Real.rpow_mul hu0]
    rw [inv_mul_cancel₀ (by exact_mod_cast hd.ne'), Real.rpow_one]
  have hsub : {x : OMA.S_mo_334162.Space d | t * (volume (ball (0 : OMA.S_mo_334162.Space d) (dist x p))).toReal
      < 8 * w.toReal} ⊆ ball p ρ := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    rw [Measure.addHaar_ball volume 0 dist_nonneg, hfr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at hx
    have h1 : dist x p ^ d < u := by
      rw [hudef, lt_div_iff₀ (by positivity)]
      nlinarith [hx]
    have h2 : dist x p < ρ := by
      refine lt_of_pow_lt_pow_left₀ d hρ0 ?_
      rw [hρd]
      exact h1
    exact mem_ball.mpr h2
  calc volume {x : OMA.S_mo_334162.Space d | t * (volume (ball (0 : OMA.S_mo_334162.Space d) (dist x p))).toReal
        < 8 * w.toReal} ≤ volume (ball p ρ) := measure_mono hsub
    _ = ENNReal.ofReal (ρ ^ d) * c := by
        rw [Measure.addHaar_ball volume p hρ0, hfr]
    _ = ENNReal.ofReal u * ENNReal.ofReal c.toReal := by
        rw [hρd, ENNReal.ofReal_toReal hctop]
    _ = ENNReal.ofReal (8 / t) * w := by
        rw [← ENNReal.ofReal_mul hu0]
        have heq : u * c.toReal = 8 / t * w.toReal := by
          rw [hudef]; field_simp
        rw [heq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hw]
