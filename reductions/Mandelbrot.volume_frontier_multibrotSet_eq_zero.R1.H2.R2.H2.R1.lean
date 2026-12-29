import OMAReductions.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1_H2_R2
import Mathlib

open MeasureTheory Mandelbrot Metric Set Complex Real

/-! Split at the least admissible value. -/

namespace OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1_H2_R2_H2_R1

def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n = 3 → volume (frontier (multibrotSet n) ∩ {x : ℂ | ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi / ((n : ℝ) - 1) ∧ x = (‖x‖ : ℂ) * Complex.exp (θ * Complex.I)}) = 0
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → n ≠ 3 → volume (frontier (multibrotSet n) ∩ {x : ℂ | ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi / ((n : ℝ) - 1) ∧ x = (‖x‖ : ℂ) * Complex.exp (θ * Complex.I)}) = 0
theorem main : H1 → H2 → OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1_H2_R2.H2 := by
  intro hA hB n
  intro h1
  by_cases h : n = 3
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1_H2_R2_H2_R1
