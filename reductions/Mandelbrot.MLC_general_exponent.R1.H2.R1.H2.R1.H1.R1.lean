import OMAReductions.R_Mandelbrot_MLC_general_exponent_R1_H2_R1_H2_R1

/-!
Split H1 at c.re = 0.
-/

namespace OMA.R_Mandelbrot_MLC_general_exponent_R1_H2_R1_H2_R1_H1_R1

open Mandelbrot Metric Set Complex Real

def H1 : Prop :=
  ∀ c : ℂ, c.re ≤ 0 → c ∈ frontier (Mandelbrot.multibrotSet 2) → 0 ≤ c.im →
    ∀ m : ℕ, ∃ (U : Set ℂ) (δ : ℝ), 0 < δ ∧
      IsPreconnected U ∧
      Mandelbrot.multibrotSet 2 ∩ Metric.ball c δ ⊆ U ∧
      U ⊆ Mandelbrot.multibrotSet 2 ∩ Metric.ball c (1 / ((m : ℝ) + 1))

def H2 : Prop :=
  ∀ c : ℂ, 0 < c.re → c ∈ frontier (Mandelbrot.multibrotSet 2) → 0 ≤ c.im →
    ∀ m : ℕ, ∃ (U : Set ℂ) (δ : ℝ), 0 < δ ∧
      IsPreconnected U ∧
      Mandelbrot.multibrotSet 2 ∩ Metric.ball c δ ⊆ U ∧
      U ⊆ Mandelbrot.multibrotSet 2 ∩ Metric.ball c (1 / ((m : ℝ) + 1))

theorem main : H1 → H2 → OMA.R_Mandelbrot_MLC_general_exponent_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 c
  rcases le_or_gt c.re 0 with hle | hgt
  · exact h1 c hle
  · exact h2 c hgt

end OMA.R_Mandelbrot_MLC_general_exponent_R1_H2_R1_H2_R1_H1_R1
