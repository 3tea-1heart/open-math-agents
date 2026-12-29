import OMAReductions.R_Mandelbrot_density_of_hyperbolicity_R1_H2_R1

/-!
Split H2 at c.re = 0.
-/

namespace OMA.R_Mandelbrot_density_of_hyperbolicity_R1_H2_R1_H2_R1

open Mandelbrot

def H1 : Prop :=
  ∀ c : ℂ, c.re ≤ 0 → c ∈ interior mandelbrotSet → 0 ≤ c.im → ‖c‖ ≤ 2 →
    (∀ μ : ℂ, ‖μ‖ < 1 → c ≠ μ / 2 - μ ^ 2 / 4) →
    ¬ (‖c + 1‖ < 1 / 4) →
    ∀ ε : ℝ, 0 < ε → ∃ c' : ℂ, ‖c' - c‖ < ε ∧
      ∃ m z, IsAttractingCycle (fun w ↦ w ^ 2 + c') m z

def H2 : Prop :=
  ∀ c : ℂ, 0 < c.re → c ∈ interior mandelbrotSet → 0 ≤ c.im → ‖c‖ ≤ 2 →
    (∀ μ : ℂ, ‖μ‖ < 1 → c ≠ μ / 2 - μ ^ 2 / 4) →
    ¬ (‖c + 1‖ < 1 / 4) →
    ∀ ε : ℝ, 0 < ε → ∃ c' : ℂ, ‖c' - c‖ < ε ∧
      ∃ m z, IsAttractingCycle (fun w ↦ w ^ 2 + c') m z

theorem main : H1 → H2 → OMA.R_Mandelbrot_density_of_hyperbolicity_R1_H2_R1.H2 := by
  intro h1 h2 c
  rcases le_or_gt c.re 0 with hle | hgt
  · exact h1 c hle
  · exact h2 c hgt

end OMA.R_Mandelbrot_density_of_hyperbolicity_R1_H2_R1_H2_R1
