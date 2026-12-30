import OMAReductions.R_Mandelbrot_MLC_R1_H2_R1_H2_R1

/-!
Split H2 by ‖F 0‖ ≤ 1 vs 1 < ‖F 0‖.
-/

namespace OMA.R_Mandelbrot_MLC_R1_H2_R1_H2_R1_H2_R1

open Mandelbrot Set Metric Filter Topology ComplexConjugate

def H1 : Prop :=
  ∀ (F : ℂ → ℂ) (p : Set.Icc (0 : ℚ) 1 → ℂ), ‖F 0‖ ≤ 1 → (DifferentiableOn ℂ F {z : ℂ | 1 < ‖z‖} ∧
      Set.BijOn F {z : ℂ | 1 < ‖z‖} Mandelbrot.mandelbrotSetᶜ ∧
      Filter.Tendsto (fun z : ℂ => F z / z) (Bornology.cobounded ℂ) (nhds 1)) →
    (∀ q : Set.Icc (0 : ℚ) 1,
      Filter.Tendsto
        (fun k : ℕ => F ((1 + 1 / ((k : ℂ) + 1)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((q : ℚ) : ℂ))))
        Filter.atTop (nhds (p q))) →
    ∀ θ ∈ Set.Ioo (0 : ℝ) 1, Irrational θ → ∀ c₁ c₂ : ℂ,
      (∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ q : Set.Icc (0 : ℚ) 1,
        ((q : ℚ) : ℝ) ∈ Set.Ioo (θ - δ) θ → dist (p q) c₁ < 1 / ((k : ℝ) + 1)) →
      (∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ q : Set.Icc (0 : ℚ) 1,
        ((q : ℚ) : ℝ) ∈ Set.Ioo θ (θ + δ) → dist (p q) c₂ < 1 / ((k : ℝ) + 1)) →
      c₁ = c₂

def H2 : Prop :=
  ∀ (F : ℂ → ℂ) (p : Set.Icc (0 : ℚ) 1 → ℂ), 1 < ‖F 0‖ → (DifferentiableOn ℂ F {z : ℂ | 1 < ‖z‖} ∧
      Set.BijOn F {z : ℂ | 1 < ‖z‖} Mandelbrot.mandelbrotSetᶜ ∧
      Filter.Tendsto (fun z : ℂ => F z / z) (Bornology.cobounded ℂ) (nhds 1)) →
    (∀ q : Set.Icc (0 : ℚ) 1,
      Filter.Tendsto
        (fun k : ℕ => F ((1 + 1 / ((k : ℂ) + 1)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((q : ℚ) : ℂ))))
        Filter.atTop (nhds (p q))) →
    ∀ θ ∈ Set.Ioo (0 : ℝ) 1, Irrational θ → ∀ c₁ c₂ : ℂ,
      (∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ q : Set.Icc (0 : ℚ) 1,
        ((q : ℚ) : ℝ) ∈ Set.Ioo (θ - δ) θ → dist (p q) c₁ < 1 / ((k : ℝ) + 1)) →
      (∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ q : Set.Icc (0 : ℚ) 1,
        ((q : ℚ) : ℝ) ∈ Set.Ioo θ (θ + δ) → dist (p q) c₂ < 1 / ((k : ℝ) + 1)) →
      c₁ = c₂

theorem main : H1 → H2 → OMA.R_Mandelbrot_MLC_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 F p
  by_cases h : ‖F 0‖ ≤ 1
  · exact h1 F p h
  · exact h2 F p (lt_of_not_ge h)

end OMA.R_Mandelbrot_MLC_R1_H2_R1_H2_R1_H2_R1
