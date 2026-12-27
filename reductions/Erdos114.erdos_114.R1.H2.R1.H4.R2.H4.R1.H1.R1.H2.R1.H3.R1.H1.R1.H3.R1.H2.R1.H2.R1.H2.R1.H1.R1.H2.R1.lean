import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
open Polynomial MeasureTheory Set Metric
open scoped ENNReal

def H1 : Prop :=
  ∀ p : ℂ[X], p.Monic → p.natDegree = 8 →
    Erdos114.lemniscateLength p ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) /
      Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2)

def H2 : Prop :=
  (∀ p : ℂ[X], p.Monic → p.natDegree = 8 →
    Erdos114.lemniscateLength p ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) /
      Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2)) →
  ∀ (τ : ℝ) (B : ℂ → ℂ[X]), 0 < τ → τ ≤ 1/790 →
    (∀ β ∈ Metric.ball (0:ℂ) 1, (B β).Monic ∧ (B β).natDegree = 8 ∧ (B β).coeff (8-1) = 0) →
    (∀ (j : ℕ) (β : ℂ), β ∈ Metric.ball (0:ℂ) 1 → HasDerivAt (fun t => (B t).coeff j)
      (((B β)^2 % (B β).derivative).coeff j) β) →
    (∀ x : ℂ, (B 0).derivative.IsRoot x → ((B 0).eval x).im = 0 ∧ |((B 0).eval x).re| ≤ 1) →
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    (∫ r in Set.Icc (-3 : ℝ) 3, S ((B (Complex.I*(τ:ℂ)))) (Mb (r : ℂ)) / (1 + τ ^ 2 * r ^ 2)) -
      (∫ r in Set.Icc (-3 : ℝ) 3, S (B 0) (r : ℂ)) - ((∫ r in Set.Icc (-3 : ℝ) 3, S (X^8) (Mb (r : ℂ)) / (1 + τ ^ 2 * r ^ 2)) -
      (∫ r in Set.Icc (-3 : ℝ) 3, S (X^8) (r : ℂ))) ≤ ((τ*3/Real.sqrt (1-(τ*3)^2)) + (τ*3/Real.sqrt (1-(τ*3)^2))^2) * ((2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) / Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2) * (3/2:ℝ)^(1/8:ℝ)/(1-(1/8:ℝ))) + (1+(1/8:ℝ))*τ^2*(3:ℝ)^(2+(1/8:ℝ))/(2+(1/8:ℝ))

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
