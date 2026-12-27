import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open Polynomial MeasureTheory Metric Set
open scoped ENNReal

def H1 : Prop :=
  ∀ p : ℂ[X], p.Monic → p.natDegree = 8 →
    Erdos114.lemniscateLength p ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) /
      Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2)

def H2 : Prop :=
  ∀ p : ℂ[X], p.Monic → 0 < p.natDegree →
    Continuous (fun t : ℂ => μH[1] {z : ℂ | ‖(p.scaleRoots t).eval z‖ = 1})

def H3 : Prop :=
  (∀ p : ℂ[X], p.Monic → p.natDegree = 8 →
    Erdos114.lemniscateLength p ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) /
      Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2)) →
  (∀ p : ℂ[X], p.Monic → 0 < p.natDegree →
    Continuous (fun t : ℂ => μH[1] {z : ℂ | ‖(p.scaleRoots t).eval z‖ = 1})) →
  ∀ (τ : ℝ) (B : ℂ → ℂ[X]), 0 < τ → τ ≤ 1/790 →
    (∀ β ∈ Metric.ball (0:ℂ) (1/3), (B β).Monic ∧ (B β).natDegree = 8 ∧ (B β).coeff 7 = 0) →
    (∀ j : ℕ, DifferentiableOn ℂ (fun β => (B β).coeff j) (Metric.ball (0:ℂ) (1/3))) →
    (∀ β ∈ Metric.ball (0:ℂ) (1/3), ∀ x : ℂ, (B β).derivative.IsRoot x →
      ‖(B β).eval x‖ ≤ 3/2) →
    let S : ℂ[X] → ℝ → ℝ := fun Q r =>
      ((Q - C (r : ℂ)).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    ∫ r in Set.Ioi (3 : ℝ), ((S (B (Complex.I*(τ:ℂ))) r - S (B 0) r) + (S (B (Complex.I*(τ:ℂ))) (-r) - S (B 0) (-r))) ≤ (1/8:ℝ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
