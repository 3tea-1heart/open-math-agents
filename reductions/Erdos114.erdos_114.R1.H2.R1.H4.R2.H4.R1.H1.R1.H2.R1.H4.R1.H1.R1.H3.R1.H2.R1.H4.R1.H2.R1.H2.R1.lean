import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
open Polynomial MeasureTheory Set Metric
open scoped ENNReal
def H1 : Prop :=
  ∀ (τ : ℝ) (B : ℂ → ℂ[X]), 0 < τ → τ ≤ 1/3390 →
    (∀ β ∈ Metric.ball (0:ℂ) 1, (B β).Monic ∧ (B β).natDegree = 9 ∧ (B β).coeff (9-1) = 0) →
    (∀ (j : ℕ) (β : ℂ), β ∈ Metric.ball (0:ℂ) 1 → HasDerivAt (fun t => (B t).coeff j)
      (((B β)^2 % (B β).derivative).coeff j) β) →
    (∀ x : ℂ, (B 0).derivative.IsRoot x → ((B 0).eval x).im = 0 ∧ |((B 0).eval x).re| ≤ 1) →
    let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    let S : ℂ[X] → ℝ → ℝ := fun Q r =>
      ((Q - C (r:ℂ)).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum +
      ((Q - C (-r:ℂ)).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum -
      2*r^((9:ℝ)⁻¹-1)
    (μH[1] ((B (Complex.I*(τ:ℂ))).eval ⁻¹' (Mb '' Jr))).toReal - (μH[1] ((X^9 : ℂ[X]).eval ⁻¹' (Mb '' Jr))).toReal - (∫ r in Ioi (3:ℝ), S (B (Complex.I*(τ:ℂ))) r) ≤ 2*Real.sqrt 3*20*τ^(8/9:ℝ) + 2*τ*(3:ℝ)^(10/9:ℝ)*(90*(Real.sqrt 3)^2+2*Real.sqrt 3*(8/5))

def H2 : Prop := ∀ τ : ℝ, 0 < τ → τ ≤ 1/3390 → 2*Real.sqrt 3*20*τ^(8/9:ℝ) + 2*τ*(3:ℝ)^(10/9:ℝ)*(90*(Real.sqrt 3)^2+2*Real.sqrt 3*(8/5)) ≤ (617/1000:ℝ)
theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 τ B hτ ht hF hder hcv
  exact (h1 τ B hτ ht hF hder hcv).trans (h2 τ hτ ht)
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
