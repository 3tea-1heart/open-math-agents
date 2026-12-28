import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Polynomial MeasureTheory Set Metric
open scoped ENNReal
def H1 : Prop :=
  ∀ (τ : ℝ) (B : ℂ → ℂ[X]), 0 < τ → τ ≤ 1/3390 →
    (∀ β ∈ Metric.ball (0:ℂ) 1, (B β).Monic ∧ (B β).natDegree = 9 ∧ (B β).coeff (9-1) = 0) →
    (∀ (j : ℕ) (β : ℂ), β ∈ Metric.ball (0:ℂ) 1 → HasDerivAt (fun t => (B t).coeff j)
      (((B β)^2 % (B β).derivative).coeff j) β) →
    (∀ x : ℂ, (B 0).derivative.IsRoot x → ((B 0).eval x).im = 0 ∧ |((B 0).eval x).re| ≤ 1) →
    let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    (∫ r in Icc (-3 : ℝ) 3, S (B (Complex.I*(τ:ℂ))) (Mb (r : ℂ)) / (1 + τ ^ 2 * r ^ 2)) -
      (∫ r in Icc (-3 : ℝ) 3, S (B 0) (r : ℂ)) - ((∫ r in Icc (-3 : ℝ) 3, S (X^9) (Mb (r : ℂ)) / (1 + τ ^ 2 * r ^ 2)) -
      (∫ r in Icc (-3 : ℝ) 3, S (X^9) (r : ℂ))) = (μH[1] ((B (Complex.I*(τ:ℂ))).eval ⁻¹' (Mb '' Ib))).toReal - (μH[1] ((X^9 : ℂ[X]).eval ⁻¹' (Mb '' Ib))).toReal - ((μH[1] ((B 0).eval ⁻¹' (Ib))).toReal - (μH[1] ((X^9 : ℂ[X]).eval ⁻¹' (Ib))).toReal)

def H2 : Prop :=
  ∀ (τ : ℝ) (B : ℂ → ℂ[X]), 0 < τ → τ ≤ 1/3390 →
    (∀ β ∈ Metric.ball (0:ℂ) 1, (B β).Monic ∧ (B β).natDegree = 9 ∧ (B β).coeff (9-1) = 0) →
    (∀ (j : ℕ) (β : ℂ), β ∈ Metric.ball (0:ℂ) 1 → HasDerivAt (fun t => (B t).coeff j)
      (((B β)^2 % (B β).derivative).coeff j) β) →
    (∀ x : ℂ, (B 0).derivative.IsRoot x → ((B 0).eval x).im = 0 ∧ |((B 0).eval x).re| ≤ 1) →
    let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    (μH[1] ((B (Complex.I*(τ:ℂ))).eval ⁻¹' (Mb '' Ib))).toReal - (μH[1] ((X^9 : ℂ[X]).eval ⁻¹' (Mb '' Ib))).toReal - ((μH[1] ((B 0).eval ⁻¹' (Ib))).toReal - (μH[1] ((X^9 : ℂ[X]).eval ⁻¹' (Ib))).toReal) ≤ (11/100:ℝ)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 τ B hτ ht hF hder hcv
  have he := h1 τ B hτ ht hF hder hcv
  have hb := h2 τ B hτ ht hF hder hcv
  dsimp only at he hb ⊢
  rw [he]
  exact hb
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
