import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
open Polynomial MeasureTheory Set Metric Filter
open scoped ENNReal Topology
def H1 : Prop := (∀ q : ℂ[X], q.Monic → q.natDegree = 9 → Erdos114.lemniscateLength q ≤ ENNReal.ofReal (2*Real.pi - 2*Real.pi*(Real.Gamma (-(9:ℝ)⁻¹)/Real.Gamma ((1-(9:ℝ)⁻¹)/2)^2)))

def H2 : Prop := (∀ p : ℂ[X], p.Monic → 0 < p.natDegree → Continuous (fun t : ℂ => Erdos114.lemniscateLength (p.scaleRoots t)))

def H3 : Prop :=
  ∀ (τ : ℝ) (B : ℂ → ℂ[X]), 0 < τ → τ ≤ 1/3390 →
    (∀ β ∈ Metric.ball (0:ℂ) 1, (B β).Monic ∧ (B β).natDegree = 9 ∧ (B β).coeff (9-1) = 0) →
    (∀ (j : ℕ) (β : ℂ), β ∈ Metric.ball (0:ℂ) 1 → HasDerivAt (fun t => (B t).coeff j)
      (((B β)^2 % (B β).derivative).coeff j) β) →
    (∀ x : ℂ, (B 0).derivative.IsRoot x → ((B 0).eval x).im = 0 ∧ |((B 0).eval x).re| ≤ 1) →
    ∀ z, (B (Complex.I*(τ:ℂ))).derivative.IsRoot z → ‖(B (Complex.I*(τ:ℂ))).eval z‖ ≤ 1

def H4 : Prop :=
  (∀ q : ℂ[X], q.Monic → q.natDegree = 9 → Erdos114.lemniscateLength q ≤ ENNReal.ofReal (2*Real.pi - 2*Real.pi*(Real.Gamma (-(9:ℝ)⁻¹)/Real.Gamma ((1-(9:ℝ)⁻¹)/2)^2))) →
  (∀ p : ℂ[X], p.Monic → 0 < p.natDegree → Continuous (fun t : ℂ => Erdos114.lemniscateLength (p.scaleRoots t))) →
  ∀ τ : ℝ, 0 < τ → τ ≤ 1/3390 →
    ∀ q : ℂ[X], q.Monic → q.natDegree = 9 →
    (∀ z, q.derivative.IsRoot z → ‖q.eval z‖ ≤ 1) →
    let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    let S : ℂ[X] → ℝ → ℝ := fun Q r =>
      ((Q - C (r:ℂ)).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum +
      ((Q - C (-r:ℂ)).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum -
      2*r^((9:ℝ)⁻¹-1)
    (μH[1] (q.eval ⁻¹' (Mb '' Jr))).toReal - (μH[1] ((X^9 : ℂ[X]).eval ⁻¹' (Mb '' Jr))).toReal - (∫ r in Ioi (3:ℝ), S q r) ≤ 2*Real.sqrt 3*20*τ^(8/9:ℝ) + 2*τ*(3:ℝ)^(10/9:ℝ)*(90*(Real.sqrt 3)^2+2*Real.sqrt 3*(8/5))
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 τ B hτ ht hF hder hcv
  have hb : Complex.I*(τ:ℂ) ∈ ball 0 1 := by
    rw [mem_ball,dist_zero_right,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hτ]
    linarith
  exact h4 h1 h2 τ hτ ht _ (hF _ hb).1 (hF _ hb).2.1 (h3 τ B hτ ht hF hder hcv)
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
