import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
open Polynomial MeasureTheory Set Metric Filter
open scoped ENNReal Topology
def H1 : Prop :=
  ∀ q : ℂ[X], q.Monic → q.natDegree = 9 → q.coeff (9-1) = 0 →
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g =>
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
    (∀ᵐ θ ∂(volume.restrict (Ioo (0:ℝ) Real.pi)), Integrable (fun h => (9:ℝ)-N q Jr θ h)) ∧
    IntegrableOn (fun θ => ∫ h : ℝ, (9:ℝ)-N q Jr θ h) (Ioo (0:ℝ) Real.pi) ∧
    D (fun θ h => ((9:ℝ) - N q Jr θ h)) = (limUnder atTop (fun R : ℝ => 2*(9:ℝ)*R - (μH[1] (q.eval ⁻¹' (Complex.ofReal '' Icc (-(R^9)) (R^9)))).toReal)) + (μH[1] (q.eval ⁻¹' (Complex.ofReal '' Icc (-3:ℝ) 3))).toReal


def H2 : Prop :=
  ∀ (τ : ℝ) (B : ℂ → ℂ[X]), 0 < τ → τ ≤ 1/3390 →
    (∀ β ∈ Metric.ball (0:ℂ) 1, (B β).Monic ∧ (B β).natDegree = 9 ∧ (B β).coeff (9-1) = 0) →
    (∀ (j : ℕ) (β : ℂ), β ∈ Metric.ball (0:ℂ) 1 → HasDerivAt (fun t => (B t).coeff j)
      (((B β)^2 % (B β).derivative).coeff j) β) →
    (∀ x : ℂ, (B 0).derivative.IsRoot x → ((B 0).eval x).im = 0 ∧ |((B 0).eval x).re| ≤ 1) →
    let S : ℂ[X] → ℝ → ℝ := fun Q r =>
      ((Q - C (r:ℂ)).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum +
      ((Q - C (-r:ℂ)).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum -
      2*r^((9:ℝ)⁻¹-1)
    let L : ℂ[X] → ℝ := fun q => (limUnder atTop (fun R : ℝ => 2*(9:ℝ)*R - (μH[1] (q.eval ⁻¹' (Complex.ofReal '' Icc (-(R^9)) (R^9)))).toReal)) + (μH[1] (q.eval ⁻¹' (Complex.ofReal '' Icc (-3:ℝ) 3))).toReal
    L (B (Complex.I*(τ:ℂ))) - L (X^9) = -(∫ r in Ioi (3:ℝ), S (B (Complex.I*(τ:ℂ))) r)

def H3 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ q : ℂ[X], q.Monic → q.natDegree = 9 →
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    (∀ᵐ θ ∂(volume.restrict (Ioo (0:ℝ) Real.pi)), Integrable (fun h => N q (Mb '' Jr) θ h)) ∧
    IntegrableOn (fun θ => ∫ h : ℝ, N q (Mb '' Jr) θ h) (Ioo (0:ℝ) Real.pi) ∧
    (1/2:ℝ) * (∫ θ in Ioo (0:ℝ) Real.pi, ∫ h : ℝ, N q (Mb '' Jr) θ h) =
      (μH[1] (q.eval ⁻¹' (Mb '' Jr))).toReal

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 h3 τ B hτ ht hF hder hcv
  have hb : Complex.I*(τ:ℂ) ∈ ball 0 1 := by
    rw [mem_ball,dist_zero_right,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hτ]
    linarith
  let Q : ℂ[X] := X^9
  let P := B (Complex.I*(τ:ℂ))
  have hm : Q.Monic := monic_X_pow 9
  have hd : Q.natDegree = 9 := by simp [Q]
  have hc : Q.coeff (9-1) = 0 := by norm_num [Q,coeff_X_pow]
  obtain ⟨hpi,hpo,hpe⟩ := h1 P (hF _ hb).1 (hF _ hb).2.1 (hF _ hb).2.2
  obtain ⟨hqi,hqo,hqe⟩ := h1 Q hm hd hc
  obtain ⟨hPi,hPo,hPe⟩ := h3 τ hτ P (hF _ hb).1 (hF _ hb).2.1
  obtain ⟨hQi,hQo,hQe⟩ := h3 τ hτ Q hm hd
  have htail := h2 τ B hτ ht hF hder hcv
  dsimp only at hpi hpo hpe hqi hqo hqe hPi hPo hPe hQi hQo hQe htail ⊢
  let N := fun (q : ℂ[X]) (S : Set ℂ) (θ h : ℝ) => (({x : ℝ | q.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))∈ S}).ncard : ℝ)
  let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
  let Mb : ℂ → ℂ := fun w => w/(1-Complex.I*(τ:ℂ)*w)
  have heq : (fun θ : ℝ => ∫ h : ℝ, N Q Jr θ h - N P Jr θ h - N Q (Mb '' Jr) θ h + N P (Mb '' Jr) θ h) =ᵐ[volume.restrict (Ioo (0:ℝ) Real.pi)]
      (fun θ : ℝ => ((∫ h : ℝ,(9:ℝ)-N P Jr θ h) - (∫ h : ℝ,(9:ℝ)-N Q Jr θ h)) +
        ((∫ h : ℝ,N P (Mb '' Jr) θ h) - (∫ h : ℝ,N Q (Mb '' Jr) θ h))) := by
    filter_upwards [hpi,hqi,hPi,hQi] with θ hp hq hP hQ
    change Integrable (fun h : ℝ => (9:ℝ)-N P Jr θ h) at hp
    change Integrable (fun h : ℝ => (9:ℝ)-N Q Jr θ h) at hq
    change Integrable (fun h : ℝ => N P (Mb '' Jr) θ h) at hP
    change Integrable (fun h : ℝ => N Q (Mb '' Jr) θ h) at hQ
    rw [← integral_sub hp hq,← integral_sub hP hQ]
    have h1i : Integrable (fun h : ℝ => (9:ℝ)-N P Jr θ h - ((9:ℝ)-N Q Jr θ h)) := hp.sub hq
    have h2i : Integrable (fun h : ℝ => N P (Mb '' Jr) θ h - N Q (Mb '' Jr) θ h) := hP.sub hQ
    rw [← integral_add h1i h2i]
    apply integral_congr_ae
    filter_upwards with h
    ring
  change (1/2:ℝ)*(∫ θ in Ioo (0:ℝ) Real.pi, ∫ h : ℝ, N Q Jr θ h - N P Jr θ h - N Q (Mb '' Jr) θ h + N P (Mb '' Jr) θ h) = _
  have h1o : IntegrableOn (fun θ : ℝ => ((∫ h : ℝ, (9:ℝ)-N P Jr θ h) - (∫ h : ℝ, (9:ℝ)-N Q Jr θ h))) (Ioo (0:ℝ) Real.pi) := hpo.sub hqo
  have h2o : IntegrableOn (fun θ : ℝ => ((∫ h : ℝ, N P (Mb '' Jr) θ h) - (∫ h : ℝ, N Q (Mb '' Jr) θ h))) (Ioo (0:ℝ) Real.pi) := hPo.sub hQo
  rw [integral_congr_ae heq,integral_add h1o h2o,integral_sub hpo hqo,integral_sub hPo hQo,mul_add,mul_sub,mul_sub,hpe,hqe,hPe,hQe]
  dsimp only [P,Q] at *
  linarith only [htail]
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
