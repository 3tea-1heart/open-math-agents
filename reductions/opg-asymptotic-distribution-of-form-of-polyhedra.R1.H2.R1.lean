import OMAReductions.R_opg_asymptotic_distribution_of_form_of_polyhedra_R1

/-!
Split H2 at t = 0.
-/

namespace OMA.R_opg_asymptotic_distribution_of_form_of_polyhedra_R1_H2_R1

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology
open OMA.S_opg_asymptotic_distribution_of_form_of_polyhedra

def H1 : Prop :=
  ∀ t : ℝ, t ≤ 0 → Tendsto (fun e =>
    ((totalCount e : ℝ)⁻¹) •
      ∑ v ∈ Finset.range (e + 1),
        (polyhedraCount e v : ℝ) •
          Complex.exp ((t : ℂ) * (Real.sqrt e * (form e v - 1 / 2) : ℝ) * Complex.I))
    admissibleEdgeLimit (𝓝 (charFun (gaussianReal 0 ((1 : ℝ≥0) / 32)) t))

def H2 : Prop :=
  ∀ t : ℝ, 0 < t → Tendsto (fun e =>
    ((totalCount e : ℝ)⁻¹) •
      ∑ v ∈ Finset.range (e + 1),
        (polyhedraCount e v : ℝ) •
          Complex.exp ((t : ℂ) * (Real.sqrt e * (form e v - 1 / 2) : ℝ) * Complex.I))
    admissibleEdgeLimit (𝓝 (charFun (gaussianReal 0 ((1 : ℝ≥0) / 32)) t))

theorem main : H1 → H2 → OMA.R_opg_asymptotic_distribution_of_form_of_polyhedra_R1.H2 := by
  intro h1 h2 t
  rcases le_or_gt t 0 with hle | hgt
  · exact h1 t hle
  · exact h2 t hgt

end OMA.R_opg_asymptotic_distribution_of_form_of_polyhedra_R1_H2_R1
