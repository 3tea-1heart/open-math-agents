import OMAReductions.R_arxiv_2512_17524_R1

/-!
# Positivity of the Logarithmic Berry Normalization Factor in arxiv-2512.17524.R1.H1

For every energy `1 < E`, `0 < Real.log E` and `0 < Real.sqrt (512 * Real.pi / Real.log E)`,
supplying strict positivity of the scaling prefactor in `normalizedNodalLength`.
-/

namespace OMA.R_arxiv_2512_17524_R1_H1_R1

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2512_17524
open scoped Topology ENNReal

noncomputable section

local instance : MeasurableSpace NodalPath := borel NodalPath

/-- Strict positivity of `Real.log E` and `Real.sqrt (512 * Real.pi / Real.log E)` for `1 < E`. -/
def H1 : Prop :=
  ∀ E : ℝ, 1 < E → 0 < Real.log E ∧ 0 < Real.sqrt (512 * Real.pi / Real.log E)

/-- Continuous-path modification at fixed `1 < E` equipped with positive normalization data. -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℝ), 1 < E → 0 < Real.log E → 0 < Real.sqrt (512 * Real.pi / Real.log E) →
    ∀ (B : Plane → Ω → ℝ),
      IsGaussianProcess B P →
      (∀ x, (∫ ω, B x ω ∂P) = 0) →
      (∀ x y, covariance (B x) (B y) P = berryCovariance E x y) →
      (∀ᵐ ω ∂P, ∀ k : ℕ, ContDiff ℝ k (fun x => B x ω)) →
      ∃ X : Ω → NodalPath,
        AEMeasurable X P ∧
        ∀ᵐ ω ∂P, ∀ t, X ω t = normalizedNodalLength P E B t ω

theorem main : H1 → H2 → OMA.R_arxiv_2512_17524_R1.H1 := by
  intro h1 h2 Ω _ P _ E hE B hgp hm hc hsm
  obtain ⟨hlog, hnorm⟩ := h1 E hE
  exact h2 Ω P E hE hlog hnorm B hgp hm hc hsm

end

end OMA.R_arxiv_2512_17524_R1_H1_R1
