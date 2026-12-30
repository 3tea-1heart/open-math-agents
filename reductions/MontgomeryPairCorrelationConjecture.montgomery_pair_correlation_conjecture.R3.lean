import FormalConjectures.Wikipedia.MontgomeryPairCorrelationConjecture

-- Reduction MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.R3 of Montgomery's GUE pair correlation conjecture for zeta zeros
-- Credit: @adavidzh

namespace OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R3
open MontgomeryPairCorrelationConjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (hRH : RiemannHypothesis) (α β : ℝ) (hα : 0 < α) (hαβ : α < β), α < 0 → Filter.Tendsto
      (fun T : ℝ => (zetaPairCorrelationCount T α β : ℝ) / ((T / (2 * Real.pi)) * Real.log T))
      Filter.atTop
      (nhds (∫ u in α..β, guePairKernel u))

/-- Second half. -/
def H2 : Prop :=
  ∀ (hRH : RiemannHypothesis) (α β : ℝ) (hα : 0 < α) (hαβ : α < β), ¬ (α < 0) → Filter.Tendsto
      (fun T : ℝ => (zetaPairCorrelationCount T α β : ℝ) / ((T / (2 * Real.pi)) * Real.log T))
      Filter.atTop
      (nhds (∫ u in α..β, guePairKernel u))

theorem main : H1 → H2 →
    type_of% @MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro hRH α β hα hαβ
  by_cases hc : α < 0
  · exact @h1 hRH α β hα hαβ hc
  · exact @h2 hRH α β hα hαβ hc

end OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R3
