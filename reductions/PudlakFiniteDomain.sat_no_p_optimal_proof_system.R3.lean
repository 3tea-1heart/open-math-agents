import FormalConjectures.Paper.PudlakFiniteDomainConjectures

-- Reduction PudlakFiniteDomain.sat_no_p_optimal_proof_system.R3 of SAT has no p-optimal proof system
-- Credit: @adavidzh

namespace OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R3
open PudlakFiniteDomain
open ComplexityTheory

/-- First half. -/
def H1 : Prop :=
  ∀ (L : DecisionProblem) (hL : IsCompleteFor NP L), Nonempty (DecisionProblem) → ¬∃ P : List Bool → List Bool, IsPOptimalProofSystem L P

/-- Second half. -/
def H2 : Prop :=
  ∀ (L : DecisionProblem) (hL : IsCompleteFor NP L), ¬ Nonempty (DecisionProblem) → ¬∃ P : List Bool → List Bool, IsPOptimalProofSystem L P

theorem main : H1 → H2 →
    type_of% @PudlakFiniteDomain.sat_no_p_optimal_proof_system := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro L hL
  by_cases hc : Nonempty (DecisionProblem)
  · exact @h1 L hL hc
  · exact @h2 L hL hc

end OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R3
