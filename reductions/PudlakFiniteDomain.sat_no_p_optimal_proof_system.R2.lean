import FormalConjectures.Paper.PudlakFiniteDomainConjectures

/-!
# Empty-String Polarity Split for `PudlakFiniteDomain.sat_no_p_optimal_proof_system.R2`

Splits `∀ L, IsCompleteFor NP L → ¬ ∃ P, IsPOptimalProofSystem L P` by `L [] = true` (`H1`)
versus `L [] = false` (`H2`).
-/

open ComplexityTheory PudlakFiniteDomain

namespace OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R2

/-- No `NP`-complete language accepting `[]` has a p-optimal proof system. -/
def H1 : Prop :=
  ∀ L : DecisionProblem, IsCompleteFor NP L → L [] = true →
    ¬ ∃ P : List Bool → List Bool, IsPOptimalProofSystem L P

/-- No `NP`-complete language rejecting `[]` has a p-optimal proof system. -/
def H2 : Prop :=
  ∀ L : DecisionProblem, IsCompleteFor NP L → L [] = false →
    ¬ ∃ P : List Bool → List Bool, IsPOptimalProofSystem L P

theorem main : H1 → H2 → type_of% @PudlakFiniteDomain.sat_no_p_optimal_proof_system := by
  intro h1 h2 L hL
  cases h : L []
  · exact h2 L hL h
  · exact h1 L hL h

end OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R2
