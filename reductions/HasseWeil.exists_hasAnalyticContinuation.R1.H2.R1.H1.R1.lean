import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R1

/-!
Split H1 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R1_H1_R1

open Filter Topology
open scoped NNReal ENNReal

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic], Module.finrank ℚ K ≤ 2 → LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) 2

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic], 2 < Module.finrank ℚ K → LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) 2

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R1.H1 := by
  intro h1 h2 K _ _ E _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E h
  · exact h2 K E (Nat.lt_of_not_ge h)

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R1_H1_R1
