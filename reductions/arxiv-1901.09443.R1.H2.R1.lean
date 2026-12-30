import OMAReductions.R_arxiv_1901_09443_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_arxiv_1901_09443_R1_H2_R1

open Bundle Manifold MeasureTheory Set Filter OMA.S_arxiv_1901_09443
open scoped BigOperators ContDiff Topology

def H1 : Prop :=
  ∀ (n k : ℕ), n ≤ 300 → 0 < n → 0 < k →
    ∃ g : SmoothMetric n (RoundSphere n), IsRoundMetric g ∧
      friedlanderNadirashvili n (RoundSphere n) k = conformalEigenvalue g k

def H2 : Prop :=
  ∀ (n k : ℕ), 300 < n → 0 < n → 0 < k →
    ∃ g : SmoothMetric n (RoundSphere n), IsRoundMetric g ∧
      friedlanderNadirashvili n (RoundSphere n) k = conformalEigenvalue g k

theorem main : H1 → H2 → OMA.R_arxiv_1901_09443_R1.H2 := by
  intro h1 h2 n k
  by_cases h : n ≤ 300
  · exact h1 n k h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_arxiv_1901_09443_R1_H2_R1
