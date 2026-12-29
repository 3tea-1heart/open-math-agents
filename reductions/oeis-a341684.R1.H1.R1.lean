import OMAReductions.R_oeis_a341684_R1

/-!
Split H1 at q.natDegree = 10.
-/

namespace OMA.R_oeis_a341684_R1_H1_R1

open OMA.S_oeis_a341684

def H1 : Prop :=
  ∀ q : Polynomial ℤ, q.natDegree ≤ 10 → Irreducible q → 1 ≤ q.natDegree → 0 < q.leadingCoeff →
    Polynomial.aeval c q ≠ 0

def H2 : Prop :=
  ∀ q : Polynomial ℤ, 10 < q.natDegree → Irreducible q → 1 ≤ q.natDegree → 0 < q.leadingCoeff →
    Polynomial.aeval c q ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a341684_R1.H1 := by
  intro h1 h2 q
  by_cases h : q.natDegree ≤ 10
  · exact h1 q h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a341684_R1_H1_R1
