import OMAReductions.R_oeis_a388020_R2_H2_R1

/-!
Bisect H1 at q = 150.
-/

namespace OMA.R_oeis_a388020_R2_H2_R1_H1_R1

open Finset OMA.S_oeis_a388020
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ q k s : ℕ, q ≤ 150 → q.Prime → q % 4 = 1 → 5 ≤ k → k % 4 = 1 → Odd s → q.Coprime s →
    (∑ i ∈ Finset.range (k+1), q^i) * OMA.S_oeis_a388020.sigma (s^2) ≠ 2*q^k*s^2

def H2 : Prop :=
  ∀ q k s : ℕ, 150 < q → q ≤ 300 → q.Prime → q % 4 = 1 → 5 ≤ k → k % 4 = 1 → Odd s → q.Coprime s →
    (∑ i ∈ Finset.range (k+1), q^i) * OMA.S_oeis_a388020.sigma (s^2) ≠ 2*q^k*s^2

theorem main : H1 → H2 → OMA.R_oeis_a388020_R2_H2_R1.H1 := by
  intro h1 h2 q k s hhi
  by_cases h : q ≤ 150
  · exact h1 q k s h
  · exact h2 q k s (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a388020_R2_H2_R1_H1_R1
