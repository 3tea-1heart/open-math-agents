import OMAReductions.R_Erdos893_erdos_893_R1_H2_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos893_erdos_893_R1_H2_R2_H1_R1_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma BigOperators

private def weight (k : ℕ) : ℕ := σ 0 ((2 : ℕ)^k - 1)

private def dyadicWeight (n : ℕ) : ℕ :=
  ∑ k ∈ (Icc 1 n).filter (fun k => (k.divisors.filter Odd).card ≤ 1), weight k

/-- The indices whose odd part is a power of three supply dyadic weights
amplified by a factor exponential in the product of the two exponents. -/
def H1 : Prop :=
  ∀ a b s : ℕ, 3 ^ b * 2 ^ (s + 1) ≤ 2 ^ (a + 2) →
    2 ^ (b * (s + 1)) * weight (2 ^ (s + 1)) ≤ Erdos893.f (2 ^ (a + 2))

/-- The remaining comparison tests only endpoints that evade every bound in H1.
For a = 4*m, the choice b = m and s = 2*m+1 forces the final 2*m-1 Fermat
divisor counts to have product greater than 2^(2*m*(m+1)) / C when m is positive.
The original bound tests only the final count at the much smaller scale 2^a / C. -/
def H2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ A : ℕ, ∀ a : ℕ, A ≤ a →
    Erdos893.f (2 ^ (a + 1)) < 4 * dyadicWeight (2 ^ (a + 1)) →
    σ 0 ((2 : ℕ) ^ (2 ^ (a + 1)) + 1) < C →
    (∀ b s : ℕ, 3 ^ b * 2 ^ (s + 1) ≤ 2 ^ (a + 2) →
      2 ^ (b * (s + 1)) * weight (2 ^ (s + 1)) < C * weight (2 ^ (a + 1))) →
    C * weight (2 ^ (a + 1)) ≤ Erdos893.f (2 ^ (a + 2))

theorem main : H1 → H2 → OMA.R_Erdos893_erdos_893_R1_H2_R2_H1_R1.H2 := by
  intro bounds residual C hC
  obtain ⟨A, hA⟩ := residual C hC
  refine ⟨A, ?_⟩
  intro a ha hconc hnext _
  change C * weight (2 ^ (a + 1)) ≤ Erdos893.f (2 ^ (a + 2))
  by_cases h : C * weight (2 ^ (a + 1)) ≤ Erdos893.f (2 ^ (a + 2))
  · exact h
  · apply hA a ha hconc hnext
    intro b s hindex
    exact (bounds a b s hindex).trans_lt (lt_of_not_ge h)

end OMA.R_Erdos893_erdos_893_R1_H2_R2_H1_R1_H2_R1
