-- corrects: oeis-a217552
import Mathlib

/-!
# Limiting first failure of the prime-generating fractions

Source: https://oeis.org/A217552
Credit: @romechenko

The failure sequence is A217926 and the greedy offsets are A135311. The statement of the page: if the
prime k-tuple conjecture is true, then the liminf of A217926(n)/(2n) is the constant
K = 3.305219...

What changed: the original statement also contained a bound on the limsup, which the page does not
have. It is left out.

For a candidate prime P ≥ 5, the residual Euler product is compared
directly to the factor at P - 2, since the factor is strictly decreasing
in its argument on (1, ∞). The liminf uses the qualitative prime
k-tuple conjecture. The constant K is the solution of the equation in `HasSum`. It was recomputed
from the first 60 offsets: 3.3052198...
-/

open Filter

namespace OMA.S_oeis_a217552_c2

def Admissible (S : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r < p, ∀ s ∈ S, s % p ≠ r

def PrimeTuples : Prop :=
  ∀ S : Finset ℕ, Admissible S → Set.Infinite {m : ℕ | ∀ s ∈ S, (m + s).Prime}

def GreedyOffsets (g : ℕ → ℕ) : Prop :=
  g 0 = 0 ∧ ∀ n : ℕ,
    IsLeast {h : ℕ | g n < h ∧ Admissible (insert h ((Finset.range (n + 1)).image g))}
      (g (n + 1))

noncomputable def eulerFactor (n p : ℕ) : ℝ :=
  ((p : ℝ)^(2 * n) + 1) / ((p : ℝ)^(2 * n) - 1)

def RoundingFails (n P : ℕ) : Prop :=
  5 ≤ P ∧ P.Prime ∧ ∃ product : ℝ,
    HasProd (fun p : {p : ℕ // p.Prime ∧ P ≤ p} => eulerFactor n p) product ∧
      eulerFactor n (P - 2) < product

noncomputable def scaledFailure (a : ℕ → ℕ) (n : ℕ) : EReal :=
  ((a n : ℝ) / (2 * (n : ℝ)) : ℝ)

theorem main :
    ∃ (a g : ℕ → ℕ) (K : ℝ),
      (∀ n : ℕ, 0 < n → IsLeast {P : ℕ | RoundingFails n P} (a n)) ∧
      GreedyOffsets g ∧ 0 < K ∧
      HasSum (fun i : ℕ => Real.exp (-(g i : ℝ) / K)) (Real.exp (2 / K)) ∧
      (PrimeTuples → liminf (scaledFailure a) atTop = (K : EReal)) := by
  sorry

end OMA.S_oeis_a217552_c2
