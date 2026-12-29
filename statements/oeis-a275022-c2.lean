-- corrects: oeis-a275022
import Mathlib

/-!
# A275022: primes in pairs `{p, p + 6}` outside the closer pairs

Source: https://oeis.org/A275022

Let `A` be the set of the primes `q` such that `q - 6` or `q + 6` is prime, `q` is not a twin
prime, and `q` is not one of the primes of a pair `(p, p + 4)` with `p`, `p + 4` prime and
`p - 2`, `p + 6` composite. The two questions: is `A` infinite, and does the sum of `1 / q` over
`A` converge?

What changed: the original statement selected the pairs with a greedy procedure and kept `q` only
when both members of its pair survived. The set was smaller: it lacked 23, 37 and 67, for
instance.

Each question can be answered separately: the first conjunct is the infinitude, the second one is
the convergence.

`InPair d q` says that `q` belongs to a pair of primes at distance `d`. Composite means greater
than 1 and not prime.
-/

namespace OMA.S_oeis_a275022_c2

/-- `q` belongs to a pair of primes `p, p + d`. -/
def InPair (d q : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p + d).Prime ∧ (q = p ∨ q = p + d)

/-- `m` is composite. -/
def Composite (m : ℕ) : Prop := 1 < m ∧ ¬ m.Prime

/-- `q` belongs to a pair of primes `p, p + 4` with `p - 2` and `p + 6` composite. -/
def InPair4 (q : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p + 4).Prime ∧ Composite (p - 2) ∧ Composite (p + 6) ∧
    (q = p ∨ q = p + 4)

/-- The set `A` of the page. -/
def terms : Set ℕ := {q | InPair 6 q ∧ ¬ InPair 2 q ∧ ¬ InPair4 q}

/-- The set `A` is infinite, and the sum of its reciprocals converges. -/
theorem main :
    terms.Infinite ∧ Summable (terms.indicator fun q : ℕ => (1 : ℝ) / q) := by
  sorry

end OMA.S_oeis_a275022_c2
