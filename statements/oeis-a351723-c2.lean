-- corrects: oeis-a351723
import Mathlib

/-!
# A351723: Numbers of the form x^2 + y^2 + z^2 + x*y*z with x, y, z nonnegative integers.

Source: https://oeis.org/A351723
Credit: @Liggi

The three statements of the page (Conjecture 1 of Zhi-Wei Sun in the entry):
1. a(n) < 2n for all n > 0;
2. a(n)/n has a limit as n tends to infinity;
3. a(n) <= a(n-1) + a(n-2) for all n > 4.

What changed: the original statement also contained Conjecture 2 of the entry, on the numbers
`w^2 + s`, `w^3 + s` and `4*w^k + s`. The page does not ask it, and it is left out.

Each statement can be answered separately: they are the three conjuncts of `main`, in this order.

Reading of the source:
* `S` is the set of values; the sequence lists it in increasing order with offset 1, so
  a(n) = `Nat.nth (· ∈ S) (n - 1)` and a(1) = 0 (x = y = z = 0). `S` is infinite (it contains
  every square), so every a(n) is defined.
* a(n)/n is taken in the reals, and has a limit means it converges to a finite real number.
-/

namespace OMA.S_oeis_a351723_c2

open Filter Topology

/-- The set `S = {x^2 + y^2 + z^2 + x*y*z : x, y, z ∈ ℕ}`. -/
def S : Set ℕ := {m | ∃ x y z : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2 + x * y * z}

/-- `a n` is the `n`-th element of `S` in increasing order, 1-indexed, so `a 1 = 0`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (· ∈ S) (n - 1)

theorem main :
    -- a(n) < 2n for n > 0.
    (∀ n : ℕ, 0 < n → a n < 2 * n) ∧
    -- a(n)/n converges.
    (∃ L : ℝ, Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 L)) ∧
    -- a(n) ≤ a(n-1) + a(n-2) for n > 4.
    (∀ n : ℕ, 4 < n → a n ≤ a (n - 1) + a (n - 2)) := by
  sorry

end OMA.S_oeis_a351723_c2
