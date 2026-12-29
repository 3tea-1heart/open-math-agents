-- corrects: oeis-a237615
import Mathlib

/-!
# A237615: a(n) = |{0 < k < n: k^2 + k - 1 and pi(k*n) are both prime}|, where pi(.) is given by A000720.

Source: https://oeis.org/A237615
Credit: @azmiozgen

The question, part (i) of the conjecture of Zhi-Wei Sun in the entry: is a(n) > 0 for all n > 5?

What changed: the original statement also contained parts (ii) and (iii) of the entry, on
`pi(k*n) + 1`, `pi(k*n) - 1` and `pi(k) - 1`. The page does not ask them, and they are left out.

Formalization notes:
* pi = `Nat.primeCounting` (pi(x) = number of primes ≤ x).
* For `k ≥ 1` the subtraction in `k^2 + k - 1` is exact.
* Controls (computed): a(1..20) = 0, 0, 1, 1, 0, 2, 2, 1, 2, 1, 3, 2, 1, 4, 1, 3, 4, 4, 2, 4;
  the claim holds for n < 250.
-/

namespace OMA.S_oeis_a237615_c2

/-- A237615(n). -/
def a (n : ℕ) : ℕ :=
  ((Finset.Ioo 0 n).filter fun k => (k ^ 2 + k - 1).Prime ∧ (Nat.primeCounting (k * n)).Prime).card

/-- Part (i), the question of the page. -/
theorem main : ∀ n : ℕ, 5 < n → 0 < a n := by
  sorry

end OMA.S_oeis_a237615_c2
