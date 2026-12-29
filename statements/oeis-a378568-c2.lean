-- corrects: oeis-a378568
import Mathlib

/-!
# OEIS A378568: lowest weight of a rational fraction with denominator n

Source: https://oeis.org/A378568

Credit: @max-otc

The question, a conjecture of Kravitz and Sah: is a(n) = O(log n), where a(n) is the minimum, over the
1 ≤ m < n coprime to n, of the sum of the partial quotients of the continued fraction of m/n?

What changed: the original statement allowed m/n not to be reduced. This gave a(n) = 2 for every even
n, and a weaker claim. The page takes the minimum over gcd(m, n) = 1.

Conventions: offset 1; the weight of m/n is the sum of the quotients in the Euclidean algorithm on
(n, m), which equals the sum of the partial quotients of m/n. For n ≥ 2 the set is not empty, since
m = 1 is allowed. The value a(1) = 1 plays no role in the statement. The first values from n = 2 are
2, 3, 4, 4, 6, 5, 5, 6, 6, 6, 6.
-/

namespace OMA.S_oeis_a378568_c2

/-- Sum of the quotients in the Euclidean algorithm on (a, b). -/
def cfWeight (a b : ℕ) : ℕ :=
  if h : b = 0 then 0 else a / b + cfWeight b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

/-- A378568: lowest weight of m/n over the 1 ≤ m < n coprime to n, with a(1) = 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 1 then 1 else sInf {w | ∃ m, 1 ≤ m ∧ m < n ∧ Nat.Coprime m n ∧ w = cfWeight n m}

theorem main : (fun n : ℕ => (a n : ℝ)) =O[Filter.atTop] (fun n : ℕ => Real.log (n : ℝ)) := by
  sorry

end OMA.S_oeis_a378568_c2
