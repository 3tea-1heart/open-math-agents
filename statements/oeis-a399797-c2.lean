-- corrects: oeis-a399797
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Logic.Function.Iterate

/-!
# OEIS A399797: cycles in a prime and divisor-pair iteration

Sources: https://oeis.org/A399797, https://oeis.org/A063655, https://oeis.org/A010709
Conjectures: Chen Honghao.

On a prime p, use k*p + 1. On a composite n, use the smallest sum
d + n/d over positive divisors d. The fold starts with n + 1,
the sum of the factor pair (1,n). Only starting values at least two are considered.

The question is the case k = 2: does every orbit reach the fixed point 4 or the cycle through 5?

What changed: the original statement also contained the related conjecture of the page, that some
multiplier k has an orbit tending to infinity. It is left out.
-/

namespace OMA.S_oeis_a399797_c2

def minFactorSum (n : ℕ) : ℕ :=
  (List.range' 1 n).foldl
    (fun best d => if n % d = 0 then min best (d + n / d) else best) (n + 1)

def step (k n : ℕ) : ℕ :=
  if n.Prime then k * n + 1 else minFactorSum n

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∃ t : ℕ, (step 2)^[t] n = 4 ∨ (step 2)^[t] n = 5 := by
  sorry

end OMA.S_oeis_a399797_c2
