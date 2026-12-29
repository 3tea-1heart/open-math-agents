-- corrects: oeis-a398129
import Mathlib

/-!
# OEIS A398129: the conjectured unique infinite branch of the tree of primes of the form 6k-1

Source: https://oeis.org/A398129
Credit: Sudharsan Rajendiran

Every prime `n > 3` is (conjecturally, by a strong form of Goldbach's conjecture) the middle term of
primes `p < n < q` with `n = p + d = q - d`. Choosing `d > 0` minimal and setting `parent(n) = p`
gives a rooted tree on the primes `≥ 3` with root 3; it consists of two subtrees, the primes of the
form `6k-1` and those of the form `6k+1`. The question: does the subtree of the primes of the form
6k-1 have exactly one infinite branch?

What changed: the original statement also said that this branch begins with the 19 listed terms.
The page does not ask this. It is left out.

Conventions: `parent n = n - d` with `d` the least `d` with `0 < d < n` and `n - d`, `n + d` both
prime (`sInf`; the junk value `n` when no such `d` exists is excluded by requiring the branch to
increase). An infinite branch is `b : ℕ → ℕ` with `b 0 = 3`, every `b (i+1)` prime,
`b i < b (i+1)` and `parent (b (i+1)) = b i`; it lies in this subtree when `b 1 % 6 = 5` (all later
terms are then also `≡ 5 (mod 6)`). The sequence is `b 1, b 2, ...` (offset 1), which seems to begin
5, 11, 17, 29.
-/

namespace OMA.S_oeis_a398129_c2

/-- The parent of a prime `n > 3`: `n - d` for the least `d > 0` with `n - d`, `n + d` prime. -/
noncomputable def parent (n : ℕ) : ℕ :=
  n - sInf {d : ℕ | 0 < d ∧ d < n ∧ (n - d).Prime ∧ (n + d).Prime}

/-- `b` is an infinite branch from the root 3 into the subtree of primes `≡ 5 (mod 6)`. -/
def IsBranch (b : ℕ → ℕ) : Prop :=
  b 0 = 3 ∧ b 1 % 6 = 5 ∧ ∀ i : ℕ, (b (i + 1)).Prime ∧ b i < b (i + 1) ∧ parent (b (i + 1)) = b i

/-- The subtree of the primes of the form 6k-1 has exactly one infinite branch. -/
theorem main : ∃! b : ℕ → ℕ, IsBranch b := by
  sorry

end OMA.S_oeis_a398129_c2
