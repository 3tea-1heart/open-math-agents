-- corrects: oeis-a362855
import Mathlib

/-!
# OEIS A362855: least novel multiple of the primes of a(n-2) not dividing a(n-1)

Source: https://oeis.org/A362855
Credit: Sudharsan Rajendiran

A362855 (offset 1): `a(n) = n` for `n ≤ 3`; for `n > 3`, `a(n)` is the least positive integer not
already in the sequence that is a multiple of `k`, the product of all distinct prime factors of
`a(n-2)` that do not divide `a(n-1)` (`k = 1` if there are none). The question: is the sequence a
permutation of the positive integers?

What changed: the original statement also contained the two related conjectures of the page, that
every prime appears and that the smallest missing number is always a prime or a powerful number.
The first one follows from the question, the second one is not asked. They are left out.

Conventions: the first `N + 3` terms are built as a list `tab N`; `a n = (tab n).getD (n - 1) 0`.
-/

namespace OMA.S_oeis_a362855_c2

/-- The product of the distinct prime factors of `x` that do not divide `y`. -/
def kOf (x y : ℕ) : ℕ := ((Nat.primeFactors x).filter fun p => ¬ p ∣ y).prod id

/-- The next term after the list `L` of earlier terms: the least novel positive multiple of
`kOf (second-to-last term) (last term)`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧
    kOf (L.getD (L.length - 2) 0) (L.getD (L.length - 1) 0) ∣ m}

/-- The first `N + 3` terms of the sequence. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | N + 1 => tab N ++ [next (tab N)]

/-- A362855(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (tab n).getD (n - 1) 0

/-- The sequence is a permutation of the positive integers. -/
theorem main :
    (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) ∧
      ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j := by
  sorry

end OMA.S_oeis_a362855_c2
