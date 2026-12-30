-- corrects: oeis-a160218
import Mathlib

/-!
# A160218: the primes occur in A160256 in increasing order, and all of them occur

Source: https://oeis.org/A160218
Credit: Sudharsan Rajendiran

A160256 is defined by `b(1) = 1`, `b(2) = 2` and, for `n ≥ 3`, `b(n)` is the smallest positive
integer not occurring earlier such that `b(n) * b(n-1) / b(n-2)` is an integer. The question: is it
true that the primes occur in this sequence in increasing order, and that every prime occurs?

What changed: the original statement joined these two claims with two others, on the least positive
integer missing so far, which the question does not ask about.

## Conventions

* The definition of A160256 is not given with the question. It comes from the original statement,
  with the terms 1, 2, 3, 4, 6, 8, 9, 16, 18, 24, 12, 10, 30, 5, 36.
* `b(n) * b(n-1) / b(n-2)` is an integer if and only if `b(n-2) ∣ b(n) * b(n-1)`. `terms k` is the
  list `[b(k+2), ..., b(1)]`, newest first.
-/

namespace OMA.S_oeis_a160218_c2

/-- The next term of A160256 given the list of terms so far, newest first. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ m ∉ l ∧ l.getD 1 0 ∣ m * l.getD 0 0}

/-- `terms k = [b(k+2), ..., b(1)]` (newest first). -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A160256(n), offset 1. -/
noncomputable def b (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- The primes occur in A160256 in increasing order, and every prime occurs. -/
theorem main :
    (∀ i j : ℕ, 1 ≤ i → i < j → (b i).Prime → (b j).Prime → b i < b j) ∧
    (∀ p : ℕ, p.Prime → ∃ i, 1 ≤ i ∧ b i = p) := by
  sorry

end OMA.S_oeis_a160218_c2
