-- corrects: oeis-a088125
import Mathlib

/-!
# A088125: prime values and irreducibility of 1 + 4x + 6x^2 + 8x^3 + 9x^4 + ...

Source: https://oeis.org/A088125
Credit: @prbuckley

Let `c_i` be the `i`-th composite number (`4, 6, 8, 9, ...`) and
`f(n, x) = 1 + ∑_{i=1}^{n} c_i x^i`. The question:

1. for every `n ≥ 1`, is there a positive integer `x` such that `f(n, x)` is prime?
2. for every `n ≥ 1`, is the polynomial `f(n, X)` irreducible over `ℚ`?

What changed: the original statement said that if `f(n, X)` is irreducible, then `f(n, x)` is prime
for infinitely many `x`. This is a case of Bunyakovsky's conjecture, mentioned with the question as
background; it answers neither of the two questions.

## Conventions

* The values `f(n, x)` with `x ≥ 1` are positive integers, so the absolute value changes nothing.
* The negation of `main` gives an `n ≥ 1` for which `f(n, x)` is never prime or `f(n, X)` is
  reducible.
-/

namespace OMA.S_oeis_a088125_c2

open Polynomial

/-- The `n`-th composite number, one-based (`composite 1 = 4`). -/
noncomputable def composite (n : ℕ) : ℕ :=
  Nat.nth (fun k => 1 < k ∧ ¬k.Prime) (n - 1)

/-- `f(n, X) = 1 + ∑_{k=1}^n composite(k) X^k`. -/
noncomputable def f (n : ℕ) : Polynomial ℤ :=
  C 1 + ∑ k ∈ Finset.Icc 1 n, C (composite k : ℤ) * X ^ k

/-- For every `n ≥ 1`, `f(n, x)` is prime for some positive integer `x`, and `f(n, X)` is
irreducible over `ℚ`. -/
theorem main :
    ∀ n : ℕ, 0 < n →
      (∃ x : ℕ, 0 < x ∧ ((f n).eval (x : ℤ)).natAbs.Prime) ∧
        Irreducible ((f n).map (Int.castRingHom ℚ)) := by
  sorry

end OMA.S_oeis_a088125_c2
