-- corrects: oeis-a145606
import Mathlib

/-!
# A145606: the largest x with x and x + 1 prime(n)-smooth, not both prime(n-1)-smooth, 29 ≤ n ≤ 33

Source: https://oeis.org/A145606
Credit: Sudharsan Rajendiran

`a(n)` is the largest integer `x` such that `x` and `x + 1` are both `prime(n)`-smooth but not both
`prime(n-1)`-smooth. The question: is it true that `a(29), ..., a(33)` are 90550606380841216610,
205142063213188103639, 53234795127882729824, 4114304445616636016031 and 124225935845233319439173?

What changed: the original statement assumed an effective abc conjecture. Under that hypothesis the
values are already known. The question asks for an unconditional proof, so the hypothesis is
removed.

## Conventions

* `prime(n) = Nat.nth Nat.Prime (n - 1)`. An integer is `P`-smooth when it is in
  `Nat.smoothNumbers (P + 1)`: nonzero, with all prime factors at most `P`.
* The set of these `x` is finite (Størmer) and not empty for the five `n`, so its `sSup` in `ℕ` is
  its largest element.
-/

namespace OMA.S_oeis_a145606_c2

/-- The `n`-th prime, `P 1 = 2`. -/
noncomputable def P (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A145606(n) for `n ≥ 2`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {x : ℕ | x ∈ Nat.smoothNumbers (P n + 1) ∧ x + 1 ∈ Nat.smoothNumbers (P n + 1) ∧
    ¬ (x ∈ Nat.smoothNumbers (P (n - 1) + 1) ∧ x + 1 ∈ Nat.smoothNumbers (P (n - 1) + 1))}

/-- The five values, without hypothesis. -/
theorem main :
    a 29 = 90550606380841216610 ∧ a 30 = 205142063213188103639 ∧
      a 31 = 53234795127882729824 ∧ a 32 = 4114304445616636016031 ∧
        a 33 = 124225935845233319439173 := by
  sorry

end OMA.S_oeis_a145606_c2
