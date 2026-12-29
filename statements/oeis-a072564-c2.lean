-- corrects: oeis-a072564
import Mathlib

/-!
# A072564: the m such that both parts of zeta(1/2 + m*i) are less than 1 in absolute value

Source: https://oeis.org/A072564
Credit: @jswiergo

Let `a(n)` be the `n`-th positive integer `m` such that the real part and the imaginary part of
`ζ(1/2 + m i)` both have absolute value less than 1. The question: does `a(n) / n` have a limit?

What changed: the original statement also asked for a limit between 5 and 6. The source says that
this range came from erroneous terms, and that the limit seems to be about 2.05.

## Conventions

* `ζ` is Mathlib's `riemannZeta`, and `a n` is indexed from 1.
* `main` also says that there are infinitely many such `m`, which the question takes for granted.
  Without this, a finite sequence would make the limit exist for no reason: `Nat.nth` is 0 beyond
  the last term.

## Not covered

The value of the limit.
-/

namespace OMA.S_oeis_a072564_c2

open Filter Topology

/-- `m` is a term of A072564: `m` is a positive integer and both the real and the imaginary part
of `ζ(1/2 + m i)` have absolute value less than `1`. -/
def IsTerm (m : ℕ) : Prop :=
  0 < m ∧ |(riemannZeta ((1 / 2 : ℂ) + (m : ℂ) * Complex.I)).re| < 1 ∧
    |(riemannZeta ((1 / 2 : ℂ) + (m : ℂ) * Complex.I)).im| < 1

/-- `a(n)` for `n ≥ 1`: the `n`-th term of A072564 in increasing order. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsTerm (n - 1)

/-- There are infinitely many terms, and `a(n) / n` has a limit. -/
theorem main :
    {m : ℕ | IsTerm m}.Infinite ∧
      ∃ C : ℝ, Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (𝓝 C) := by
  sorry

end OMA.S_oeis_a072564_c2
