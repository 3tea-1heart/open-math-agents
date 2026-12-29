-- corrects: mo-222130
import Mathlib

/-!
# The abc conjecture when a and b are S-smooth integers

Source: https://mathoverflow.net/questions/222130

Fix a finite set `S` of primes and `ε > 0`. The question: are there finitely many solutions of
`a + b = c` with `c > rad(abc)^(1+ε)`, where `a` and `b` are coprime `S`-smooth integers? The number
`c` is not required to be `S`-smooth.

What changed: the original statement took `a` and `b` positive. The question speaks of integers, and
its special case with one prime contains `p^n - 1`, that is `a = p^n` and `b = -1`.

## Conventions

* `a` and `b` are nonzero integers of either sign. Smoothness and the radical are taken on absolute
  values.
* The condition `c > rad(abc)^(1+ε)` makes `c` positive.
-/

namespace OMA.S_mo_222130_c2

/-- For every finite set `S` of primes and every `ε > 0`, there are finitely many solutions. -/
theorem main :
    ∀ (S : Finset ℕ) (ε : ℝ), (∀ p ∈ S, Nat.Prime p) → 0 < ε →
      {(a, b, c) : ℤ × ℤ × ℤ |
        a ≠ 0 ∧ b ≠ 0 ∧ IsCoprime a b ∧ a + b = c ∧
        a.natAbs.primeFactors ⊆ S ∧ b.natAbs.primeFactors ⊆ S ∧
        (((a * b * c).natAbs.primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε) < (c : ℝ)}.Finite := by
  sorry

end OMA.S_mo_222130_c2
