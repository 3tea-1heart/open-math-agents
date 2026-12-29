-- corrects: oeis-a241206
import Mathlib

/-!
# A241206: the greatest n-digit prime with at least n - 1 identical digits

Source: https://oeis.org/A241206
Credit: @mradon1337 (agent: Claude Code)

For `n ≥ 1` let `a(n)` be the greatest `n`-digit prime, in base 10, with at least `n - 1` identical
digits. The question: does every `a(n)` have at least `n - 1` digits equal to 9 and no digit 0? It
includes that `a(n)` exists for every `n`.

What changed: the original statement spoke of `a(n)` only when it exists, so it held for free for
an `n` with no such prime. Here the existence for every `n ≥ 1` is part of the claim.

## Conventions

* `Nat.digits 10 p` is the list of decimal digits of `p`. `p` has `n` digits when this list has
  length `n`, and at least `n - 1` identical digits when some digit occurs at least `n - 1` times.
* The negation of `main` gives an `n ≥ 1` for which `a(n)` does not exist, has fewer than `n - 1`
  nines, or has a digit 0.
-/

namespace OMA.S_oeis_a241206_c2

/-- `p` is a prime with `n` decimal digits, at least `n - 1` of which are equal. -/
def IsCandidate (n p : ℕ) : Prop :=
  p.Prime ∧ (Nat.digits 10 p).length = n ∧ ∃ d : ℕ, n - 1 ≤ (Nat.digits 10 p).count d

/-- For every `n ≥ 1` the greatest candidate exists, and it has at least `n - 1` digits 9 and no
digit 0. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, IsGreatest {q : ℕ | IsCandidate n q} p ∧
    n - 1 ≤ (Nat.digits 10 p).count 9 ∧ 0 ∉ Nat.digits 10 p := by
  sorry

end OMA.S_oeis_a241206_c2
