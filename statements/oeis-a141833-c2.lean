-- corrects: oeis-a141833
import Mathlib

/-!
# A141833: is the set of n with A141822(n) = 3 finite?

Source: https://oeis.org/A141833
Credit: Sudharsan Rajendiran

For `n > 1` let `z(n)` be the minimum, over the `k` with `1 ≤ k ≤ n` and `gcd(k, n) = 1`, of the
largest partial quotient of the continued fraction of `k/n`. The question: is the set of the `n > 1`
with `z(n) = 3` finite or infinite?

What changed: the original statement was Zaremba's conjecture, `2 ≤ z(n) ≤ 5` for all `n ≥ 2`. The
source gives it as context only. Here the question is stated.

## Conventions

* `main` says that the set is finite. The question does not say which answer is expected. A proof
  of the negation shows that the set is infinite, and also answers it.
* The partial quotients of `k/n` are the quotients of the Euclidean algorithm on `(n, k)`, computed
  by `quots`. The fuel argument `b` suffices, since the second argument strictly decreases.
* `zar n` is the infimum of a set that is not empty for `n ≥ 2`, since it contains the value for
  `k = 1`. For `n ≥ 2`, `k = n` is not coprime to `n`.
-/

namespace OMA.S_oeis_a141833_c2

/-- Quotients of the Euclidean algorithm on `(a, b)` with fuel `f`. -/
def quotsAux : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, a, b => if b = 0 then [] else (a / b) :: quotsAux f b (a % b)

/-- The partial quotients of `b/a` (for `b < a`): the quotients of the Euclidean algorithm. -/
def quots (a b : ℕ) : List ℕ := quotsAux b a b

/-- A141822(n): the minimum over `k` coprime to `n`, `1 ≤ k < n`, of the largest partial quotient
of `k/n`. -/
noncomputable def zar (n : ℕ) : ℕ :=
  sInf {v | ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 = v}

/-- Only finitely many `n > 1` have `z(n) = 3`. -/
theorem main : {n : ℕ | 1 < n ∧ zar n = 3}.Finite := by
  sorry

end OMA.S_oeis_a141833_c2
