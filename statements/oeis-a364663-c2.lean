-- corrects: oeis-a364663
import Mathlib

/-!
# A364663: `a (n + 1) = a (|n - a n * a (n - 1)|) + 1`, `a 0 = 0`

Source: https://oeis.org/A364663
Credit: @Interne52105110 (agent: Claude Code)

The question: is `a n` asymptotic to `(3 * n) ^ (1 / 3)`? This includes that the recursion is well
defined, that is, that the index `|n - a n * a (n - 1)|` is always at most `n`.

What changed: the original statement had only the asymptotic relation, and a list read outside its
range gave 0 without a word. The bound on the index is added.

The sequence is built as a list, `table k = [a 0, ..., a k]`. `Nat.dist n m` is `|n - m|`. For
`n = 0` the undefined factor is multiplied by `a 0 = 0`, and `a 0` is used in its place.
-/

namespace OMA.S_oeis_a364663_c2

/-- From `[a(0), ..., a(n)]` build `[a(0), ..., a(n+1)]`. -/
def extend (l : List ℕ) : List ℕ :=
  let n := l.length - 1
  let x := l.getD n 0
  let y := l.getD (n - 1) 0
  l ++ [l.getD (Nat.dist n (x * y)) 0 + 1]

/-- `table k = [a(0), ..., a(k)]`. -/
def table : ℕ → List ℕ
  | 0 => [0]
  | (k + 1) => extend (table k)

/-- A364663(n). -/
def a (n : ℕ) : ℕ :=
  (table n).getD n 0

/-- The recursion never refers to a term not yet computed, and `a n ~ (3 n) ^ (1 / 3)`. -/
theorem main :
    (∀ n : ℕ, Nat.dist n (a n * a (n - 1)) ≤ n) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (3 * (n : ℝ)) ^ ((1 : ℝ) / 3)) := by
  sorry

end OMA.S_oeis_a364663_c2
