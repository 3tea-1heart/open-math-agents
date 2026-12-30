-- corrects: mo-338650
import Mathlib

/-!
# Integer complexity generalization

Source: https://mathoverflow.net/questions/338650
Credit: @yhay81

For a base `b ≥ 2` the source defines `‖n‖²_b` as the smallest number of digits from
`{1, ..., b - 1}` needed to write `n` with `+`, `-`, `×`, `÷` and parentheses. It asks whether,
for `b = 2`, the inherited upper bound `3 log₂ n` can be improved and a lower bound found, and then,
as its first question, for the best upper and lower bounds in terms of `n` and `b` that can be
given. The asker adds that optimal bounds are not expected.

Stated here:
* `b = 2`, `n ≥ 2`: `3 log₃ n ≤ ‖n‖²_2 ≤ 6 log₆ n`, and `6 log₆ n < 3 log₂ n`;
* `b ≥ 3`, `n ≥ 1`: `log_{b-1} n ≤ ‖n‖²_b ≤ 2 log_{b-1} n + 1`;
* both lower bounds are equalities at every power `3 ^ k`, respectively `(b - 1) ^ k`, `k ≥ 1`.

The upper bounds are not claimed to be optimal. The upper bound for `b ≥ 3` comes from Horner's
method, which a comment under the question suggests.

Conventions: intermediate values may be any rational numbers, and division by zero is not allowed.
Every `n ≥ 1` can be written, as a sum of `n` ones, so the least number of digits exists.
For `b = 2` the number `n = 1` is excluded, since its complexity is `1` and its logarithm is `0`.

Not treated: the source's second question, on an upper bound in the limiting case `h → ∞` of
all hyperoperations.

The former edition stated only the bounds for `+` and `×` with the digit `1`, which the source
recalls as known; subtraction, division and the base `b` were missing.
-/

namespace OMA.S_mo_338650_c2

/-- `Writable b k x`: the rational number `x` can be written with exactly `k` digits from
`{1, ..., b - 1}`, using `+`, `-`, `*`, `/` and parentheses, without division by zero. -/
inductive Writable (b : ℕ) : ℕ → ℚ → Prop
  | digit (d : ℕ) (h1 : 1 ≤ d) (h2 : d < b) : Writable b 1 d
  | add {j k : ℕ} {x y : ℚ} : Writable b j x → Writable b k y → Writable b (j + k) (x + y)
  | sub {j k : ℕ} {x y : ℚ} : Writable b j x → Writable b k y → Writable b (j + k) (x - y)
  | mul {j k : ℕ} {x y : ℚ} : Writable b j x → Writable b k y → Writable b (j + k) (x * y)
  | div {j k : ℕ} {x y : ℚ} :
      Writable b j x → Writable b k y → y ≠ 0 → Writable b (j + k) (x / y)

/-- The second-order integer complexity of `n` induced by the base `b`, written `‖n‖²_b` in the
source: the least number of digits with which `n` can be written. -/
noncomputable def complexity (b n : ℕ) : ℕ := sInf {k | Writable b k (n : ℚ)}

theorem main :
    (∀ n : ℕ, 2 ≤ n →
      3 * Real.logb 3 n ≤ complexity 2 n ∧
      (complexity 2 n : ℝ) ≤ 6 * Real.logb 6 n ∧
      6 * Real.logb 6 n < 3 * Real.logb 2 n) ∧
    (∀ k : ℕ, 1 ≤ k → complexity 2 (3 ^ k) = 3 * k) ∧
    (∀ b : ℕ, 3 ≤ b →
      (∀ n : ℕ, 1 ≤ n →
        Real.logb (b - 1) n ≤ complexity b n ∧
        (complexity b n : ℝ) ≤ 2 * Real.logb (b - 1) n + 1) ∧
      ∀ k : ℕ, 1 ≤ k → complexity b ((b - 1) ^ k) = k) := by
  sorry

end OMA.S_mo_338650_c2
