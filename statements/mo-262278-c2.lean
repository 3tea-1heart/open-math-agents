-- corrects: mo-262278
import Mathlib

/-!
# Zappa-Szép products of the monoid of integers with itself

Source: https://mathoverflow.net/questions/262278
Credit: @yhay81

The question: what are all the functions `α, β : ℕ → ℕ` satisfying `α(0) = 0`, `β(0) = 0`,
`α^n(m+m') = α^n(m) + α^{β^m(n)}(m')` and `β^m(n+n') = β^m(n) + β^{α^n(m)}(n')`,
where `α^n` is the `n`-fold composition? The source lists three kinds of solutions,
1) `α(n) = n, β(n) = pn`, 2) `α(n) = pn, β(n) = n`, 3) `α(n) = β(n) = max(n-1, 0)`,
and the asker is not sure whether there are more.

The former edition states only that some solution outside these three kinds exists. This edition
states the full list: a pair is a solution if and only if it is of kind 1), 2) or 3), or one of the
two functions is zero and the other one sends `0` to `0` and every `n ≥ 1` to `n + c`, for a
constant `c` in `ℕ`. The kinds overlap for some parameters (`c = 0` gives kind 1) or 2) with `p = 0`).

Conventions: `ℕ` contains `0`, `α^[n]` is Mathlib's `n`-fold iterate, and `n - 1` is subtraction in
`ℕ`, which is `max(n-1, 0)`.

Not treated: the question in the background section whether the classification of the Zappa-Szép
products of `(ℕ, +, 0)` with itself is already in the literature.
-/

namespace OMA.S_mo_262278_c2

/-- The system of functional equations of the question. -/
def IsSolution (α β : ℕ → ℕ) : Prop :=
  α 0 = 0 ∧ β 0 = 0 ∧
  (∀ n m m' : ℕ, α^[n] (m + m') = α^[n] m + α^[β^[m] n] m') ∧
  (∀ m n n' : ℕ, β^[m] (n + n') = β^[m] n + β^[α^[n] m] n')

/-- The complete list of solutions of the functional equations. -/
theorem main : ∀ α β : ℕ → ℕ, IsSolution α β ↔
    ((∃ p : ℕ, (∀ n, α n = n) ∧ (∀ n, β n = p * n)) ∨
     (∃ p : ℕ, (∀ n, α n = p * n) ∧ (∀ n, β n = n)) ∨
     ((∀ n, α n = n - 1) ∧ (∀ n, β n = n - 1)) ∨
     (∃ c : ℕ, (∀ n, α n = if n = 0 then 0 else n + c) ∧ (∀ n, β n = 0)) ∨
     (∃ c : ℕ, (∀ n, α n = 0) ∧ (∀ n, β n = if n = 0 then 0 else n + c))) := by
  sorry

end OMA.S_mo_262278_c2
