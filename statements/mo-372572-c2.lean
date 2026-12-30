-- corrects: mo-372572
import Mathlib

/-!
# Bias of consecutive primes towards being incongruent mod 3

Source: https://mathoverflow.net/questions/372572
Credit: @jarrettbranch

Let `f_1(n)` (resp. `f_2(n)`) be the number of pairs of consecutive primes `≤ n` which are
incongruent (resp. congruent) modulo 3. The Lemke Oliver–Soundararajan conjecture implies
*lim_{n→∞} log(f_1(n) - f_2(n)) / log n = 1*, and the question asks in particular: *can it at least
be shown that there is no n such that f_2(n) > f_1(n)?*

Conventions:
* Consecutive pairs are `(p_i, p_{i+1})` with `p_{i+1} ≤ n`, `p_i = Nat.nth Nat.Prime i`.
* `main` states the asked inequality: `f_2(n) ≤ f_1(n)` for all `n`.

What changed: the original statement also contained the limit above. The page lists that limit as a
consequence of a conjecture, not as the question, so a proof of the inequality alone did not settle
the original statement. The limit is left out.
-/

namespace OMA.S_mo_372572_c2

/-- `p_i`. -/
noncomputable def p (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/-- `f_1(n)`. -/
noncomputable def f1 (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => p (i + 1) ≤ n ∧ p i % 3 ≠ p (i + 1) % 3).card

/-- `f_2(n)`. -/
noncomputable def f2 (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => p (i + 1) ≤ n ∧ p i % 3 = p (i + 1) % 3).card

/-- There is no `n` with `f_2(n) > f_1(n)`. -/
theorem main : ∀ n : ℕ, f2 n ≤ f1 n := by
  sorry

end OMA.S_mo_372572_c2
