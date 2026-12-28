-- corrects: mo-70307
import Mathlib

/-!
# The Jacobsthal function restricted to squares

Source: https://mathoverflow.net/questions/70307
Formalization: AI-generated, corrected version.
Credit: @Genbox (original statement); corrected version compiled and checked by @EternalNeww.

The question. For `n ≥ 1` let `h(n)` be the least `m` such that for every perfect square `a` at least
one of `a + 1, a + 2, …, a + m` is coprime to `n`. Find good upper bounds for `h(n)`; in particular,
is `h(n) ≤ C log n` for some constant `C`?

The answer is not known to us. The direction stated here is: yes, such a constant exists.

What was wrong with the former edition: it only compared `h` with the usual Jacobsthal function and
gave the values at `42`.

Conventions.
* `n = 1` is excluded, since `h(1) = 1` and `log 1 = 0`.
* The squares are `0, 1, 4, …`. Including `0` changes nothing: only `a` modulo `n` matters, and `0`
  and `n²` are congruent.
* The source mentions `C ≈ 2` as a guess. The constant is left free, since `h(2) = 2` already needs
  `C ≥ 2 / log 2 = 2.88…`.
* The set in the definition of `h` is not empty for `n ≥ 1`: `m = n` belongs to it, because some `a + i`
  with `1 ≤ i ≤ n` is congruent to `1` modulo `n`. So the infimum is a minimum.
-/

namespace OMA.S_mo_70307_c2

/-- The least `m` such that for every square `s ^ 2` one of `s ^ 2 + 1, …, s ^ 2 + m` is coprime
to `n`. -/
noncomputable def h (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ s : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (s ^ 2 + i) n}

/-- `h(n) ≤ C log n` for some constant `C` and all `n ≥ 2`. -/
theorem main : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → (h n : ℝ) ≤ C * Real.log (n : ℝ) := by
  sorry

end OMA.S_mo_70307_c2
