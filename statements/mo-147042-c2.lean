-- corrects: mo-147042
import Mathlib

/-!
# Asymptotics of sums of p-th powers of multinomial coefficients

Source: https://mathoverflow.net/questions/147042
Credit: @yhay81

For fixed natural numbers `s` and `p`, the question proposes, as `n → ∞`,
`∑_{a_1 + ... + a_s = n} binom(n; a_1, ..., a_s)^p ≃ s^(p n) √(K_{sp} / (π n)^((s-1)(p-1)))`
and asks (1) whether this formula is correct and (2) what `K_{sp}` is in general.

The statement below treats both questions, for all `s ≥ 1` and `p ≥ 1`: the asymptotic
equivalence holds with a real constant `K` if and only if
`K = s^(s(p-1)) / (p^(s-1) 2^((p-1)(s-1)))`.
This is the value given in the answer by math_guest (the asker), who refers to
arXiv:0807.5028 for the proof at `p = 2`. It agrees with the values listed in the question
except `K_{34} = 16`, which math_guest corrects to `19.22` in a comment under the answer.

The former edition stated only the exact identity for `p = 1`, where the sum equals `s^n`.

Conventions: `≃` is `Asymptotics.IsEquivalent` as `n → ∞` (the ratio tends to `1`), with `s`
and `p` fixed, as in the asker's comments. The sum runs over all `s`-tuples of natural numbers
with sum `n`. The values `s = 0` and `p = 0`, for which the question gives no data, are excluded.
-/

namespace OMA.S_mo_147042_c2

open Filter Asymptotics

/-- The sum of the `p`-th powers of the multinomial coefficients `n! / (a_1! ⋯ a_s!)` over all
`s`-tuples `a` of natural numbers with `a_1 + ... + a_s = n`. -/
def powerSum (s p n : ℕ) : ℕ :=
  ∑ a ∈ (Finset.univ : Finset (Fin s)).piAntidiag n, (Nat.multinomial Finset.univ a) ^ p

theorem main : ∀ s p : ℕ, 1 ≤ s → 1 ≤ p → ∀ K : ℝ,
    ((fun n : ℕ => (powerSum s p n : ℝ)) ~[atTop]
      (fun n : ℕ => (s : ℝ) ^ (p * n) * √(K / (Real.pi * n) ^ ((s - 1) * (p - 1))))) ↔
    K = (s : ℝ) ^ (s * (p - 1)) / ((p : ℝ) ^ (s - 1) * 2 ^ ((p - 1) * (s - 1))) := by
  sorry

end OMA.S_mo_147042_c2
