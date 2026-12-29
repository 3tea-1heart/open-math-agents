-- corrects: mo-275365
import Mathlib

/-!
# Proving a particular "Abel type" identity

Source: https://mathoverflow.net/questions/275365
Credit: @yhay81

The question. The asker wants a proof of an explicit double-sum identity in two integer parameters
`n` and `ℓ`. As the asker corrected it in a comment, it reads
`(n - 2ℓ + 1)^(n-1) * C(n, ℓ-1) = (1/2) * ∑_{n₁+n₂=n-1} C(n-1, n₁) * [ (n₁+1)^(n₁-1) (n₂-2ℓ+1)^n₂ C(n₂, ℓ-1)
  + ℓ * ∑_{ℓ₁+ℓ₂=ℓ} (n₁-2ℓ₁+1)^n₁ C(n₁, ℓ₁-1) (1/ℓ₁) (n₂-2ℓ₂+1)^n₂ C(n₂, ℓ₂-1) (1/ℓ₂)
  + (n₂+1)^(n₂-1) (n₁-2ℓ+1)^n₁ C(n₁, ℓ-1) ]`,
where `n₁, n₂` run over the nonnegative integers and `ℓ₁, ℓ₂` over the positive integers.

What was wrong with the former edition. It stated the formula as displayed in the question, without
the factor `C(n-1, n₁)`. That formula is a misprint and is false, for instance at `n = 3`, `ℓ = 2`,
where the left side is `0` and the right side is `2` (noted in the answer by Markus Scheuer). In a
comment on that answer the asker (Drew) writes that a factor `C(n-1, n₁)` was omitted right after
the first summation. The statement below is the whole identity with this factor restored.

Range and conventions. The identity is stated over `ℚ` for all `n ≥ 1` and all `ℓ ≥ 1`.
* `0^0 = 1`; this matters only for the left side at `n = ℓ = 1`.
* The exponents `n₁ - 1` and `n₂ - 1` are integer exponents; they are negative only when `n₁ = 0` or
  `n₂ = 0`, and then the base is `1`.
* The source writes `n, ℓ ≥ 0`. For `ℓ = 0` and `n ≥ 1` both sides are `0`, because `C(m, -1) = 0`,
  so nothing is lost by leaving this case out.
* The case `n = 0` is left out because the formula degenerates there: the left side has the exponent
  `-1`, the outer sum over `n₁ + n₂ = -1` is empty, and the factor `C(-1, n₁)` appears. (Read
  literally, with the empty sum equal to `0`, it would give `-1 = 0` at `n = 0`, `ℓ = 1`.)

About the argument. The answer by Markus Scheuer rewrites the right side, with
`C(m, k-1) / k = C(m+1, k) / (m+1)`, as one double sum over `ℓ₁, ℓ₂ ≥ 0`. The rest of the proof given
with this edition is our own write-up: the double sum is a sum over the subsets of a set with weights
`1` and `-1`, and it is evaluated by an Abel-Hurwitz type identity for arbitrary weights, proved by
induction on the set.
-/

namespace OMA.S_mo_275365_c2

/-- The identity of the question with the factor `C(n-1, n₁)` restored, for `n ≥ 1` and `ℓ ≥ 1`.
In the outer sum `p = (n₁, n₂)` with `n₁ + n₂ = n - 1`; in the inner sum `q = (ℓ₁, ℓ₂)` with
`ℓ₁ + ℓ₂ = ℓ` and `ℓ₁, ℓ₂ ≥ 1`. -/
theorem main : ∀ n ℓ : ℕ, 1 ≤ n → 1 ≤ ℓ →
    ((n : ℚ) - 2 * ℓ + 1) ^ (n - 1) * (n.choose (ℓ - 1) : ℚ) =
      (1 / 2) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n - 1), ((n - 1).choose p.1 : ℚ) *
        (((p.1 : ℚ) + 1) ^ ((p.1 : ℤ) - 1) * ((p.2 : ℚ) - 2 * ℓ + 1) ^ p.2 *
            (p.2.choose (ℓ - 1) : ℚ) +
          (ℓ : ℚ) * ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal ℓ).filter (fun q => 1 ≤ q.1 ∧ 1 ≤ q.2),
            (((p.1 : ℚ) - 2 * q.1 + 1) ^ p.1 * (p.1.choose (q.1 - 1) : ℚ) * (1 / (q.1 : ℚ)) *
              (((p.2 : ℚ) - 2 * q.2 + 1) ^ p.2 * (p.2.choose (q.2 - 1) : ℚ) * (1 / (q.2 : ℚ)))) +
          ((p.2 : ℚ) + 1) ^ ((p.2 : ℤ) - 1) * ((p.1 : ℚ) - 2 * ℓ + 1) ^ p.1 *
            (p.1.choose (ℓ - 1) : ℚ)) := by
  sorry

end OMA.S_mo_275365_c2
