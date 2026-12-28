-- corrects: mo-456701
import Mathlib

/-!
# The ratio of two partial Bell polynomials at the squares of odd double factorials

Source: https://mathoverflow.net/questions/456701
Credit: @yhay81

The question takes the partial Bell polynomials `B_{n,k}(x_1, ..., x_{n-k+1})` at the values
`1, 0, 1, 0, 9, 0, 225, 0, ...`, that is `x_{2j+1} = ((2j-1)!!)^2` and `x_{2j} = 0`, and asks for the
general expression of the ratio `R(ℓ, m) = B_{ℓ+2m+2, ℓ} / B_{ℓ+2m, ℓ}` for `ℓ ≥ 3`.

The answer stated here, with `k = ⌊(ℓ-1)/2⌋`, is
`R(ℓ, m) = (ℓ+2m)^2 * σ_k(ℓ+2m+2) / σ_k(ℓ+2m)`,
where `σ_k(n)` is the sum of `1/(j_1 j_2 ... j_k)^2` over all `0 < j_1 < ... < j_k < n` with every
`j_i` of the same parity as `n`. The empty product gives `σ_0(n) = 1`. The theorem covers all `ℓ ≥ 1`
and `m ≥ 0`; for `ℓ = 1, 2` it is the identity `R(ℓ, m) = (ℓ+2m)^2` recalled in the question, and for
`ℓ = 3` it is the formula for `R(3, m)` in the answer by qifeng618. The two denominators are stated
to be positive, so no division by zero is involved.

The former edition stated only the recalled identity for `ℓ = 1, 2` and `m ≤ 12`, not the general
expression that the question asks for.

`bell n k x` is the explicit formula for `B_{n,k}` that qifeng618 gives in a comment under the
question. The proof uses the differential equation of the generating function `∑ x_n t^n / n!`, the
series of `arcsin t`. Under the answer, qifeng618 also refers to Section 6 of a paper by Feng Qi
(https://doi.org/10.3390/math13020223), which was not consulted for this edition.
-/

namespace OMA.S_mo_456701_c2

open Finset Nat

/-- The partial Bell polynomial `B_{n,k}(x_1, ..., x_{n-k+1})`: the sum of
`n! / ∏ (c_j)! * ∏ (x_j / j!) ^ c_j` over all `c_1, ..., c_{n-k+1} ≥ 0` with `∑ c_j = k` and
`∑ j * c_j = n`. (`piAntidiag s k` is the set of the `c : ℕ → ℕ` that vanish outside `s` and have
sum `k`.) -/
def bell (n k : ℕ) (x : ℕ → ℚ) : ℚ :=
  ∑ c ∈ (piAntidiag (Icc 1 (n - k + 1)) k).filter
      (fun c => ∑ j ∈ Icc 1 (n - k + 1), j * c j = n),
    (n ! : ℚ) / (∏ j ∈ Icc 1 (n - k + 1), ((c j)! : ℚ)) *
      ∏ j ∈ Icc 1 (n - k + 1), (x j / (j ! : ℚ)) ^ c j

/-- The values `x_1, x_2, x_3, ... = 1, 0, 1, 0, 9, 0, 225, 0, ...`, that is `x_i = ((i-2)!!)^2` for
odd `i` and `x_i = 0` for even `i`. (For `i = 1` the convention `(-1)!! = 1` is meant, and
`1 - 2 = 0` in `ℕ` gives the same value `0!! = 1`.) -/
def x (i : ℕ) : ℚ := if i % 2 = 1 then ((i - 2)‼ : ℚ) ^ 2 else 0

/-- `σ_k(n)`: the sum of `1/(j_1 ... j_k)^2` over the `k`-element sets `{j_1, ..., j_k}` of integers
`0 < j < n` with the same parity as `n`. -/
def sigma (k n : ℕ) : ℚ :=
  ∑ T ∈ powersetCard k ((range n).filter (fun j => 0 < j ∧ j % 2 = n % 2)),
    ∏ j ∈ T, 1 / (j : ℚ) ^ 2

theorem main : ∀ ℓ m : ℕ, 1 ≤ ℓ →
    0 < bell (ℓ + 2 * m) ℓ x ∧ 0 < sigma ((ℓ - 1) / 2) (ℓ + 2 * m) ∧
    bell (ℓ + 2 * m + 2) ℓ x / bell (ℓ + 2 * m) ℓ x =
      ((ℓ : ℚ) + 2 * m) ^ 2 *
        (sigma ((ℓ - 1) / 2) (ℓ + 2 * m + 2) / sigma ((ℓ - 1) / 2) (ℓ + 2 * m)) := by
  sorry

end OMA.S_mo_456701_c2
