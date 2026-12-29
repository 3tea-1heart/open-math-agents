-- corrects: mo-181963
import Mathlib

/-!
# Ostrowski-type expansion of real numbers

Source: https://mathoverflow.net/questions/181963
Credit: @yhay81

The question asks for a proof of the following fact. Let `α` be irrational with continued fraction
`[a_0; a_1, a_2, ...]`, let `p_n / q_n` be its `n`-th convergent in lowest terms, and let
`θ_n = q_n α - p_n`. Then every `β` in the open interval `(-α, -α + 1)` has exactly one expansion
`β = ∑ d_i θ_i` with integer digits `d_i` that satisfy the conditions (1), (2) and a condition on
the digits of even index.

The former edition stated only that the Zeckendorf representation of a natural number adds up to
that number. The expansion of real numbers, which the question is about, is stated here.

Three places of the printed text are read as follows.
* `0 ≤ d_0 < a_0` is read as `0 ≤ d_0 < a_1`, in line with the bound `d_i ≤ a_{i+1}` for `i > 0`.
  As printed, no `d_0` exists when `0 < α < 1`, because then `a_0 = 0`.
* `d_{2i} ≠ a_{i+1}` for infinitely many `i` is read as `d_{2i} ≠ a_{2i+1}` for infinitely many `i`,
  which is the reading proposed in the answer by Aaron Meyerowitz.
* The interval is `(-{α}, -{α} + 1)`, where `{α}` is the fractional part. For `0 < α < 1` this is the
  printed interval. The numbers `θ_n` and `a_{n+1}` do not change when an integer is added to `α`, so
  for other `α` the printed interval is shifted by the integer `⌊α⌋`.

As in the source, no condition is put on the digits of odd index at infinity.

Conventions: `Real.convergent α n` is Mathlib's `n`-th convergent, a rational number, so its `num` and
`den` are `p_n` and `q_n`. The infinite sum is the limit of its partial sums.
-/

namespace OMA.S_mo_181963_c2

/-- The complete quotients of `α`: `x_0 = α` and `x_{n+1} = 1 / (x_n - ⌊x_n⌋)`. -/
noncomputable def completeQuotient (α : ℝ) : ℕ → ℝ
  | 0 => α
  | n + 1 => 1 / Int.fract (completeQuotient α n)

/-- The partial quotient `a_n` of `α = [a_0; a_1, a_2, ...]`. -/
noncomputable def a (α : ℝ) (n : ℕ) : ℤ := ⌊completeQuotient α n⌋

/-- `θ_n = q_n α - p_n`, where `p_n / q_n` is the `n`-th convergent of `α` in lowest terms. -/
noncomputable def θ (α : ℝ) (n : ℕ) : ℝ :=
  ((Real.convergent α n).den : ℝ) * α - ((Real.convergent α n).num : ℝ)

/-- The conditions on the digits `d_0, d_1, d_2, ...`. -/
structure IsAdmissible (α : ℝ) (d : ℕ → ℤ) : Prop where
  zero : 0 ≤ d 0 ∧ d 0 < a α 1
  pos : ∀ i, 0 < i → 0 ≤ d i ∧ d i ≤ a α (i + 1)
  carry : ∀ i, 0 < i → d i = a α (i + 1) → d (i - 1) = 0
  even : {i : ℕ | d (2 * i) ≠ a α (2 * i + 1)}.Infinite

theorem main : ∀ α : ℝ, Irrational α →
    ∀ β ∈ Set.Ioo (-Int.fract α) (-Int.fract α + 1),
      ∃! d : ℕ → ℤ, IsAdmissible α d ∧
        Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (d i : ℝ) * θ α i)
          Filter.atTop (nhds β) := by
  sorry

end OMA.S_mo_181963_c2
