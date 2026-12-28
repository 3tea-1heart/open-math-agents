-- corrects: mo-361395
import Mathlib

/-!
# The maximal number of solutions of `∑ aᵢ xᵢ = c` in a box, for weights `aᵢ = O(d 2^i)`

Source: https://mathoverflow.net/questions/361395
Credit: @yhay81

The question. The source fixes natural numbers `k, d` and natural weights `a₁, …, a_k` with
`aᵢ = O(d 2^i)`, and counts the `x ∈ ℕ^k` with all `xᵢ ≤ d` and `∑ aᵢ xᵢ = c`. It asks for a tight
bound on this number for the value of `c` that maximizes it, and says that the asker expects
roughly `O(2^k)`, for any `c`.

Conventions.
* `aᵢ = O(d 2^i)` is read literally, as an upper bound on the weights: `aᵢ ≤ A d 2^i` with a
  constant `A`. The index `i : Fin k` starts at `0`, so the source's `2^i` is `2 ^ (i.val + 1)`.
* The weights are positive. A weight `0` puts no condition on its `xᵢ`; if all weights are `0`,
  then all `(d+1)^k` vectors of the box solve the equation with `c = 0`, for a trivial reason.
* A bound for every `c` is the same as a bound for the maximizing `c`.

The answer, in three clauses. Let `mid k d` be the number of `x` in the box `{0, …, d}^k` with
`∑ xᵢ = ⌊k d / 2⌋`, the size of the middle layer of the box. (For `d = 1` it is the central binomial
coefficient `k.choose (k / 2)`. In general `(d+1)^k / (k d + 1) ≤ mid k d ≤ (d+1)^k`: by clause 1
with all weights `1`, each of the `k d + 1` layers has at most `mid k d` vectors. By inclusion and
exclusion, for `k ≥ 1` and with `h = ⌊k d / 2⌋`, it is the sum over the `j ≤ k` with `j (d+1) ≤ h` of
`(-1)^j * k.choose j * (h - j (d+1) + k - 1).choose (k - 1)`.)
1. For all positive weights and every `c` there are at most `mid k d` solutions. No upper bound on
   the weights is needed.
2. This is tight under the hypothesis of the source: for all `k` and all `d ≥ 1` there are weights
   with `1 ≤ aᵢ ≤ d 2^i` and a value `c` with exactly `mid k d` solutions (all weights equal to `1`,
   `c = ⌊k d / 2⌋`). So `mid k d` is the maximum over the allowed weights and over `c`, for every `A ≥ 1`.
3. The expected bound `O(2^k)` is false, even for weights that grow exactly like `d 2^i`: for every
   `d ≥ 4` and the weights `aᵢ = d 2^i`, no constant `C` bounds the number of solutions by `C 2^k`
   for all `k` and `c`. The constant may depend on `d`, and even on the whole infinite sequence of
   weights, because the counterexample for each `d` is one fixed sequence.

Where the argument comes from. A comment at the source points to the Littlewood-Offord circle of
ideas. For positive weights the solutions form an antichain in the product order of `{0, …, d}^k`,
since a larger vector has a larger weighted sum. Clause 1 is then the theorem of de Bruijn,
van Ebbenhorst Tengbergen and Kruyswijk (1951) that no antichain of this product of chains is larger
than the middle layer; the proof uses their decomposition into symmetric chains. So the answer to the
source's remark, whether this is a special case of known work, is yes for clause 1. Clause 3 is an
averaging argument of our own: the box has `(d+1)^k` vectors, but `∑ aᵢ xᵢ` takes at most `d 2^k`
values, so some `c` has at least `(d+1)^k / (d 2^k)` solutions, and `d + 1 > 4`.

What was wrong with the former edition. It stated an inclusion-exclusion formula from a comment,
which expresses the bounded count through unbounded counts, and not the bound that the source asks
for.

Not determined here: the source remarks that the bound on the weights spreads the solutions over a
wide range, which may mean weights of size about `d 2^i`. If the weights are also assumed to be at
least a constant times `d 2^i`, then
clause 1 still holds, but it need not be tight (for `d = 1` and `aᵢ = 2^i` every `c` has at most one
solution), and the exact order of the maximum for such weights is not determined. Clause 3 only
shows that it is not `O(2^k)` in general, namely for `d ≥ 4` and `aᵢ = d 2^i`.
-/

namespace OMA.S_mo_361395_c2

/-- The number of `x ∈ ℕ^k` with all `xᵢ ≤ d` and `∑ aᵢ xᵢ = c`. -/
noncomputable def count {k : ℕ} (a : Fin k → ℕ) (d c : ℕ) : ℕ :=
  {x : Fin k → ℕ | (∀ i, x i ≤ d) ∧ ∑ i, a i * x i = c}.ncard

/-- The size of the middle layer of the box: the number of `x ∈ ℕ^k` with all `xᵢ ≤ d` and
`∑ xᵢ = ⌊k d / 2⌋`. -/
noncomputable def mid (k d : ℕ) : ℕ :=
  {x : Fin k → ℕ | (∀ i, x i ≤ d) ∧ ∑ i, x i = k * d / 2}.ncard

/-- (1) For positive weights every `c` has at most `mid k d` solutions in the box. (2) This is
attained by weights with `1 ≤ aᵢ ≤ d 2^i`, for all `k` and `d ≥ 1`. (3) For every `d ≥ 4` and the
weights `aᵢ = d 2^i` the number of solutions is not bounded by `C 2^k` for any constant `C`. -/
theorem main :
    (∀ (k d : ℕ) (a : Fin k → ℕ), (∀ i, 1 ≤ a i) → ∀ c, count a d c ≤ mid k d) ∧
    (∀ k d : ℕ, 1 ≤ d → ∃ a : Fin k → ℕ,
      (∀ i, 1 ≤ a i ∧ a i ≤ d * 2 ^ (i.val + 1)) ∧ ∃ c, count a d c = mid k d) ∧
    (∀ d : ℕ, 4 ≤ d → ∀ C : ℝ, ∃ k c : ℕ,
      C * 2 ^ k < (count (fun i : Fin k => d * 2 ^ (i.val + 1)) d c : ℝ)) := by
  sorry

end OMA.S_mo_361395_c2
