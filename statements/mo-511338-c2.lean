-- corrects: mo-511338
import Mathlib

/-!
# Frankl-like conjecture for `k`-union-closed families: the cases `k = n - 1` and `k = n - 2`

Source: https://mathoverflow.net/questions/511338
Credit: @yhay81

A family `F` of subsets of `[n]` is `k`-union-closed if for every `A ⊆ [n]` with `|A| ≥ k` the union
of the members of `F` contained in `A` belongs to `F`. The source conjectures: if `F` is
`k`-union-closed with union `[n]` and `x_1, ..., x_n ≥ 2^(k-1) - 1` are real, then for some `i`
`∑_{S ∈ F, i ∈ S} ∏_{j ∈ S} x_j ≥ x_i ∑_{S ∈ F, i ∉ S} ∏_{j ∈ S} x_j`.
After stating it, the asker writes `I would like to see solutions` for the cases `k = n - 1`
and `k = n - 2`, and other nontrivial cases. The theorem states the conjecture in these two named
cases, for every `n` with `k ≥ 2`.

What was wrong with the former edition: it allowed `k = 1`, where the lower bound on the `x_i` is `0`,
and it was refuted only there (`n = 2`, `F = {∅, [2]}`, `x_i = 1/2`). The source presents `k = 2` as
the generalization of Frankl's conjecture, so `k ≥ 2` is assumed here.

Not treated: the conjecture for other pairs `(n, k)` (for `k = n` the source links a proof), and the request for a better bound than
`2^(k-1) - 1`.

Conventions: `[n]` is `Fin n`; the union of an empty subfamily is `∅`.

Argument: the answer by Choice1979 on the source page proves `k = n - 1` for `n ≥ 4` and `k = n - 2`
for `n ≥ 6` by weighing the missing sets. The proof uses that argument there and treats the
remaining pairs `(n, k) = (3, 2), (4, 2), (5, 3)` separately.
-/

namespace OMA.S_mo_511338_c2

/-- `F` is `k`-union-closed: for every `A` with at least `k` elements, the union of all members of
`F` contained in `A` is a member of `F`. -/
def KUnionClosed {n : ℕ} (k : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A : Finset (Fin n), k ≤ A.card → (F.filter fun S => S ⊆ A).sup id ∈ F

/-- The conjecture of the source for given `n` and `k`. -/
def ConjectureFor (n k : ℕ) : Prop :=
  ∀ F : Finset (Finset (Fin n)), KUnionClosed k F → F.sup id = Finset.univ →
    ∀ x : Fin n → ℝ, (∀ j, (2 : ℝ) ^ (k - 1) - 1 ≤ x j) →
      ∃ i : Fin n, ∑ S ∈ F with i ∈ S, ∏ j ∈ S, x j ≥
        x i * ∑ S ∈ F with i ∉ S, ∏ j ∈ S, x j

/-- The conjecture holds for `k = n - 1` and for `k = n - 2` (with `k ≥ 2`). -/
theorem main : ∀ n k : ℕ, 2 ≤ k → (n = k + 1 ∨ n = k + 2) → ConjectureFor n k := by
  sorry

end OMA.S_mo_511338_c2
