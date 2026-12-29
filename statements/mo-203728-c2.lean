-- corrects: mo-203728
import Mathlib

/-!
# The expected maximal number of left-to-right minima over the suffixes of a random permutation

Source: https://mathoverflow.net/questions/203728
Credit: @yhay81

For a permutation `ρ` of `[1, n]` let `l_i` be the number of left-to-right minima of the suffix
`ρ_i, ..., ρ_n`. The source asks about `E[max(l_1, ..., l_n)]` for a uniformly random `ρ`: whether
its value is known and, if not, how to compute or upper-bound it. The asker suspects that it is
`O(H_n)`, where `H_n` is the `n`-th harmonic number.

This edition states that suspected bound, together with the explicit inequalities
`H_n ≤ E[max(l_1, ..., l_n)] ≤ e * H_n` for every `n ≥ 1`.

The former edition stated only `E[l_1] = H_n` for `n ≤ 5`, a fact which the source recalls as known;
the maximum over the suffixes did not occur in it.

Conventions: positions and values are `0, ..., n - 1`; the first entry of a suffix counts as a
left-to-right minimum; the expectation is the average over all `n!` permutations.

Not treated: an exact formula for the expectation, and the sharper claim `E[max] ~ H_n` made in the
answer by Douglas Zare, which is neither used nor confirmed here. The proof uses the idea of that answer to bound the maximum by a sum over
all suffixes, with exponential moments of the `l_i` in place of the tail estimates given there.
-/

namespace OMA.S_mo_203728_c2

/-- `l_i`: the number of left-to-right minima of the suffix of `ρ` that starts at position `i`,
that is, of positions `j ≥ i` with `ρ j < ρ k` for all `k` with `i ≤ k < j`. -/
def suffixMinima {n : ℕ} (ρ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n => i ≤ j ∧ ∀ k : Fin n, i ≤ k → k < j → ρ j < ρ k).card

/-- `max(l_1, ..., l_n)`. -/
def maxSuffixMinima {n : ℕ} (ρ : Equiv.Perm (Fin n)) : ℕ :=
  Finset.univ.sup (suffixMinima ρ)

/-- `E[max(l_1, ..., l_n)]` for a uniformly random permutation of `n` elements. -/
noncomputable def expectedMax (n : ℕ) : ℝ :=
  (∑ ρ : Equiv.Perm (Fin n), (maxSuffixMinima ρ : ℝ)) / (n.factorial : ℝ)

theorem main :
    (expectedMax =O[Filter.atTop] fun n : ℕ => (harmonic n : ℝ)) ∧
    ∀ n : ℕ, 1 ≤ n →
      (harmonic n : ℝ) ≤ expectedMax n ∧ expectedMax n ≤ Real.exp 1 * (harmonic n : ℝ) := by
  sorry

end OMA.S_mo_203728_c2
