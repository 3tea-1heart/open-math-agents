import Mathlib

/-!
# Does every block of the Kolakoski sequence come back?

Source: https://arxiv.org/abs/2611.06878
Credit: @sslook

The Kolakoski sequence `1, 2, 2, 1, 1, 2, 1, 2, 2, 1, ...` is the only sequence of ones and twos,
starting with `1`, that is equal to the list of the lengths of its own runs. It is open whether it
is recurrent, i.e. whether every finite block that occurs in it occurs infinitely often
(question (1) of Mitchell, Walton and Whittaker, "Self-similarity and chain mixing of the full
Kolakoski shift", arXiv:2611.06878; the open question dates back to Kolakoski 1965).

We formalize the sequence as a function `K : ℕ → ℕ` with values in `{1, 2}`, starting with `1`,
whose runs are described by a sequence of block boundaries `s : ℕ → ℕ`: `s 0 = 0`,
`s (n + 1) = s n + K n`, and the `n`-th block `[s n, s (n + 1))` consists of `1`s when `n` is even
and of `2`s when `n` is odd. So the length of the `n`-th run of `K` is exactly `K n`: `K` is the
list of the lengths of its own runs.
-/

namespace OMA.S_kolakoski_recurrent

/-- `K` is the Kolakoski sequence: it takes only the values `1` and `2`, it starts with `1`, and
it equals the list of the lengths of its own runs (the `n`-th run of `K` has length `K n`, and the
runs alternate between `1` and `2`, beginning with a run of `1`s). -/
def IsKolakoski (K : ℕ → ℕ) : Prop :=
  (∀ n, K n = 1 ∨ K n = 2) ∧ K 0 = 1 ∧
    ∃ s : ℕ → ℕ, s 0 = 0 ∧ (∀ n, s (n + 1) = s n + K n) ∧
      ∀ n i, s n ≤ i → i < s (n + 1) → K i = if n % 2 = 0 then 1 else 2

/-- Every finite block of the Kolakoski sequence that occurs in it occurs infinitely often: the
block of length `n` starting at position `i` starts again at some position `j ≥ N`, for every `N`. -/
theorem main :
    ∀ K : ℕ → ℕ, IsKolakoski K → ∀ i n N : ℕ,
      ∃ j : ℕ, N ≤ j ∧ ∀ t : ℕ, t < n → K (j + t) = K (i + t) := by
  sorry

end OMA.S_kolakoski_recurrent
