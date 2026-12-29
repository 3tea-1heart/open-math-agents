-- corrects: mo-119105
import Mathlib

/-!
# Bounding `N_max / N_min` when `∑ |A_i| - k + 1 ≫ p`

Source: https://mathoverflow.net/questions/119105
Credit: @yhay81

Question (MathOverflow 119105). Let `A_1, …, A_k` be subsets of `ℤ_p`, `p` prime, and let `N_min`
and `N_max` be the minimum and the maximum, over the elements `a` of `ℤ_p`, of the number of ways
to write `a = ∑ a_i` with `a_i ∈ A_i`. The asker conjectures that for `∑ |A_i| - k + 1 ≫ p` the
ratio `N_max / N_min` is bounded by a constant. `main` states this conjecture; the accompanying
proof refutes it.

What changed. The former edition assumed only `∑ |A_i| - k + 1 ≥ p`, and its counterexample has
equality there. In a comment the asker says that the case of interest is
`∑ |A_i| - k + 1 ≫ p`.

Conventions.
* `S ≫ p` is read as `S ≥ K * p` for a constant `K`; the conjecture asserts that some real
  constants `K` and `C` work for all primes `p`, all `k` and all nonempty sets `A_i`.
* That the ratio is at most `C` is written `reps A a ≤ C * reps A b` for all `a, b`. (If
  `∑ |A_i| - k + 1 ≥ p`, every element is a sum by Cauchy-Davenport, so `N_min > 0`.)

Refutation. Take `A_i = {0, 1}` and `k = K * p` with `p` large, and compare the Fourier coefficient
of the representation function at a primitive `p`-th root of unity with the bound that a ratio
at most `C` would force. An answer by Christian Elsholtz treats `∑ |A_i| - k + 1 = p` with
`A_i = {0, …, t}`, and says that for larger `k` and `t`, for example `k t ≈ 5 p`, he still expects
the sums to cluster near the expected value.

Not treated: the more general question of the source whether `N_max / N_min` can be bounded when
`∑ |A_i| - k + 1 ≥ p`, for instance by a quantity depending on `p`, `k` or the sets `A_i`.
-/

namespace OMA.S_mo_119105_c2

/-- The number of ways to write `a` as `∑ a_i` with `a_i ∈ A i`. -/
def reps {p k : ℕ} (A : Fin k → Finset (ZMod p)) (a : ZMod p) : ℕ :=
  ((Fintype.piFinset A).filter (fun v => ∑ i, v i = a)).card

/-- The conjecture: there are constants `K` and `C` such that `∑ |A_i| - k + 1 ≥ K * p` implies
`N_max ≤ C * N_min`. -/
theorem main : ∃ K C : ℝ, ∀ p : ℕ, p.Prime → ∀ (k : ℕ) (A : Fin k → Finset (ZMod p)),
    (∀ i, (A i).Nonempty) → K * p ≤ (∑ i, ((A i).card : ℝ)) - k + 1 →
    ∀ a b : ZMod p, (reps A a : ℝ) ≤ C * reps A b := by
  sorry

end OMA.S_mo_119105_c2
