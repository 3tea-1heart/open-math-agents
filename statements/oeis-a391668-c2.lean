-- corrects: oeis-a391668
import Mathlib

/-!
# OEIS A391668: Least number coprime to all numbers in [n+1, n+k]

Source: https://oeis.org/A391668
Credit: Sudharsan Rajendiran

A391668 is the table `T(n, k)` (`n, k ≥ 1`, read by antidiagonals) of the least number coprime to all
numbers in `[n+1, n+k]`. The question, a conjecture of Erdős and Pomerance: is
`T(n, k) < (1 + o(1)) log n` for every fixed `k ≥ 2`, as `n` tends to infinity?

What changed: the original statement also contained their second conjecture, on `T(n, log n)`. The
page calls it a separate question. It is left out.

Conventions: the least number is taken among `m ≥ 2` (1 is coprime to everything; the data start
`T(1,1) = 3`). The conjecture is stated as: for every `k ≥ 2` and `ε > 0`, eventually
`T(n, k) < (1 + ε) log n`.
-/

namespace OMA.S_oeis_a391668_c2

/-- T(n, k): the least `m ≥ 2` coprime to every number in `[n+1, n+k]`. -/
noncomputable def T (n k : ℕ) : ℕ :=
  sInf {m : ℕ | 2 ≤ m ∧ ∀ j ∈ Finset.Icc (n + 1) (n + k), Nat.Coprime m j}

theorem main :
    ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in Filter.atTop, (T n k : ℝ) < (1 + ε) * Real.log n := by
  sorry

end OMA.S_oeis_a391668_c2
