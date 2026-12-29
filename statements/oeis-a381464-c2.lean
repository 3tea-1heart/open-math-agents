-- corrects: oeis-a381464
import Mathlib

/-!
# A381464: the greedy procedure for a(a(n)) = n a(n) never meets a conflict

Source: https://oeis.org/A381464
Credit: Sudharsan Rajendiran

The procedure: `a(1) = 1`. For `k = 2, 3, ...` in turn, if `k` equals an earlier term `a(m)`, then
`a(k) = m a(m)` is forced. Otherwise `a(k) = k + c`, where `c > 0` is the least integer such that
`k + c` is not an earlier term. Each choice of `a(k)` forces the value `a(a(k)) = k a(k)`. The
question: does this run forever without contradiction, that is, does the forced value `a(a(k))`
never fall on a position that already has one?

What changed: the original statement joined this with the claim that the shift `c` is always less
than 3, which the question does not ask.

## Conventions

* The state of the procedure is a function `v : ℕ → ℕ`, where `v i = 0` means that position `i` has
  no value yet. At the start only `v 1 = 1`. `st n` is the state after `k = n + 1`, so `k ≥ 2` is
  processed from `st (k - 2)`.
* A free choice takes the least `t ≥ 1` such that position `k + t` has no value: the positions
  beyond `k` that have one are exactly the earlier terms greater than `k`.
* `main` says that when `k` is processed, position `a(k)` has no value yet, after `a(k)` itself has
  been written. This is the check of the source.
* That the output is then the lexicographically earliest solution follows from the greedy choice. It
  is not part of `main`.
-/

namespace OMA.S_oeis_a381464_c2

/-- Choose `a(k)` from state `v`: keep a forced value, otherwise take `k + t` with the least
`t ≥ 1` such that position `k + t` is unassigned. -/
noncomputable def fill (v : ℕ → ℕ) (k : ℕ) : ℕ → ℕ :=
  if v k = 0 then Function.update v k (k + sInf {t : ℕ | 1 ≤ t ∧ v (k + t) = 0}) else v

/-- Process index `k`: choose `a(k)`, then record `a(a(k)) = k a(k)`. -/
noncomputable def step (v : ℕ → ℕ) (k : ℕ) : ℕ → ℕ :=
  Function.update (fill v k) (fill v k k) (k * fill v k k)

/-- The state after processing `k = n + 1`. -/
noncomputable def st : ℕ → ℕ → ℕ
  | 0 => fun i => if i = 1 then 1 else 0
  | n + 1 => step (st n) (n + 2)

/-- A381464(n) (offset 1), as computed by the algorithm. -/
noncomputable def a (n : ℕ) : ℕ := st (n - 1) n

/-- When `k ≥ 2` is processed, the position `a(k)` has no value yet, so no conflict arises. -/
theorem main : ∀ k : ℕ, 2 ≤ k →
    fill (st (k - 2)) k (fill (st (k - 2)) k k) = 0 := by
  sorry

end OMA.S_oeis_a381464_c2
