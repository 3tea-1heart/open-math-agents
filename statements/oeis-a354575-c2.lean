-- corrects: oeis-a354575
import Mathlib

/-!
# A354575: coprime neighbours with distinct signed differences

Source: https://oeis.org/A354575
Credit: Sudharsan Rajendiran

`a 1 = 1`, and for `n > 1` the term `a n` is the smallest positive integer that has not yet
appeared, is coprime to `a (n - 1)` and gives a signed difference `a n - a (n - 1)` different from
all earlier differences. The question: does every positive integer appear, that is, is the
sequence a permutation of the positive integers?

What changed: the original statement also said that the only fixed points are 1, 2, 8 and 35. The
source only mentions this as an observation. It is left out.

`terms k` is the list `[a (k + 1), ..., a 1]`, newest first. A next term always exists, so `sInf`
is never taken over the empty set. `a 0` is not used.
-/

namespace OMA.S_oeis_a354575_c2

/-- Signed differences of a newest-first list: `[x₁ - x₂, x₂ - x₃, ...]`. -/
def diffs (L : List ℕ) : List ℤ := List.zipWith (fun x y => (x : ℤ) - y) L L.tail

/-- The next term after the newest-first list `L`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.Coprime m (L.headD 0) ∧ ((m : ℤ) - L.headD 0) ∉ diffs L}

/-- `terms k = [a(k+1), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A354575(n), for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

/-- The sequence is a permutation of the positive integers. -/
theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a354575_c2
