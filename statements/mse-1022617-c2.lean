-- corrects: mse-1022617
import Mathlib

/-!
# A Gilbreath-type triangle with "next term at least as large" differences

Source: https://math.stackexchange.com/questions/1022617
Formalization: AI-generated, corrected version.
Credit: the original statement names no author; corrected version by the Left to Solve team.

The question. Row `0` is the list of the first `n` primes. From a row `(a₁, …, a_L)` the next row
is built left to right: for each `i`, let `i' > i` be the smallest index with `a_{i'} ≥ a_i` and
write `a_{i'} - a_i`; the new row stops just before the first `i` for which no such `i'` exists.
Prove or disprove: for every `n ≥ 1`, every nonempty row after the first begins with `1`.

What changed. The original statement took the infinite sequence of all primes, left out the entries
without a successor instead of stopping there, and claimed that every row has a first entry. The
question is about the first `n` primes and about nonempty rows only. Here the rows are finite lists,
cut as in the source, and an empty row is allowed.
-/

namespace OMA.S_mse_1022617_c2

/-- The next row. The head `a` gives `b - a`, where `b` is the first later entry with `a ≤ b`;
the new row stops at the first entry that has no such `b`. -/
def nextRow : List ℕ → List ℕ
  | [] => []
  | a :: l =>
    match l.find? (fun b => decide (a ≤ b)) with
    | some b => (b - a) :: nextRow l
    | none => []

/-- Row `r` of the triangle built from the first `n` primes. -/
noncomputable def row (n r : ℕ) : List ℕ :=
  (nextRow^[r]) ((List.range n).map (Nat.nth Nat.Prime))

/-- Every nonempty row after row `0` begins with `1`. -/
theorem main : ∀ n r : ℕ, 1 ≤ n → 1 ≤ r → row n r ≠ [] → (row n r).head? = some 1 := by
  sorry

end OMA.S_mse_1022617_c2
