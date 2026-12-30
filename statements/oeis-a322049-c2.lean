-- corrects: oeis-a322049
import Mathlib

/-!
# A322049: limit of the rows of the knight's-move automaton triangle

Source: https://oeis.org/A322049
Credit: Sudharsan Rajendiran

On the infinite square grid start with one ON cell. At each step every OFF cell with exactly one
ON cell among its 8 knight's-move neighbours turns ON, and ON cells stay ON. The number of cells
turned ON at each step, divided by 8, is written as a triangle with rows of lengths 1, 2, 4, 8,
and so on. The rows converge to a sequence `a`. The question: is the ratio `a n / n`, for `n ≥ 1`,
unbounded?

What changed: the original statement joined eight more claims, on the places where `a` takes the
values 8, 33, 34, 45, 46 and 49. The page does not ask them. They are left out.

## Conventions

* `gen m` is the set of ON cells at generation `m + 1`, so `gen 0` is the initial cell.
* `limSeq j` is the eventual value of the entry `j` of the row `k` as `k` grows, or 0 if there is
  none. The page says that a shift of the index does not matter for the question.
-/

namespace OMA.S_oeis_a322049_c2

/-- The 8 knight-move offsets. -/
def knight : Finset (ℤ × ℤ) :=
  {(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)}

/-- The knight-move neighbors of a cell. -/
def nbrs (c : ℤ × ℤ) : Finset (ℤ × ℤ) := knight.image (fun d => c + d)

/-- `gen m`: the ON cells at generation m + 1 of the knight-move Ulam-Warburton automaton (A319018). -/
def gen : ℕ → Finset (ℤ × ℤ)
  | 0 => {(0, 0)}
  | m + 1 =>
    gen m ∪ ((gen m).biUnion nbrs).filter
      (fun c => c ∉ gen m ∧ ((nbrs c).filter (fun d => d ∈ gen m)).card = 1)

/-- A322050(n) = A319019(n)/8 = (A319018(n) - A319018(n-1))/8 for n >= 2. -/
def b (n : ℕ) : ℕ := ((gen (n - 1)).card - (gen (n - 2)).card) / 8

/-- Entry j (0 <= j < 2^k) of row k of the triangle A322050. -/
def row (k j : ℕ) : ℕ := b (2 ^ k + 1 + j)

open Classical in
/-- A322049: the limit of the rows, i.e. the eventual value of entry j of row k (0 if none). -/
noncomputable def limSeq (j : ℕ) : ℕ :=
  if h : ∃ c : ℕ, ∃ K : ℕ, ∀ k ≥ K, row k j = c then Classical.choose h else 0

/-- The ratio `a n / n` is unbounded. -/
theorem main :
    ∀ C : ℚ, ∃ n : ℕ, 0 < n ∧ C < (limSeq n : ℚ) / n := by
  sorry

end OMA.S_oeis_a322049_c2
