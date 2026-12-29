-- corrects: mo-187525
import Mathlib

/-!
# Universal hosts for matrices with a partition into T monochromatic rectangles

Source: https://mathoverflow.net/questions/187525
Credit: @yhay81

The source fixes `T` and considers the set `S` of all `m × m` matrices with 0-1 entries that can be
partitioned into exactly `T` monochromatic combinatorial rectangles. It asks whether there is a
square matrix `A` of side `2 ^ ((log₂ m) ^ c_T)` that contains every element of `S` as a
combinatorial rectangle and can itself be partitioned into exactly `T ^ d_T` monochromatic
combinatorial rectangles, where `c_T, d_T` are positive constants that vary with `T`.

The theorem states that the answer is yes for every `T ≥ 2`: there are `c, d > 0` depending only on
`T` such that for each `m ≥ 3` a host `A` with these properties exists.

Correction: the former edition negated the statement for all `T ≥ 1` and all `m ≥ 1`, and that
negation follows from the case `T = 1` alone. There `T ^ d = 1`, so the host is constant, while
both constant matrices belong to `S`. The case `T = 1` is excluded here. The values `m = 1` and
`m = 2` are excluded because the prescribed side is then 1 or 2 whatever `c` is.

Conventions: the side is rounded down to an integer; the rectangles of a partition are nonempty;
an occurrence chooses a set of `m` rows and a set of `m` columns of `A` and keeps their order;
occurrences of different matrices may overlap.
-/

namespace OMA.S_mo_187525_c2

/-- `A` can be partitioned into exactly `k` nonempty monochromatic combinatorial rectangles
`rows r × cols r`: every cell lies in exactly one of them, and `A` is constant on each. -/
def HasMonochromaticPartition {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (k : ℕ) : Prop :=
  ∃ (rows cols : Fin k → Finset (Fin n)) (color : Fin k → Bool),
    (∀ r, (rows r).Nonempty ∧ (cols r).Nonempty) ∧
    (∀ i j, ∃! r, i ∈ rows r ∧ j ∈ cols r) ∧
    ∀ r, ∀ i ∈ rows r, ∀ j ∈ cols r, A i j = color r

/-- `B` is the submatrix of `A` on some `m` rows and some `m` columns, in their order. -/
def Occurs {m n : ℕ} (B : Matrix (Fin m) (Fin m) Bool) (A : Matrix (Fin n) (Fin n) Bool) : Prop :=
  ∃ rows cols : Fin m → Fin n, StrictMono rows ∧ StrictMono cols ∧ A.submatrix rows cols = B

/-- The prescribed side `2 ^ ((log₂ m) ^ c)` of the host, rounded down. -/
noncomputable def side (m : ℕ) (c : ℝ) : ℕ :=
  ⌊(2 : ℝ) ^ ((Real.logb 2 (m : ℝ)) ^ c)⌋₊

theorem main : ∀ T : ℕ, 2 ≤ T → ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ m : ℕ, 3 ≤ m →
    ∃ (A : Matrix (Fin (side m c)) (Fin (side m c)) Bool) (k : ℕ),
      (k : ℝ) = (T : ℝ) ^ d ∧ HasMonochromaticPartition A k ∧
      ∀ B : Matrix (Fin m) (Fin m) Bool, HasMonochromaticPartition B T → Occurs B A := by
  sorry

end OMA.S_mo_187525_c2
