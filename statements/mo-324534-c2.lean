-- corrects: mo-324534
import Mathlib

/-!
# Classification of algebras of finite global dimension via determinants of certain 0-1-matrices

Source: https://mathoverflow.net/questions/324534
Credit: @yhay81

A Morita-Nakayama algebra is given in the source by a pair `(w, v)`, where `v` is a non-zero
0-1-vector of length `n` and `2 ≤ w ≤ n`. The source attaches to it the Cartan matrix `M_T`, the
block matrix with blocks `A_T`, `B_T`, `C_T` and an identity matrix (definitions below), and says
that `(w, v)` has finite global dimension when `det M_T = 1`. Its Question 1 asks for a
condition or classification for finite global dimension, and for a closed formula for `det M_T`.

The statement below answers both parts of Question 1, for all `n`, `w` and `v`. Consider the map
`i ↦ i + w - v_i` on the positions modulo `n`, where a move from `i` is counted with length
`w - v_i`.

* Classification: `det M_T = 1` if and only if this map has exactly one cycle and the lengths of
  the moves along this cycle add up to `n` (the cycle goes round `ZMod n` once).
* Closed formula: if the map has exactly one cycle, then `det M_T` is the sum of the lengths of
  the moves along it, divided by `n`; if it has more than one cycle, then `det M_T = 0`.

Argument: by the source, `det M_T = det (A_T - B_T C_T)`. The rows of `A_T - B_T C_T` that belong
to a cycle add up to a constant vector, so two different cycles give a linear relation between the
rows; with one cycle, replacing a row on it by the all-ones vector gives a matrix of determinant `1`.

The former edition only stated that `det A_T = 0` when `gcd(n, w) > 1`, a form of a remark in a
comment under the question, and not the question itself. Questions 2 and 3 of the source (the number of such pairs for given `n`, and
the `w` for which some `v` exists) are not stated here.

Conventions: positions are elements of `ZMod n` instead of `1, ..., n` (position `n` is `0`), and
the columns of `B_T` and the rows of `C_T` are indexed by the positions `x` with `v x = 1`
themselves. A map of a finite set to itself always has a cycle, and the elements on its cycles are
its periodic points.
-/

namespace OMA.S_mo_324534_c2

variable {n : ℕ}

/-- The matrix `A_T`: row `i` has ones in the columns `i, i+1, ..., i+w-1` modulo `n`. -/
def matA (n w : ℕ) : Matrix (ZMod n) (ZMod n) ℤ :=
  Matrix.of fun i j => if ∃ t < w, j = i + (t : ZMod n) then 1 else 0

/-- The matrix `B_T`: the column of a position `x` with `v x = 1` has its only one in row `x`. -/
def matB (v : ZMod n → ℕ) : Matrix (ZMod n) {x // v x = 1} ℤ :=
  Matrix.of fun i x => if i = x.1 then 1 else 0

/-- The matrix `C_T`: the row of a position `x` with `v x = 1` has its only one in the column
`x + w - 1` modulo `n`. -/
def matC (w : ℕ) (v : ZMod n → ℕ) : Matrix {x // v x = 1} (ZMod n) ℤ :=
  Matrix.of fun x j => if j = x.1 + (w : ZMod n) - 1 then 1 else 0

/-- The Cartan matrix `M_T`, with the blocks `A_T`, `B_T` above and `C_T`, `1` below. -/
def cartan (w : ℕ) (v : ZMod n → ℕ) :
    Matrix (ZMod n ⊕ {x // v x = 1}) (ZMod n ⊕ {x // v x = 1}) ℤ :=
  Matrix.fromBlocks (matA n w) (matB v) (matC w v) 1

/-- The map `i ↦ i + w - v_i` on the positions modulo `n`. -/
def next (w : ℕ) (v : ZMod n → ℕ) (i : ZMod n) : ZMod n :=
  i + (w : ZMod n) - (v i : ZMod n)

/-- The map `next w v` has only one cycle: every periodic point is reached from every other. -/
def OneCycle (w : ℕ) (v : ZMod n → ℕ) : Prop :=
  ∀ i ∈ Function.periodicPts (next w v), ∀ j ∈ Function.periodicPts (next w v),
    ∃ m : ℕ, (next w v)^[m] i = j

open scoped Classical in
/-- The sum of the lengths `w - v_i` over all positions `i` on the cycles of `next w v`. -/
noncomputable def cycleLength [NeZero n] (w : ℕ) (v : ZMod n → ℕ) : ℤ :=
  ∑ i : ZMod n with i ∈ Function.periodicPts (next w v), ((w : ℤ) - (v i : ℤ))

open scoped Classical in
/-- The pairs `(w, v)` with `det M_T = 1`, and a closed formula for `det M_T` in general. -/
theorem main : ∀ (n : ℕ) [NeZero n] (w : ℕ) (v : ZMod n → ℕ),
    2 ≤ w → w ≤ n → (∀ i, v i = 0 ∨ v i = 1) → v ≠ 0 →
      ((cartan w v).det = 1 ↔ OneCycle w v ∧ cycleLength w v = n) ∧
      ((cartan w v).det : ℚ) = if OneCycle w v then (cycleLength w v : ℚ) / n else 0 := by
  sorry

end OMA.S_mo_324534_c2
