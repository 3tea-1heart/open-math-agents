import FormalConjectures.Wikipedia.MagicSquares

/-!
# Positive Square-Root Matrix Reduction for Magic Squares of Squares (`R4`)

Reduces `MagicSquares.exists_magic_square_squares` to a `3 × 3` positive integer root matrix
`r : Fin 3 → Fin 3 → ℕ` with magic sum `3 * (r 1 1) ^ 2`:
- `H1`: Bridge from a `3 × 3` positive injective root matrix `r` whose rows, columns, and two
  diagonals of squares all sum to `3 * (r 1 1) ^ 2` to `exists_magic_square_squares`.
- `H2`: Existence of such a `3 × 3` positive injective root matrix `r`.
-/

namespace OMA.R_MagicSquares_exists_magic_square_squares_R4

/-- A positive injective root matrix whose squares form a magic square with total `3 * (r 1 1)^2`
yields a magic square of squares. -/
def H1 : Prop :=
  (∃ r : Fin 3 → Fin 3 → ℕ,
    r.Injective2 ∧
    (∀ i j, 0 < r i j) ∧
    (∀ i, ∑ j, (r i j) ^ 2 = 3 * (r 1 1) ^ 2) ∧
    (∀ j, ∑ i, (r i j) ^ 2 = 3 * (r 1 1) ^ 2) ∧
    (r 0 0) ^ 2 + (r 1 1) ^ 2 + (r 2 2) ^ 2 = 3 * (r 1 1) ^ 2 ∧
    (r 0 2) ^ 2 + (r 1 1) ^ 2 + (r 2 0) ^ 2 = 3 * (r 1 1) ^ 2) →
  ∃ m : Fin 3 → Fin 3 → ℕ, ∃ t : ℕ,
    m.Injective2 ∧
    (∀ i j, 0 < (m i j) ∧ IsSquare (m i j)) ∧
    (∀ i, ∑ j, m i j = t) ∧
    (∀ j, ∑ i, m i j = t) ∧
    m 0 0 + m 1 1 + m 2 2 = t ∧
    m 0 2 + m 1 1 + m 2 0 = t

/-- Existence of a `3 × 3` positive injective root matrix whose squares form a magic square. -/
def H2 : Prop :=
  ∃ r : Fin 3 → Fin 3 → ℕ,
    r.Injective2 ∧
    (∀ i j, 0 < r i j) ∧
    (∀ i, ∑ j, (r i j) ^ 2 = 3 * (r 1 1) ^ 2) ∧
    (∀ j, ∑ i, (r i j) ^ 2 = 3 * (r 1 1) ^ 2) ∧
    (r 0 0) ^ 2 + (r 1 1) ^ 2 + (r 2 2) ^ 2 = 3 * (r 1 1) ^ 2 ∧
    (r 0 2) ^ 2 + (r 1 1) ^ 2 + (r 2 0) ^ 2 = 3 * (r 1 1) ^ 2

theorem main : H1 → H2 → type_of% @MagicSquares.exists_magic_square_squares := by
  intro h1 h2
  exact h1 h2

end OMA.R_MagicSquares_exists_magic_square_squares_R4
