-- corrects: wp-what-is-the-maximum-number-of-givens-for-a-minimal-puzzle
import Mathlib

/-!
# The largest number of givens in a minimal Sudoku puzzle

Source: https://en.wikipedia.org/wiki/Mathematics_of_Sudoku#Maximum_number_of_givens
Formalization: AI-generated, corrected version.
Credit: @Genbox (original statement); corrected version compiled and checked by @EternalNeww.

The question. A puzzle is minimal if it has exactly one solution and removing any one of its givens
leaves a puzzle with more than one solution. What is the largest number of givens in a minimal
`9 × 9` Sudoku puzzle?

The source says that minimal puzzles with `40` givens exist and that `40` is believed to be the
maximum, which is not proved. The direction stated here is: the maximum is `40`. A minimal puzzle with
at least `41` givens refutes the statement.

What was wrong with the former edition: it only said that a minimal puzzle with `40` givens exists.

Conventions. Rows, columns and digits are numbered `0, …, 8`. The box of the cell `(r, c)` is given by
`r / 3` and `c / 3`. In a filled grid with nine digits, each digit occurs exactly once in every row,
column and box as soon as no digit occurs twice there.
-/

namespace OMA.S_wp_what_is_the_maximum_number_of_givens_for_a_minimal_puzzle_c2

/-- A completely filled array: `b r c` is the digit in row `r` and column `c`. -/
abbrev Board : Type := Fin 9 → Fin 9 → Fin 9

/-- A partially filled array: `none` is an empty cell. -/
abbrev Puzzle : Type := Fin 9 → Fin 9 → Option (Fin 9)

/-- No digit occurs twice in a row, in a column or in a box. -/
def IsSudokuGrid (b : Board) : Prop :=
  (∀ r c c' : Fin 9, b r c = b r c' → c = c') ∧
  (∀ r r' c : Fin 9, b r c = b r' c → r = r') ∧
  (∀ r c r' c' : Fin 9, (r : ℕ) / 3 = (r' : ℕ) / 3 → (c : ℕ) / 3 = (c' : ℕ) / 3 →
    b r c = b r' c' → r = r' ∧ c = c')

/-- `b` is a Sudoku grid that agrees with all givens of `P`. -/
def Solves (P : Puzzle) (b : Board) : Prop :=
  IsSudokuGrid b ∧ ∀ r c d : Fin 9, P r c = some d → b r c = d

/-- The puzzle `P` with the cell `(r, c)` emptied. -/
def remove (P : Puzzle) (r c : Fin 9) : Puzzle :=
  fun r' c' => if r' = r ∧ c' = c then none else P r' c'

/-- `P` has exactly one solution, and more than one after the removal of any given. -/
def IsMinimal (P : Puzzle) : Prop :=
  (∃! b : Board, Solves P b) ∧
  ∀ r c : Fin 9, P r c ≠ none →
    ∃ b b' : Board, b ≠ b' ∧ Solves (remove P r c) b ∧ Solves (remove P r c) b'

/-- The number of givens of `P`. -/
def givens (P : Puzzle) : ℕ :=
  (Finset.univ.filter fun x : Fin 9 × Fin 9 => (P x.1 x.2).isSome = true).card

/-- The largest number of givens in a minimal Sudoku puzzle is `40`. -/
theorem main : IsGreatest {m : ℕ | ∃ P : Puzzle, IsMinimal P ∧ givens P = m} 40 := by
  sorry

end OMA.S_wp_what_is_the_maximum_number_of_givens_for_a_minimal_puzzle_c2
