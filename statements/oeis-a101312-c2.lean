-- corrects: oeis-a101312
import Mathlib

/-!
# OEIS A101312: the Friday the 13ths pattern for the other days and weekdays

Source: https://oeis.org/A101312
Credit: @yhay81

A101312(y) is the number of Friday the 13ths in year `y`, starting at `y = 1901`. The entry calls it
basically periodic with period 28, with jumps when it passes a century that is not a leap year: at
these points, for example at a(2101), it drops back 12 entries, or equivalently skips ahead 16
entries, in the same pattern. It then conjectures that the same basic repeating pattern results for
Sunday the 22nds, Wednesday the 8ths or anything else similar, the only difference being that the
sequence starts at a different point in the pattern.

The former edition asked for one shift that is exact in all years and ignored the jumps. Here the
jumps are part of the pattern: for every day `d` from 1 to 28 and every weekday `w` there is a
starting point `k` such that, in every year `y` from 1901 on that is not itself a skipped century
year, the count is entry `y - 1901 + k` of the pattern, moved ahead by 16 for each skipped century
year from 1901 to `y`.

What is left out:
* The skipped century years 2100, 2200, 2300, 2500, ... themselves. There the description already
  fails for A101312: in 2100 if the jump is counted from the century year on, and in 2200 if it is
  counted from the following year on.
* The days 29, 30 and 31. They do not occur in every month, and the pattern does not hold for them.

Conventions: the Gregorian calendar; weekdays are numbered `0 = Monday`, ..., `4 = Friday`,
`6 = Sunday`; `weekday` is computed from the days elapsed since Monday, 1 January of year 1.

The proof uses the period of 400 years, which Pontus von Brömssen notes in a comment of the entry,
and a finite check over one such period.
-/

namespace OMA.S_oeis_a101312_c2

/-- Gregorian leap years. -/
def isLeap (y : ℕ) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

/-- The number of days in month `m` (`1 ≤ m ≤ 12`) of year `y`. -/
def monthLength (y m : ℕ) : ℕ :=
  if m = 2 then (if isLeap y then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- Days from 1 January of year 1 to 1 January of year `y` (for `y ≥ 1`). -/
def daysBeforeYear (y : ℕ) : ℕ :=
  365 * (y - 1) + (y - 1) / 4 - (y - 1) / 100 + (y - 1) / 400

/-- Days from 1 January of year `y` to the first day of month `m`. -/
def daysBeforeMonth (y m : ℕ) : ℕ :=
  ((List.range (m - 1)).map (fun i => monthLength y (i + 1))).sum

/-- The weekday of day `d` of month `m` of year `y`, with `0 = Monday`. -/
def weekday (y m d : ℕ) : ℕ :=
  (daysBeforeYear y + daysBeforeMonth y m + (d - 1)) % 7

/-- The number of months of year `y` whose `d`-th day falls on weekday `w`. -/
def count (y d w : ℕ) : ℕ :=
  ((List.range 12).filter (fun i => weekday y (i + 1) d == w)).length

/-- A101312: the number of Friday the 13ths in year `y`. -/
def a (y : ℕ) : ℕ := count y 13 4

/-- Skipped century years: the multiples of 100 that are not multiples of 400. -/
def IsSkip (y : ℕ) : Prop := y % 100 = 0 ∧ y % 400 ≠ 0

instance : DecidablePred IsSkip := fun y =>
  inferInstanceAs (Decidable (y % 100 = 0 ∧ y % 400 ≠ 0))

/-- The number of skipped century years from 1901 to `y`. -/
def skips (y : ℕ) : ℕ := ((Finset.Icc 1901 y).filter IsSkip).card

/-- The basic pattern: the 28 terms a(1901), ..., a(1928), repeated. -/
def basic (i : ℕ) : ℕ := a (1901 + i % 28)

theorem main : ∀ d w : ℕ, 1 ≤ d → d ≤ 28 → w < 7 →
    ∃ k < 28, ∀ y : ℕ, 1901 ≤ y → ¬ IsSkip y →
      count y d w = basic (y - 1901 + 16 * skips y + k) := by
  sorry

end OMA.S_oeis_a101312_c2
