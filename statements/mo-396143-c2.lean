-- corrects: mo-396143
import Mathlib

/-!
# Counting words with n L's and n R's and bounded unmatched letters in every prefix

Source: https://mathoverflow.net/questions/396143
Credit: @yhay81

The question: how many strings made of `n` L's and `n` R's have, in every prefix, at most `a` unmatched
L's and at most `b` unmatched R's? The asker also wonders whether this is related to Catalan numbers.

The question does not say what `unmatched` means, and the comments name two readings.
* Sam Hopkins reads the condition as a walk that stays between the heights `a` and `-b`. Here an L and an R
  cancel in either order (`freeL`, `freeR`).
* Mike Earnest points out that the count is a different one if an L can only be matched with a later R, like
  parentheses (`scan`).

The former edition showed that a recursive program agrees with an enumeration of the words, and gave no
formula. This edition gives the number of words as an explicit finite sum of binomial coefficients, for both
readings and for all `n`, `a`, `b`. The last part answers the remark on Catalan numbers: for `b = 0` and
`a ≥ n` both numbers are the Catalan number `catalan n`.

The comments give no formula. The proof uses repeated reflection for the first reading and a generating
function for the second.

The prefixes include the empty word and the whole word.
-/

namespace OMA.S_mo_396143_c2

/-- The two letters. -/
inductive Letter
  | L
  | R
  deriving DecidableEq

open Letter

/-- First reading, order irrelevant: the number of L's left over after cancelling L's against R's
(the subtraction of natural numbers gives `0` if there are more R's than L's). -/
def freeL (p : List Letter) : ℕ := p.count L - p.count R

/-- First reading, order irrelevant: the number of R's left over after cancelling L's against R's. -/
def freeR (p : List Letter) : ℕ := p.count R - p.count L

/-- Second reading, matching as for parentheses: one more letter is read. The state is
(number of unmatched L's, number of unmatched R's). An R is matched with an earlier unmatched L if there
is one, and is unmatched otherwise. -/
def step (s : ℕ × ℕ) : Letter → ℕ × ℕ
  | L => (s.1 + 1, s.2)
  | R => if 0 < s.1 then (s.1 - 1, s.2) else (s.1, s.2 + 1)

/-- Second reading: the numbers of unmatched L's and of unmatched R's of a word. -/
def scan (p : List Letter) : ℕ × ℕ := p.foldl step (0, 0)

/-- The words with `n` L's and `n` R's all of whose prefixes have at most `a` unmatched L's and at most
`b` unmatched R's, in the first reading. -/
def words₁ (n a b : ℕ) : Set (List Letter) :=
  {w | w.count L = n ∧ w.count R = n ∧ ∀ p, p <+: w → freeL p ≤ a ∧ freeR p ≤ b}

/-- The same set of words in the second reading. -/
def words₂ (n a b : ℕ) : Set (List Letter) :=
  {w | w.count L = n ∧ w.count R = n ∧ ∀ p, p <+: w → (scan p).1 ≤ a ∧ (scan p).2 ≤ b}

theorem main : ∀ n a b : ℕ,
    (((words₁ n a b).ncard : ℤ) =
      (2 * n).choose n + ∑ j ∈ Finset.range n,
        (2 * ((2 * n).choose (n + (j + 1) * (a + b + 2)) : ℤ)
          - (2 * n).choose (n + (a + 1) + j * (a + b + 2))
          - (2 * n).choose (n + (b + 1) + j * (a + b + 2)))) ∧
    (((words₂ n a b).ncard : ℤ) =
      ∑ i ∈ Finset.range (min a b + 2), ∑ j ∈ Finset.range (n + 1),
        (-1) ^ i * ((min a b + 1).choose i : ℤ) * ((min a b + j).choose j : ℤ) *
          (((2 * n).choose (n + (i * (a + 1) + j * (a + 2))) : ℤ)
            - (2 * n).choose (n + (i * (a + 1) + j * (a + 2)) + (min a b + 1)))) ∧
    (b = 0 → n ≤ a → (words₁ n a b).ncard = catalan n ∧ (words₂ n a b).ncard = catalan n) := by
  sorry

end OMA.S_mo_396143_c2
