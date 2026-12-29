-- corrects: arxiv-1805.10646
import Mathlib

/-!
# P(3,n) = 4n - 2 for palindromes in starlike trees, over all alphabets

Source: https://arxiv.org/abs/1805.10646
Credit: @yhay81

Amy Glen, Jamie Simpson and W. F. Smyth, *Palindromes in starlike trees*. A (k,n)-starlike tree
consists of k paths (branches) of n edges that share one end vertex, the centre. Every edge carries
one letter of an alphabet. P(k,n) is the maximum number of distinct non-empty palindromes that can
be read along the paths of such a tree. The body of the paper states the conjecture:
for all n ≥ 2, P(3,n) = 4n - 2.

What is corrected: the former edition fixes the two-letter alphabet, which is how the abstract words
the conjecture. In the body P(3,n) is not restricted to two letters (the paper compares binary and
larger alphabets when it discusses its table of values), so here the maximum is taken over all
labellings by all alphabets.

Conventions: a branch is the list of its n labels, read from the centre outwards. Every path of the
tree is part of a path between two leaves, and a palindrome reads the same in both directions, so the
palindromes of the tree are the non-empty palindromic factors of the three leaf-to-leaf words.
The number 4n - 2 is a natural number subtraction, and n ≥ 2, so nothing is truncated.

Not treated: the paper adds that similar conjectures can be made for larger k; it does not state them.
-/

namespace OMA.S_arxiv_1805_10646_c2

/-- The words read between two leaves of the tree with branches `x`, `y`, `z`. -/
def leafWords {α : Type} (x y z : List α) : List (List α) :=
  [x.reverse ++ y, x.reverse ++ z, y.reverse ++ z]

/-- The distinct non-empty palindromes in the tree with branches `x`, `y`, `z`. -/
def treePalindromes {α : Type} (x y z : List α) : Set (List α) :=
  {p | p ≠ [] ∧ p.reverse = p ∧ ∃ w ∈ leafWords x y z, p <:+: w}

/-- The numbers of palindromes that occur in (3,n)-starlike trees, over all alphabets `α` and all
labellings. The conjecture says that the largest of them, P(3,n), is `4 * n - 2`. -/
def palindromeCounts (n : ℕ) : Set ℕ :=
  {m | ∃ (α : Type) (x y z : List α), x.length = n ∧ y.length = n ∧ z.length = n ∧
    (treePalindromes x y z).ncard = m}

theorem main : ∀ n : ℕ, 2 ≤ n → IsGreatest (palindromeCounts n) (4 * n - 2) := by
  sorry

end OMA.S_arxiv_1805_10646_c2
