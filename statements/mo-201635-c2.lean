-- corrects: mo-201635
import Mathlib

/-!
# The two sequences for sets of positive integers avoiding a + b = c

Source: https://mathoverflow.net/questions/201635
Credit: @yhay81

The source recalls two sequences for sets without a 3-term arithmetic progression, OEIS A003278 and
A065825, and asks for known sequences or results `in either of the above formulations` when the
obstacle is `a + b = c` instead. This edition determines the analogue of both sequences.

* First formulation. We follow the OEIS entry of A003278 (the paraphrase in the source is less
  precise): each term is the smallest positive integer larger than all previous terms such that the
  terms chosen so far, together with it, avoid the obstacle.
* Second formulation (A065825): the smallest `k` such that `{1, ..., k}` contains a set of `n`
  numbers that avoids the obstacle, for every `n ≥ 1`.

The source does not say whether `a = b` counts as an obstacle, so both readings are answered:

* `a = b` counts: the first sequence is 1, 3, 5, 7, ... and the second is `2n - 1`;
* only `a ≠ b` counts: the first sequence is 1, 2, 4, 7, 10, 13, ... (steps of 3 from 4 on), and the
  second is 1 for `n = 1` and `2n - 2` for `n ≥ 2`.

The former edition only said that sets of every finite size avoiding `a + b = c` exist; it treated
neither of the two sequences.

Not treated: the variant raised in the comments by user17348, where the set must also avoid 3-term
arithmetic progressions and a shifted relation. The asker replies that this is what he was really
looking for and that the question as posted is an intermediate case; the edition treats the question
as posted. Gerry Myerson points to the literature on sum-free sets in a comment.

Convention: the sequences are indexed from 0 in Lean, so `g 0` is the first term.
-/

namespace OMA.S_mo_201635_c2

/-- No `a, b, c` in `s` with `a + b = c`, where `a = b` is allowed. -/
def Avoids (s : Set ℕ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a + b ≠ c

/-- No `a, b, c` in `s` with `a ≠ b` and `a + b = c`. -/
def AvoidsDistinct (s : Set ℕ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a + b ≠ c

/-- `g` is the greedy sequence for the property `P`: every term `g n` is the smallest positive
integer `k` that is larger than all previous terms and for which the set of the previous terms
together with `k` has the property `P`. -/
def IsGreedy (P : Set ℕ → Prop) (g : ℕ → ℕ) : Prop :=
  ∀ n, IsLeast {k : ℕ | 0 < k ∧ (∀ i < n, g i < k) ∧ P (insert k (g '' {i | i < n}))} (g n)

/-- `k` is the smallest number for which `{1, ..., k}` contains a set of `n` numbers with the
property `P`. -/
def IsLeastRange (P : Set ℕ → Prop) (n k : ℕ) : Prop :=
  IsLeast {k : ℕ | ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 k ∧ s.card = n ∧ P (s : Set ℕ)} k

theorem main :
    (∀ g : ℕ → ℕ, IsGreedy Avoids g ↔ ∀ n, g n = 2 * n + 1) ∧
    (∀ n k : ℕ, 1 ≤ n → (IsLeastRange Avoids n k ↔ k = 2 * n - 1)) ∧
    (∀ g : ℕ → ℕ, IsGreedy AvoidsDistinct g ↔
      g 0 = 1 ∧ g 1 = 2 ∧ ∀ n, g (n + 2) = 3 * n + 4) ∧
    (∀ k : ℕ, IsLeastRange AvoidsDistinct 1 k ↔ k = 1) ∧
    (∀ n k : ℕ, 2 ≤ n → (IsLeastRange AvoidsDistinct n k ↔ k = 2 * n - 2)) := by
  sorry

end OMA.S_mo_201635_c2
