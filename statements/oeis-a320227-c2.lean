-- corrects: oeis-a320227
import Mathlib

/-!
# A320227: the two largest exceptional starts in the fibres

Source: https://oeis.org/A320227
Credit: @saphitv

Assume the Collatz conjecture. Let `a n` be the number of pairs of coprime terms in the trajectory
of `n`, up to and excluding the first 1. For a value `q` let `N1 q` be the set of the `n` with
`a n = q`, without the explicit infinite family that occurs for even `q`. The two questions: is
`N1 q` finite with its two largest elements of the form `x` and `x + 1` for every even `q ≥ 12`,
and of the form `y` and `y + 2` for every odd `q ≥ 13`?

What changed: the original statement started the odd values at `q = 11`. There the set is `{6}`,
so it has no two last elements and the claim fails. The odd range now starts at 13.

Each question can be answered separately: the first conjunct is about the even values, the second
one about the odd values.

An unordered pair of positions counts once. The Collatz conjecture is a hypothesis of `main`.
-/

namespace OMA.S_oeis_a320227_c2

/-- The finite Collatz trajectory from a positive integer up to, and excluding, 1. -/
inductive Trajectory : ℕ → List ℕ → Prop
  | one : Trajectory 1 []
  | double {n xs} : Trajectory n xs → Trajectory (2 * n) (2 * n :: xs)
  | odd {n xs} : 1 < n → Odd n → Trajectory (3 * n + 1) xs → Trajectory n (n :: xs)

/-- Number of coprime pairs of distinct positions, counting each pair once. -/
def pairCount : List ℕ → ℕ
  | [] => 0
  | n :: xs => xs.countP (fun t => decide (n.Coprime t)) + pairCount xs

def fiber (q : ℕ) : Set ℕ := {n | ∃ xs, Trajectory n xs ∧ pairCount xs = q}

/-- The explicit infinite family singled out in the even rows of the source. -/
def evenFamily (q : ℕ) : Set ℕ :=
  {n | ∃ k : ℕ, n = ((4 ^ (q / 2) - 1) / 3) * 2 ^ k}

/-- The largest two elements of s are x and x + gap. -/
def lastGap (s : Set ℕ) (gap : ℕ) : Prop :=
  ∃ x : ℕ, x ∈ s ∧ x + gap ∈ s ∧ ∀ t ∈ s, t ≤ x ∨ t = x + gap

/-- The two conjectures of the page, assuming the Collatz conjecture. -/
theorem main :
    (∀ n : ℕ, 0 < n → ∃ xs, Trajectory n xs) →
    (∀ q : ℕ, 12 ≤ q → Even q →
      (fiber q \ evenFamily q).Finite ∧ lastGap (fiber q \ evenFamily q) 1) ∧
    (∀ q : ℕ, 13 ≤ q → Odd q →
      (fiber q).Finite ∧ lastGap (fiber q) 2) := by
  sorry

end OMA.S_oeis_a320227_c2
