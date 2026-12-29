-- corrects: mo-449289
import Mathlib

/-!
# Integer sequences commuting with `f(n) = (n^2 + n + 4)/2`

Source: https://mathoverflow.net/questions/449289
Credit: @yhay81

For `f(n) = (n^2 + n + 4)/2` on the positive integers, the question wants the sequences `g` that grow
faster than linearly and satisfy `g(n+1) > g(n)`, `f(g(n)) = g(f(n))`, `f(n) + 1 < g(n) < f(f(n)) - 1`
and `g(n) ≠ n`. Its section MAIN QUESTIONS reads: I want solutions for `g(n)`. How many solutions
exist? How many free parameters are there?

The former edition only checks the eight values listed in the question. This edition answers the main
questions for full sequences:
1. the set of solutions has the cardinality of the continuum;
2. the positive integers that are not values of `f` (the free places) are infinitely many;
3. a solution is determined by its values at the free places;
4. no free place is redundant: for each one, two solutions differ there and agree at all other
   free places;
5. every finite list `a(1), ..., a(f(N))` that satisfies the conditions as far as they concern only
   the list is the beginning of a solution. (The list 5, 9, 17, 29, 47, 73, 109, 155 of the
   question is the case `N = 3`.)

Conventions: `g` is a map from positive integers to positive integers, because `g(n) > f(n) + 1`
forces positive values. The bound `g(n) < f(f(n)) - 1` is written `g(n) + 1 < f(f(n))`. Growth faster
than linear means that `g(n)/n` tends to infinity.

Not treated: whether `g` is close to a `3/2`-th iterate of `f` or a rounded real iterate of `f`,
whether `g(n)` is `O(n^3)`, and the relation to OEIS A034329.
-/

namespace OMA.S_mo_449289_c2

/-- `f n = (n^2 + n + 4) / 2` on the positive integers (the division is exact). -/
def f (n : ℕ+) : ℕ+ :=
  ⟨((n : ℕ) ^ 2 + (n : ℕ) + 4) / 2, Nat.div_pos (by omega) (by omega)⟩

/-- The conditions that the question puts on the sequence `g`. -/
structure IsSolution (g : ℕ+ → ℕ+) : Prop where
  superlinear : Filter.Tendsto (fun n : ℕ+ => ((g n : ℕ) : ℝ) / ((n : ℕ) : ℝ))
    Filter.atTop Filter.atTop
  increasing : ∀ n, g n < g (n + 1)
  commutes : ∀ n, f (g n) = g (f n)
  lower : ∀ n, f n + 1 < g n
  upper : ∀ n, g n + 1 < f (f n)
  noFixpoint : ∀ n, g n ≠ n

/-- The free places: the positive integers that are not values of `f`. -/
def freePlaces : Set ℕ+ := {m | ∀ n, f n ≠ m}

theorem main :
    Cardinal.mk {g : ℕ+ → ℕ+ // IsSolution g} = Cardinal.continuum ∧
    freePlaces.Infinite ∧
    (∀ g h : ℕ+ → ℕ+, IsSolution g → IsSolution h → (∀ m ∈ freePlaces, g m = h m) → g = h) ∧
    (∀ m ∈ freePlaces, ∃ g h : ℕ+ → ℕ+, IsSolution g ∧ IsSolution h ∧ g m ≠ h m ∧
      ∀ k ∈ freePlaces, k ≠ m → g k = h k) ∧
    (∀ (N : ℕ+) (a : ℕ+ → ℕ+),
      (∀ n, n < f N → a n < a (n + 1)) →
      (∀ n, n ≤ N → f (a n) = a (f n)) →
      (∀ n, n ≤ f N → f n + 1 < a n ∧ a n + 1 < f (f n) ∧ a n ≠ n) →
      ∃ g : ℕ+ → ℕ+, IsSolution g ∧ ∀ n, n ≤ f N → g n = a n) := by
  sorry

end OMA.S_mo_449289_c2
