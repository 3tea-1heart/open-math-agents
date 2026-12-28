-- corrects: mo-286112
import Mathlib

/-!
# Number of areas when the positive n-space is coloured by the largest of k linear functions

Source: https://mathoverflow.net/questions/286112
Credit: @yhay81

Question: k linear functions in n variables with positive weights are given, and every point of the
positive n-space is coloured by the index of the function with the largest value there. Into how many
areas is the space divided? The source asks for the approximate number and derives a naive upper bound
from the hyperplanes on which two of the functions agree.

The former edition states only that the set where one fixed function is largest is convex; it counts
nothing and leaves out the positive weights and the positive n-space.

Conventions. The k functions are distinct. Points where the largest value is attained by two or more
functions are removed, because the source lets their colour be chosen arbitrarily. An area is a
connected component of the rest of the positive n-space (all coordinates positive). Areas are counted
in the extended natural numbers, so that an infinite number would not be hidden.

Statement. (1) For all weights, the number of areas is the number of functions that are strictly the
largest at some point of the positive n-space. (2) For n, k at least 1, the greatest possible number
of areas is k if n is at least 2, and 1 if n = 1.

That there is one part for each function is the remark of Fedor Petrov in a comment.
-/

namespace OMA.S_mo_286112_c2

/-- The value at `x` of the linear function with weights `a`. -/
def value {n : ℕ} (a x : Fin n → ℝ) : ℝ := ∑ j, a j * x j

/-- The points of the positive `n`-space where function `i` is strictly larger than all others. -/
def region {n k : ℕ} (w : Fin k → Fin n → ℝ) (i : Fin k) : Set (Fin n → ℝ) :=
  {x | (∀ j, 0 < x j) ∧ ∀ l, l ≠ i → value (w l) x < value (w i) x}

/-- The points of the positive `n`-space where the largest value is attained only once. -/
def untied {n k : ℕ} (w : Fin k → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ j, 0 < x j) ∧ ∃ i, ∀ l, l ≠ i → value (w l) x < value (w i) x}

/-- The number of areas: the number of connected components of the set of untied points. -/
noncomputable def numAreas {n k : ℕ} (w : Fin k → Fin n → ℝ) : ℕ∞ :=
  ENat.card (ConnectedComponents (untied w))

theorem main :
    (∀ (n k : ℕ) (w : Fin k → Fin n → ℝ), (∀ i j, 0 < w i j) → Function.Injective w →
      numAreas w = ENat.card {i : Fin k // (region w i).Nonempty}) ∧
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      IsGreatest {m : ℕ∞ | ∃ w : Fin k → Fin n → ℝ,
          (∀ i j, 0 < w i j) ∧ Function.Injective w ∧ numAreas w = m}
        (if n = 1 then 1 else (k : ℕ∞))) := by
  sorry

end OMA.S_mo_286112_c2
