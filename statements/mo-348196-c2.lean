-- corrects: mo-348196
import Mathlib

/-!
# A weak piecewise syndetic property for sets of positive upper density

Source: https://mathoverflow.net/questions/348196
Credit: @yhay81

The source asks whether every set of integers `A`, given by an increasing sequence `(a_k)`, with
positive upper density `limsup_n #(A ∩ [0, n]) / n > 0` has the following property: for every
`ε > 0` there is an integer `L > 0` such that there are arbitrarily large intervals
`J = [a_p, a_q]` for which the union `J_L` of the intervals `[a_k, a_{k+1}]` inside `J` with
`a_{k+1} - a_k > L` satisfies `|J_L| / |J| < ε`. The theorem states that this is true.

What is corrected: in the former edition `arbitrarily large` was a lower bound on the left endpoint
`a_p`, with no lower bound on the length of `J`, so a single short gap could serve as `J`.
Here the length `a_q - a_p` of `J` is required to be at least `N`, for every given `N`.

Conventions: the sequence is indexed by the natural numbers and has values in the integers. The
intervals `[a_k, a_{k+1}]` overlap at most in endpoints, so `|J_L|` is the sum of their lengths.

The positive answer was given on the source page by Anthony Quas; the proof uses the idea of that
answer, to compare `J` with the largest density that occurs in arbitrarily long intervals.
-/

namespace OMA.S_mo_348196_c2

/-- The upper density `limsup_n #(A ∩ [0, n]) / n` of a set of integers. -/
noncomputable def upperDensity (A : Set ℤ) : ℝ :=
  Filter.limsup (fun n : ℕ => ((A ∩ Set.Icc 0 (n : ℤ)).ncard : ℝ) / (n : ℝ)) Filter.atTop

/-- The total length `|J_L|` of the intervals `[a_k, a_{k+1}]` inside `J = [a_p, a_q]` whose
length is larger than `L`. -/
def longGapLength (a : ℕ → ℤ) (L : ℤ) (p q : ℕ) : ℤ :=
  ∑ k ∈ Finset.Ico p q with L < a (k + 1) - a k, (a (k + 1) - a k)

theorem main : ∀ a : ℕ → ℤ, StrictMono a → 0 < upperDensity (Set.range a) →
    ∀ ε : ℝ, 0 < ε → ∃ L : ℤ, 0 < L ∧ ∀ N : ℤ, ∃ p q : ℕ, p < q ∧ N ≤ a q - a p ∧
      (longGapLength a L p q : ℝ) / ((a q - a p : ℤ) : ℝ) < ε := by
  sorry

end OMA.S_mo_348196_c2
