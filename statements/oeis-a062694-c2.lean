-- corrects: oeis-a062694
import Mathlib

/-!
# A062694: congruent number curves of rank 3 with nontrivial Sha[2]

Source: https://oeis.org/A062694
Credit: @speech115

For a squarefree `n` let `E_n` be the elliptic curve `n * y^2 = x^3 - x` over `ℚ`. The question: do
all 28 listed `n` have both properties, `E_n(ℚ)` of rank 3 and nontrivial `Sha(E_n/ℚ)[2]`?

What changed: the original statement also claimed the converse, that no other squarefree
`n ≤ 488047` has both properties. The question does not ask it, and a missing number would have
refuted the statement without answering the question.

## Encoding

* The substitution `X = n * x`, `Y = n^2 * y` turns `E_n` into `Y^2 = X^3 - n^2 * X`.
* A nonzero element of `Sha[2]` is represented by a 2-covering of the curve with a point over `ℝ`
  and over every `ℚ_p`, but no rational point. For this curve the 2-coverings are intersections of
  two diagonal quadrics (Dujella, Janfada and Salami, JIS 12 (2009), §2). They are written in
  homogeneous form, so that points at infinity count.
* The negation of `main` gives a listed `n` for which one of the two properties fails.
-/

namespace OMA.S_oeis_a062694_c2

def curve (n : ℕ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(n : ℚ)^2, 0⟩

def hasCoverPoint (K : Type*) [Field K] [Algebra ℚ K] (n : ℕ) (a b : ℚ) : Prop :=
  ∃ x y z w : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) ∧
    algebraMap ℚ K a * x^2 - algebraMap ℚ K b * y^2 = (n : K) * w^2 ∧
    algebraMap ℚ K a * x^2 - algebraMap ℚ K (a*b) * z^2 = -(n : K) * w^2

def nonzeroShaTwo (n : ℕ) : Prop :=
  ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ hasCoverPoint ℝ n a b ∧
    (∀ (p : ℕ) [Fact p.Prime], hasCoverPoint ℚ_[p] n a b) ∧ ¬ hasCoverPoint ℚ n a b

def entries : List ℕ :=
  [42486, 68839, 80189, 82205, 83845, 88502, 92045, 112326, 116645, 125749,
   142222, 182005, 199805, 202742, 270805, 275286, 282613, 287246, 295222,
   342205, 372742, 392502, 440453, 450079, 473263, 477581, 487302, 488047]

/-- Every listed `n` has rank 3 and nontrivial `Sha[2]`. -/
theorem main : ∀ n ∈ entries,
    Module.finrank ℤ (curve n).Point = 3 ∧ nonzeroShaTwo n := by
  sorry

end OMA.S_oeis_a062694_c2
