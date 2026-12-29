-- corrects: mo-238012
import Mathlib

/-!
# Sums of three distinct matrices of determinant one

Source: https://mathoverflow.net/questions/238012
Credit: @yhay81

The question: given an `n × n` matrix `A` over a field `F`, is there an easy way to test that
there is NO decomposition `A = B + C + D` with `B, C, D ∈ SL(n, F)` distinct?

Stated here: the complete test, for every field `F`, every size `n` and every matrix `A`. There is
no such decomposition if and only if `n ≤ 1`, or `n = 2`, `F` has exactly two elements and
`det A ≠ 0`. In all other cases a decomposition exists.

What was wrong with the former edition: it covered only `2 × 2` matrices over the field with two
elements.

Conventions. Distinct means pairwise distinct. `Nat.card F = 2` says that `F` is finite with
exactly two elements (`Nat.card` of an infinite type is `0`). The degenerate size `n = 0` is
included; there, as for `n = 1`, the group `SL(n, F)` has only one element.

Origin of the argument. The comments under the question reduce the problem to diagonal matrices
and give the result for `n = 2` as an exercise. The passage from size `n` to size `n + 1` by
bordering, and the case `n = 3` over the field with two elements, are our own.

Remark. In the comments the `3 × 3` matrix with rows `(1,1,1)`, `(1,0,0)`, `(1,0,0)` is proposed
as an example without a decomposition. By the theorem it does have one, over every field.
-/

namespace OMA.S_mo_238012_c2

universe u

theorem main : ∀ (F : Type u) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
    (¬ ∃ B C D : Matrix.SpecialLinearGroup (Fin n) F, B ≠ C ∧ B ≠ D ∧ C ≠ D ∧
        A = (B : Matrix (Fin n) (Fin n) F) + (C : Matrix (Fin n) (Fin n) F)
          + (D : Matrix (Fin n) (Fin n) F)) ↔
      (n ≤ 1 ∨ (n = 2 ∧ Nat.card F = 2 ∧ A.det ≠ 0)) := by
  sorry

end OMA.S_mo_238012_c2
