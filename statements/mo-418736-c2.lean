-- corrects: mo-418736
import Mathlib

/-!
# Two completely different norms on a unital algebra!

Source: https://mathoverflow.net/questions/418736
Credit: @yhay81

The question asks whether there is a unital normed algebra `(A, ‖·‖)` with another norm `‖·‖₁`
making it a unital normed algebra with the same unit, such that every element of
`{x : ‖x - 1‖ < 1} ∩ {x : ‖x - 1‖₁ < 1}` is of the form `α • 1` with `α` complex and `0 < |α| ≤ 1`.

The former edition stated the question literally, with the bound `|α| ≤ 1` of the source. That
version is false for a reason that has nothing to do with the two norms: `x = (3/2) • 1` lies in both
balls and is not `α • 1` with `|α| ≤ 1`.

This edition drops the bound on `α` and asks only that every element of the intersection be a
scalar multiple of the unit. The theorem says that the answer is still no: for any two different
unital algebra norms on a complex algebra, some element of the intersection is not a scalar multiple
of the unit at all. This also gives the answer no to the question with `0 < |α| ≤ 1`, or with any
other condition on `α`.

The argument is the one given by Nik Weaver in a comment under the question, which the asker
confirmed as right in a reply: for a non-scalar `a` and a small `e > 0`, the element `1 + e • a`
lies in both balls. (The comment writes the minimum of the two norms where the maximum is needed.)
If every element of `A` is a scalar multiple of `1`, the two norms agree, because both give the unit
norm `1`.

Conventions: `AlgebraNorm ℂ A` is Mathlib's type of submultiplicative norms on `A` with
`‖α • x‖ = |α| ‖x‖`. Unital means that the unit has norm `1`. Another norm means a different one;
the two norms may be equivalent. No completeness is assumed.
-/

namespace OMA.S_mo_418736_c2

/-- If `N₁` and `N₂` are two different unital algebra norms on a complex algebra `A`, then some `x`
with `N₁ (x - 1) < 1` and `N₂ (x - 1) < 1` is not a scalar multiple of `1`. -/
theorem main :
    ∀ (A : Type*) [Ring A] [Algebra ℂ A] (N₁ N₂ : AlgebraNorm ℂ A),
      N₁ ≠ N₂ → N₁ 1 = 1 → N₂ 1 = 1 →
        ∃ x : A, N₁ (x - 1) < 1 ∧ N₂ (x - 1) < 1 ∧ ∀ α : ℂ, x ≠ α • (1 : A) := by
  sorry

end OMA.S_mo_418736_c2
