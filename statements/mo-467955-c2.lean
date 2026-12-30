-- corrects: mo-467955
import Mathlib

/-!
# An explicit partially covering family that needs `log₂ (n + 1)` members to cover

Source: https://mathoverflow.net/questions/467955
Credit: @yhay81

Let `X` be a set with `n` elements and `F` a family of subsets of `X` with the property

(*) for every `Y ⊆ X` some `A ∈ F` has `|A ∩ Y| ≥ 0.01 |Y|`.

The post asks how few members of `F` suffice to cover `X`, in terms of `n`. It notes that
`t = O(log n)` members suffice by a greedy algorithm, and that a random family needs
`t = Ω(log n)`. It then asks two numbered questions. The first is: can we show an explicit
example where `t = Ω(log n)`?

The former edition stated only the greedy upper bound, which the post itself explains. This
edition states an answer to the first question. For `k ≥ 1` let `X` be the set of nonzero
vectors of `𝔽₂^k`, so `n = 2 ^ k - 1`, and let the family consist of the sets
`{x ∈ X : a ⬝ x = 1}`, one for each `a ∈ 𝔽₂^k`. Then

* the family has property (*);
* some `k` members cover `X`, and no fewer than `k` members do.

So the least number of members that cover `X` is exactly `k = log₂ (n + 1)`.

The second part of the statement is the matching upper bound for all families: there is an
absolute constant `C` such that for every `X` with `n ≥ 2` elements and every family with
property (*), some `t ≤ C log n` members cover `X`. (For `n = 1` one has `log n = 0`, but one
member is needed.)

As with the example in the post, where `n = 100 k!`, the explicit example has special sizes `n`.
The second numbered question, which asks for an extra assumption on `F` that makes `t` constant,
is open-ended and is not treated here.
-/

namespace OMA.S_mo_467955_c2

/-- The ground set of the example: the nonzero vectors of `𝔽₂^k`. -/
abbrev Point (k : ℕ) := {x : Fin k → ZMod 2 // x ≠ 0}

/-- The explicit family: the sets `{x ≠ 0 : a ⬝ x = 1}`, for `a ∈ 𝔽₂^k`. -/
def family (k : ℕ) : Finset (Finset (Point k)) :=
  Finset.univ.image fun a : Fin k → ZMod 2 =>
    Finset.univ.filter fun x : Point k => a ⬝ᵥ x.1 = 1

/-- Property (*): every `Y ⊆ X` has some `A ∈ F` with `|A ∩ Y| ≥ 0.01 |Y|`. -/
def PartiallyCovers {X : Type} [Fintype X] [DecidableEq X] (F : Finset (Finset X)) : Prop :=
  ∀ Y : Finset X, ∃ A ∈ F, (1 / 100 : ℝ) * (Y.card : ℝ) ≤ ((A ∩ Y).card : ℝ)

/-- The members of `T` cover `X`. -/
def Covers {X : Type} (T : Finset (Finset X)) : Prop :=
  ∀ x : X, ∃ A ∈ T, x ∈ A

/-- The explicit family on `n = 2 ^ k - 1` points has property (*) and its smallest covering
subfamily has exactly `k` members; and `O(log n)` members suffice for every family with (*). -/
theorem main :
    (∀ k : ℕ, 1 ≤ k →
      Fintype.card (Point k) = 2 ^ k - 1 ∧
      PartiallyCovers (family k) ∧
      (∃ T ⊆ family k, Covers T ∧ T.card = k) ∧
      ∀ T ⊆ family k, Covers T → k ≤ T.card) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ (X : Type) [Fintype X] [DecidableEq X] (F : Finset (Finset X)),
        2 ≤ Fintype.card X → PartiallyCovers F →
          ∃ T ⊆ F, Covers T ∧ (T.card : ℝ) ≤ C * Real.log (Fintype.card X)) := by
  sorry

end OMA.S_mo_467955_c2
