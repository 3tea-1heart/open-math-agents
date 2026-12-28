-- corrects: mo-338173
import Mathlib

/-!
# Rational points on the quotient of the Fermat curve by the symmetric group

Source: https://mathoverflow.net/questions/338173
Formalization: AI-generated, corrected version.
Credit: @Genbox (original statement); corrected version compiled and checked by @EternalNeww.

The question. Let `C_n` be the quotient of the Fermat curve `x^n + y^n + z^n = 0` by the group `S₃`
permuting the coordinates. Is it true that for all sufficiently large `n` the curve `C_n` has no
non-trivial rational points?

The answer is not known to us. The direction stated here is: yes.

What was wrong with the former edition: it only said that Newton's recursion gives the power sums.

Conventions.
* With `e₁ = x + y + z`, `e₂ = xy + xz + yz`, `e₃ = xyz` the curve is `p_n(e₁, e₂, e₃) = 0` in the
  weighted projective plane where `eᵢ` has weight `i`. A rational point is given by
  `e₁, e₂, e₃ ∈ ℚ`, not all zero. The recursion below starts at `p₀ = 3`; it gives the source's
  `p₁, p₂, p₃`.
* Two triples give the same point if they differ by the weighted action of a nonzero complex number.
* Trivial points. The source does not define them and asks a solution to list them. The statement
  therefore says that there is one finite list `T`, the same for all large `n`, that contains all the
  rational points of all the curves `C_n` with `n ≥ N`.
  This does not make non-trivial points admissible: by the theorem of Skolem, Mahler and Lech, a
  point that lies on `C_n` for infinitely many `n` has `x, y, z` each zero or differing by roots of
  unity. The other members of `T` lie on only finitely many `C_n` and disappear when `N` is enlarged.
  Examples of the points that do recur are `(e₁, e₂, e₃) = (0, 1, 0)` for odd `n`, `(0, 0, 1)` for `n`
  not divisible by `3`, `(2, 2, 0)` for `n ≡ 2` modulo `4`, `(3, 3, 0)` for `n ≡ 3` modulo `6` and
  `(2, 2, 1)` for `n ≡ 2, 4` modulo `6`.
* That each single `C_n` with `n` large has finitely many rational points is known (Faltings). The
  claim here is that the list does not depend on `n`.
-/

namespace OMA.S_mo_338173_c2

/-- The power sum `x^n + y^n + z^n` as a polynomial in the elementary symmetric functions. -/
def p (e₁ e₂ e₃ : ℚ) : ℕ → ℚ
  | 0 => 3
  | 1 => e₁
  | 2 => e₁ ^ 2 - 2 * e₂
  | n + 3 => e₁ * p e₁ e₂ e₃ (n + 2) - e₂ * p e₁ e₂ e₃ (n + 1) + e₃ * p e₁ e₂ e₃ n

/-- Two triples give the same point of the weighted projective plane with weights `1, 2, 3`. -/
def SamePoint (a b : ℚ × ℚ × ℚ) : Prop :=
  ∃ t : ℂ, t ≠ 0 ∧ (b.1 : ℂ) = t * (a.1 : ℂ) ∧ (b.2.1 : ℂ) = t ^ 2 * (a.2.1 : ℂ) ∧
    (b.2.2 : ℂ) = t ^ 3 * (a.2.2 : ℂ)

/-- For all large `n` the rational points of `C_n` belong to one finite list independent of `n`. -/
theorem main : ∃ (N : ℕ) (T : Finset (ℚ × ℚ × ℚ)), ∀ n : ℕ, N ≤ n → ∀ e : ℚ × ℚ × ℚ, e ≠ 0 →
    p e.1 e.2.1 e.2.2 n = 0 → ∃ a ∈ T, SamePoint a e := by
  sorry

end OMA.S_mo_338173_c2
