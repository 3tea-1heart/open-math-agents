-- corrects: mo-338523
import Mathlib

/-!
# Does using continued fractions work to give a homeomorphism ℚ⁺ → (ℚ⁺)²?

Source: https://mathoverflow.net/questions/338523
Credit: @yhay81

The question proposes the map `ℚ⁺ → (ℚ⁺)²` that sends the finite continued fraction
`[a₀, a₁, ..., aₙ]` to `([a₀, a₂, ...], [a₁, a₃, ...])`, and asks whether it is a homeomorphism.
Here `ℚ⁺` is the set of positive rationals with the subspace topology. The theorem `main` below
states that the proposal works; the accompanying proof refutes it.

The former edition treated only the preliminary map `x ↦ (x - 1)³ / x` from `ℚ⁺` to `ℚ`, not the
continued fraction map that the title asks about.

Conventions. An expansion is a nonempty list of natural numbers in which every term after `a₀` is
positive. As noted in the comments, a rational has two expansions (one of them ends with `1`), so
`main` allows any choice of an expansion for each `x`. The empty list gets the value `0`, which is
not in `ℚ⁺`, so an expansion with an empty half is never a usable choice. The number `1` has only
the expansions `[1]` and `[0, 1]`, and neither gives a pair in `(ℚ⁺)²`; so `main` leaves the image
of `1` free, and the refutation does not depend on this exceptional point.

The map is not onto. François G. Dorais says this in a comment, with the pair
`([1,2,3,4,5,6,7,8,9], [1,2,3])`. The proof here uses other missed pairs: `a₁ ≥ 1`, so the second
component is never strictly between `0` and `1`.

Not treated: the preliminary map above, continuity of the continued fraction map taken by itself,
and the wish for a simple explicit homeomorphism `ℚ → ℚ²`.
-/

namespace OMA.S_mo_338523_c2

/-- The value `a₀ + 1 / (a₁ + 1 / (a₂ + ...))` of a finite continued fraction. -/
def value : List ℕ → ℚ
  | [] => 0
  | [a] => a
  | a :: b :: l => a + 1 / value (b :: l)

/-- `l = [a₀, a₁, ..., aₙ]` is a continued fraction expansion of `x`, with `a₁, ..., aₙ ≥ 1`. -/
def IsExpansion (l : List ℕ) (x : ℚ) : Prop :=
  l ≠ [] ∧ (∀ a ∈ l.tail, 1 ≤ a) ∧ value l = x

/-- The terms with even index, `[a₀, a₂, a₄, ...]`. -/
def evenTerms : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: _ :: l => a :: evenTerms l

/-- The terms with odd index, `[a₁, a₃, a₅, ...]`. -/
def oddTerms (l : List ℕ) : List ℕ := evenTerms l.tail

/-- The positive rationals, with the subspace topology. -/
abbrev QPos : Type := {x : ℚ // 0 < x}

/-- Some homeomorphism `ℚ⁺ → (ℚ⁺)²` is given by
`[a₀, a₁, ..., aₙ] ↦ ([a₀, a₂, ...], [a₁, a₃, ...])` at every `x ≠ 1`. -/
theorem main : ∃ φ : QPos ≃ₜ QPos × QPos, ∀ x : QPos, (x : ℚ) ≠ 1 →
    ∃ l : List ℕ, IsExpansion l x ∧
      ((φ x).1 : ℚ) = value (evenTerms l) ∧ ((φ x).2 : ℚ) = value (oddTerms l) := by
  sorry

end OMA.S_mo_338523_c2
