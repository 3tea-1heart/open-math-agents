-- corrects: mo-298194
import Mathlib

/-!
# Is some join-irreducible not almost surely below a random element?

Source: https://mathoverflow.net/questions/298194
Credit: @yhay81

The question: let `L` be a lattice with `0` and `1`, of the cardinality of the continuum, let `JI(L)`
be the set of its join-irreducibles, with supremum `1`, and let `P` be a probability on `L` for which
ideals and filters are measurable and singletons have probability `0`. Must there be `g` in `JI(L)`
with `P {x | g ≤ x} < 1`? The theorem below states the affirmative answer, for all such `L` and `P`; the
accompanying proof refutes it. In an answer to the question the asker, jcdornano, gives
the same answer and sketches a construction from finite lattices.

The former edition replaced `JI(L)` by an arbitrary countable subset of a complete lattice and
dropped the cardinality of `L`. The source has no countability hypothesis.

Conventions. `JI L` is the definition in the source: `g` is not the join of two elements other than
`g`. It contains the bottom element, which Mathlib's `SupIrred` excludes; this changes neither the
supremum of the set nor the answer, because `P {x | ⊥ ≤ x} = 1`. Ideals and filters are those of
Mathlib (`Order.Ideal`, `Order.PFilter`), not only the principal ones. As `L` has the cardinality of
the continuum, `L : Type` is no restriction.

The source also welcomes remarks on such lattices of any cardinality; this is not stated separately.
-/

namespace OMA.S_mo_298194_c2

open MeasureTheory

/-- The join-irreducibles of `L`: the elements that are not the join of two other elements. -/
def JI (L : Type) [Lattice L] : Set L :=
  {g | ∀ a b : L, a ≠ g → b ≠ g → a ⊔ b ≠ g}

theorem main : ∀ (L : Type) [Lattice L] [BoundedOrder L] [MeasurableSpace L]
    (P : Measure L) [IsProbabilityMeasure P],
    Cardinal.mk L = Cardinal.continuum →
    IsLUB (JI L) ⊤ →
    (∀ I : Order.Ideal L, MeasurableSet (I : Set L)) →
    (∀ F : Order.PFilter L, MeasurableSet (F : Set L)) →
    (∀ x : L, P {x} = 0) →
    ∃ g ∈ JI L, P (Set.Ici g) < 1 := by
  sorry

end OMA.S_mo_298194_c2
