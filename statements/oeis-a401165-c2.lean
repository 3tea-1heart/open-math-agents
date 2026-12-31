-- corrects: oeis-a401165
import Mathlib

/-!
# OEIS A401165: Cyclic planar difference sets are of Singer type

Source: https://oeis.org/A401165

The question: for every prime power q, is every cyclic planar difference set modulo q^2+q+1 of
Singer type?

What changed: the original statement was for every q >= 2, so it also contained another open
conjecture, that the order of a cyclic planar difference set is a prime power. The page asks for
prime powers only.

The Singer construction uses a generator of
the multiplicative group of the field of q^3 elements. The exponents
with relative trace zero give the difference set modulo q^2+q+1, up to
translation and a unit multiplier. The value q = 1, which the entry counts as a prime power, is left
out, because the construction needs a field with q elements.
-/

namespace OMA.S_oeis_a401165_c2

abbrev CyclicGroup (q : ℕ) := ZMod (q ^ 2 + q + 1)

def IsPlanarDifferenceSet {q : ℕ} (D : Finset (CyclicGroup q)) : Prop :=
  D.card = q + 1 ∧
    ∀ d : CyclicGroup q, d ≠ 0 →
      ∃! xy : CyclicGroup q × CyclicGroup q,
        xy.1 ∈ D ∧ xy.2 ∈ D ∧ xy.1 - xy.2 = d

def HasSingerRepresentation {q : ℕ} (D : Finset (CyclicGroup q))
    (F K : Type) [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K] : Prop :=
  Fintype.card F = q ∧ Fintype.card K = q ^ 3 ∧
    ∃ (g : K) (u v : CyclicGroup q), IsPrimitiveRoot g (q ^ 3 - 1) ∧ IsUnit u ∧
      ∀ i : CyclicGroup q, i ∈ D ↔ Algebra.trace F K (g ^ (u * i + v).val) = 0

def IsSingerType {q : ℕ} (D : Finset (CyclicGroup q)) : Prop :=
  ∃ (F K : Type) (f : Field F) (k : Field K) (ff : Fintype F) (fk : Fintype K)
    (algebra : @Algebra F K f.toCommSemiring k.toSemiring),
    @HasSingerRepresentation q D F K f k ff fk algebra

theorem main :
    ∀ (q : ℕ) (D : Finset (CyclicGroup q)),
      IsPrimePow q → IsPlanarDifferenceSet D → IsSingerType D := by
  sorry

end OMA.S_oeis_a401165_c2
