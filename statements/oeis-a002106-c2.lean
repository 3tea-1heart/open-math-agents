-- corrects: oeis-a002106
import Mathlib

/-!
# A002106: every transitive permutation group is a Galois group over `ℚ`

Source: https://oeis.org/A002106
Credit: @mwhuss

The question: for every `n ≥ 1`, does every transitive permutation group of degree `n` occur as the
Galois group, acting on the roots, of an irreducible polynomial of degree `n` over `ℚ`? This is
equivalent to the inverse Galois problem over `ℚ`.

What changed: the original statement gave the first twelve values of the sequence, which are known,
and left the conjecture out. The conjecture is now stated.

The group `G` is a transitive subgroup of the permutations of `Fin n`. The numbering `e` identifies
`Fin n` with the roots of `f` in its splitting field. The condition says that the permutations in
`G` are exactly those induced by the automorphisms of the splitting field over `ℚ`. The polynomial
has `n` distinct roots, because it is irreducible over a field of characteristic 0.
-/

namespace OMA.S_oeis_a002106_c2

/-- A subgroup of the symmetric group on `Fin n` acts transitively on `Fin n`. -/
def TransitiveSubgroup (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ x y : Fin n, ∃ h ∈ H, h x = y

/-- Every transitive permutation group of degree `n` is the Galois group of an irreducible rational
polynomial of degree `n`, acting on the roots. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ G : Subgroup (Equiv.Perm (Fin n)), TransitiveSubgroup n G →
      ∃ f : Polynomial ℚ, Irreducible f ∧ f.natDegree = n ∧
        ∃ e : Fin n ≃ f.rootSet f.SplittingField, ∀ s : Equiv.Perm (Fin n),
          s ∈ G ↔ ∃ t : f.SplittingField ≃ₐ[ℚ] f.SplittingField,
            ∀ i : Fin n, t (e i : f.SplittingField) = (e (s i) : f.SplittingField) := by
  sorry

end OMA.S_oeis_a002106_c2
