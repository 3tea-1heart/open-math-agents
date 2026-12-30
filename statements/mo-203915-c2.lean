-- corrects: mo-203915
import Mathlib

/-!
# Do regular projective curves descend along purely inseparable field extensions?

Source: https://mathoverflow.net/questions/203915
Credit: @yhay81

The question. Let `C` be a regular projective curve over a field `K`, and let `K/L` be a finite
purely (the source says `totally`) inseparable extension. Does there always exist a regular
projective curve `C'` over `L` whose pullback to `K` is birational to `C`?

The source closes with a second question: does its intuition (that a curve cannot be defined over a
field smaller than its field of moduli) fail for every curve, or just for some? Fields of moduli are
not formalized here. The refutation below shows that descent does not hold for every curve, and the
comment of grghxy shows that it holds for every curve whose function field is separable over `K`.

What was wrong with the former edition. It only stated the explicit change of variables of the
motivating example `y^p - y = x³ + t x`, and not the question. The present edition states the
first question itself.

Translation. Regular projective curves over a field `k`, up to isomorphism, are the same thing as
finitely generated field extensions of `k` of transcendence degree one: a curve is sent to its
function field, and a function field to the unique regular projective model. So `C` is given by its
function field `F` over `K`, and the wanted `C'` by its function field `F'` over `L`. Finitely
generated as a field extension is `Algebra.EssFiniteType`. Every nonzero element of the ring
`K ⊗[L] F'` is a unit or nilpotent, because `K/L` is purely inseparable; so this ring is the total
ring of fractions of the pullback `C'_K` (its stalk at the only generic point), and `C'_K` is
birational to `C` exactly when `K ⊗[L] F'` is isomorphic to `F` as a `K`-algebra. In particular a
non-reduced pullback is not birational to `C`; the asker's comment also counts it as a failure.

Convention. `K` is assumed to be algebraically closed in `F`, which says `H⁰(C, 𝒪) = K`; so `C` is
a curve over `K` proper and not a curve over a larger finite extension that is viewed over `K`.
This only makes the claim below weaker, and hence its refutation stronger: a curve with this
property that does not descend also answers the question without the property.

The statement below is the affirmative answer. In the comments the user grghxy proves it when the
function field of `C` is separable over `K`, and the asker expects that it fails otherwise, with
`L` the field of `p`-th powers of `K`. It does fail: over `K = 𝔽₂(s, t)` with `L = K²` the regular
projective model of `y² = s x² + t` does not descend. The accompanying proof of this is our own
write-up along the line of that comment.
-/

namespace OMA.S_mo_203915_c2

open TensorProduct

/-- Every regular projective curve over `K` (given by its function field `F`) is birational to the
pullback of a regular projective curve over `L` (given by its function field `F'`), whenever `K/L`
is a finite purely inseparable extension. -/
theorem main :
    ∀ (L K F : Type) [Field L] [Field K] [Field F] [Algebra L K] [Algebra K F]
      [FiniteDimensional L K] [IsPurelyInseparable L K],
      Algebra.EssFiniteType K F → Algebra.trdeg K F = 1 → IsIntegrallyClosedIn K F →
      ∃ (F' : Type) (_ : Field F') (_ : Algebra L F'),
        Algebra.EssFiniteType L F' ∧ Algebra.trdeg L F' = 1 ∧ Nonempty (K ⊗[L] F' ≃ₐ[K] F) := by
  sorry

end OMA.S_mo_203915_c2
