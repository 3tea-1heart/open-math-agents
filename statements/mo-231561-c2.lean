-- corrects: mo-231561
import Mathlib

/-!
# Primes that are squares mod q split in the quadratic subfield K_q

Source: https://mathoverflow.net/questions/231561
Credit: @yhay81

For an odd prime q the source lets K_q be the unique quadratic subextension of the ray class field
over ℚ of conductor q × ∞, says that K_q should be ℚ(√q) if q is 1 mod 4 and ℚ(√(-q)) if q is
3 mod 4, and asks for a proof that a prime p which is a square mod q splits in K_q. The other
direction (if p splits then p is a square mod q) is reported there as already shown; it is not
part of this edition.

The former edition stated only that -3 is a square in a field of characteristic not 2 exactly when
X² + X + 1 has a root. No field K_q and no splitting of primes occurred in it.

Conventions. The ray class field over ℚ of conductor q × ∞ is the cyclotomic field ℚ(ζ_q), so L
below is any q-th cyclotomic extension of ℚ. The theorem says that L has exactly one subfield K of
degree 2 over ℚ, that K is the field named in the source, and that every prime p ≠ q which is a
square mod q splits in K: the ideal (p) of the ring of integers of K is a product of two distinct
prime ideals. The case p = q is left out, since q is 0 mod q.

The source wants an argument without quadratic reciprocity. That is a condition on the proof and
cannot be put in the statement; the accompanying proof does not use the reciprocity law. It uses
the Frobenius element of the cyclotomic field, as user88166 suggests in a comment.

The source adds that the question in its title would show the claim for q = 3; the theorem includes
q = 3. The more general setting which the source mentions without describing it is not treated.
-/

namespace OMA.S_mo_231561_c2

open NumberField IntermediateField

/-- The rational prime `p` splits in the quadratic field `K`: the ideal `(p)` of the ring of
integers of `K` is the product of two distinct prime ideals. -/
def SplitsIn (p : ℕ) (K : Type*) [Field K] : Prop :=
  ∃ P Q : Ideal (𝓞 K), P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧ Ideal.span {(p : 𝓞 K)} = P * Q

theorem main : ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 →
    ∀ (L : Type*) [Field L] [Algebra ℚ L] [IsCyclotomicExtension {q} ℚ L],
    ∃ K : IntermediateField ℚ L,
      (Module.finrank ℚ K = 2 ∧ ∀ K' : IntermediateField ℚ L, Module.finrank ℚ K' = 2 → K' = K) ∧
      (q % 4 = 1 → ∃ a : L, a ^ 2 = (q : L) ∧ K = ℚ⟮a⟯) ∧
      (q % 4 = 3 → ∃ a : L, a ^ 2 = -(q : L) ∧ K = ℚ⟮a⟯) ∧
      ∀ p : ℕ, p.Prime → p ≠ q → IsSquare (p : ZMod q) → SplitsIn p K := by
  sorry

end OMA.S_mo_231561_c2
