-- corrects: mo-364374
import Mathlib

/-!
# Is every nilpotent element a sum of simple root vectors with coefficients 0 and 1?

Source: https://mathoverflow.net/questions/364374
Credit: @yhay81

The source asks to what extent the refined Jordan normal form of matrices generalises to a connected
complex reductive group `G` with Lie algebra `𝔤`, and poses this yes-or-no question as an example:
given a nilpotent `n ∈ 𝔤`, is it possible to find a maximal torus `T ⊂ G` and a set of simple roots
`α₁, ..., αₖ` such that `n = ∑ εᵢ αᵢ` with every `εᵢ` equal to `0` or `1`?

`main` states the affirmative answer, for every such Lie algebra and every nilpotent element. It is
false: the accompanying proof refutes it with a nilpotent element of Jordan type `(4, 2)` in `𝔰𝔭₆`.

The former edition stated the additive Jordan-Chevalley decomposition of an endomorphism of a vector
space; tori, roots and the question above did not occur in it.

Conventions.
* The question is stated here in terms of `𝔤` alone. The Lie algebras of connected complex reductive
  groups are the finite-dimensional complex Lie algebras whose radical is the centre
  (`LieAlgebra.HasCentralRadical`), and the Lie algebras of the maximal tori are the Cartan
  subalgebras `H`.
* `n` is nilpotent when `n ∈ [𝔤, 𝔤]` and `ad n` is nilpotent. The first condition excludes nonzero
  central elements, which are semisimple.
* In `n = ∑ εᵢ αᵢ` the symbol `αᵢ` is read as a root vector for the root `αᵢ`. These root vectors may
  be chosen freely, together with `H` and the simple roots.

Not treated: the question what the minimal number of simple roots in such a decomposition is, and the
general question to what extent the refined normal form generalises.
-/

namespace OMA.S_mo_364374_c2

variable {L : Type} [LieRing L] [LieAlgebra ℂ L]

/-- `e` is a root vector for `α`: a nonzero vector on which every `h ∈ H` acts as the scalar `α h`. -/
def IsRootVector (H : LieSubalgebra ℂ L) (α : Module.Dual ℂ H) (e : L) : Prop :=
  e ≠ 0 ∧ ∀ h : H, ⁅(h : L), e⁆ = α h • e

/-- `α` is a root of `L` with respect to `H`: a nonzero linear form that has a root vector. -/
def IsRoot (H : LieSubalgebra ℂ L) (α : Module.Dual ℂ H) : Prop :=
  α ≠ 0 ∧ ∃ e : L, IsRootVector H α e

/-- `Δ` is a set of simple roots: linearly independent roots such that every root is a combination of
them with natural number coefficients, or the negative of such a combination. -/
structure IsSimpleRoots (H : LieSubalgebra ℂ L) (Δ : Finset (Module.Dual ℂ H)) : Prop where
  isRoot : ∀ α ∈ Δ, IsRoot H α
  linearIndependent : LinearIndepOn ℂ id (Δ : Set (Module.Dual ℂ H))
  sameSign : ∀ β, IsRoot H β → ∃ c : Module.Dual ℂ H → ℕ,
    β = ∑ α ∈ Δ, c α • α ∨ β = -∑ α ∈ Δ, c α • α

/-- Every nilpotent element of a complex reductive Lie algebra is `∑ εᵢ eᵢ` with `εᵢ ∈ {0, 1}` and
`eᵢ` root vectors for the simple roots of some Cartan subalgebra. -/
theorem main : ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [LieAlgebra.HasCentralRadical ℂ L] (n : L),
    n ∈ ⁅(⊤ : LieIdeal ℂ L), (⊤ : LieIdeal ℂ L)⁆ → IsNilpotent (LieAlgebra.ad ℂ L n) →
    ∃ H : LieSubalgebra ℂ L, H.IsCartanSubalgebra ∧
      ∃ Δ : Finset (Module.Dual ℂ H), IsSimpleRoots H Δ ∧
      ∃ (e : Module.Dual ℂ H → L) (ε : Module.Dual ℂ H → ℂ),
        (∀ α ∈ Δ, IsRootVector H α (e α)) ∧ (∀ α ∈ Δ, ε α = 0 ∨ ε α = 1) ∧
        n = ∑ α ∈ Δ, ε α • e α := by
  sorry

end OMA.S_mo_364374_c2
