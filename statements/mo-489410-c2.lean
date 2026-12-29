-- corrects: mo-489410
import Mathlib

/-!
# Extensions of completely bounded homomorphisms

Source: https://mathoverflow.net/questions/489410 (2025).
Credit: @yhay81

For a unital C*-algebra `A` and a C*-subalgebra `M` with `1 ∈ M`, the source considers the condition

(Ext) every unital completely bounded homomorphism `φ : M → B(H)` extends to a unital completely
bounded homomorphism `ψ : A → B(H)` with the same c.b. norm.

It shows that (Ext) fails for the diagonal `M = ℂ ⊕ ℂ` of `A = M₂(ℂ)`, and asks: are there
C*-algebras `A` and C*-subalgebras `M` that satisfy (Ext), or is multiplicativity too strong a
condition?

The former edition stated only failures of the extension (the diagonal of `M₂(ℂ)` and the
`(1,1)`-corner) and not the question. This edition states the condition (Ext) itself and the answer,
which is yes:

* (Ext) holds whenever there is a `*`-homomorphism `A → M` that is the identity on `M` (such an `M` is automatically closed);
* such pairs are plentiful: every nonzero unital C*-algebra `B` is `*`-isomorphic to a closed proper
  unital `*`-subalgebra `M` of some unital C*-algebra `A` such that (Ext) holds. So (Ext) puts no
  restriction on the algebra `M` alone. Properness excludes the trivial pairs `M = A`;
* (Ext) is a real condition: it fails for the example of the source, `A = M₂(ℂ)` with `M` the
  diagonal and `φ(z, w) = z`. Here `M₂(ℂ)` is any C*-algebra `A` with a `*`-isomorphism `e` onto the
  `2 × 2` complex matrices (the C*-norm is unique), and `M` is the preimage of the diagonal.

A description of all pairs with (Ext) is not asked in the source and is not stated here.

Conventions. Homomorphisms are unital, `ℂ`-linear and multiplicative, but not assumed to preserve
`*`. The c.b. norm is the supremum over `n` of the norms of the maps `Mₙ(M) → Mₙ(B(H))`, with value
`∞` allowed, where `Mₙ(M)` has the norm of the C*-algebra `Mₙ(A)` (`CStarMatrix`). An extension with
the same finite c.b. norm is completely bounded. Mathlib builds the norm of `CStarMatrix` with the
help of an order on the coefficient algebra, so an order that makes `A` a star-ordered ring is
carried along. All algebras and Hilbert spaces live in `Type`.

The argument is our own and elementary: compose `φ` with the `*`-homomorphism `A → M`, and take
`A = B × B` with `M` the diagonal copy of `B`.
-/

namespace OMA.S_mo_489410_c2

open scoped ENNReal

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The c.b. norm of `φ : S → B(H)` for a `*`-subalgebra `S` of `A`: the supremum of the norms of
`(φ (X i j))` over all square matrices `X` over `S` of norm at most `1` in `Mₙ(A)`. -/
noncomputable def cbNorm (S : StarSubalgebra ℂ A) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (φ : S →ₐ[ℂ] (H →L[ℂ] H)) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (X : Matrix (Fin n) (Fin n) S)
    (_ : ‖CStarMatrix.ofMatrix (X.map (fun s => (s : A)))‖ ≤ 1),
    ENNReal.ofReal ‖CStarMatrix.ofMatrix (X.map φ)‖

/-- Condition (Ext) for `M ⊆ A`: every unital completely bounded homomorphism `φ : M → B(H)` extends
to a unital homomorphism `ψ : A → B(H)` with the same c.b. norm. Here `A` is written as the largest
subalgebra `⊤` of itself, so that `cbNorm` applies to `ψ`. -/
def Ext (M : StarSubalgebra ℂ A) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : M →ₐ[ℂ] (H →L[ℂ] H)), cbNorm M φ < ⊤ →
    ∃ ψ : (⊤ : StarSubalgebra ℂ A) →ₐ[ℂ] (H →L[ℂ] H),
      (∀ m : M, ψ ⟨m, trivial⟩ = φ m) ∧ cbNorm ⊤ ψ = cbNorm M φ

/-- Pairs `M ⊆ A` with (Ext) exist: every `*`-retract `M` of `A` has it, every nonzero unital
C*-algebra occurs as a proper such `M`, and the diagonal of `M₂(ℂ)` does not have it. -/
theorem main :
    (∀ (A : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (M : StarSubalgebra ℂ A)
      (ρ : A →⋆ₐ[ℂ] M), (∀ m : M, ρ m = m) → Ext M) ∧
    (∀ (B : Type) [CStarAlgebra B] [Nontrivial B],
      ∃ (A : Type) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
        (M : StarSubalgebra ℂ A),
        IsClosed (M : Set A) ∧ M ≠ ⊤ ∧ Nonempty (B ≃⋆ₐ[ℂ] M) ∧ Ext M) ∧
    (∀ (A : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (M : StarSubalgebra ℂ A)
      (e : A ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      (∀ a : A, a ∈ M ↔ e a 0 1 = 0 ∧ e a 1 0 = 0) → ¬ Ext M) := by
  sorry

end OMA.S_mo_489410_c2
