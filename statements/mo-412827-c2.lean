-- corrects: mo-412827
import Mathlib

/-!
# The exterior derivative on the real line is not a Kähler differential

Source: https://mathoverflow.net/questions/412827
Credit: @yhay81

The source quotes a proof, from section 14.10 of Jet Nestruev's Smooth Manifolds and Observables,
that `d e^x ≠ e^x d x` in the Kähler differentials `Ω_{A/ℝ}` of `A = C^∞(ℝ)`, and asks for an
explanation of two of its steps, point 5 and point 6. The statement below consists of these two
steps, for the objects of the source, and of the conclusion of the proof. The former edition
stated only point 1, the algebraic independence of `x` and `e^x`, which the asker finds easy to
follow.

Notation: `x, e : A` are the identity function and the exponential function, `B = ℝ[x, e^x]` is
the subalgebra of `A` they generate, `S = B \ {0}` (that it is a multiplicative set is part of the
statement), `Localization S` is `A₁ = S⁻¹A`, and `FractionRing B` is the field `F`.

* Point 5. For every maximal ideal `I` of `A₁` there is an injective ring homomorphism
  `ι : F → A₁/I`. It is the natural one: on `B` it is the map `B ⊆ A → A₁ → A₁/I`.
* Point 6. Along this `ι`, every `ℝ`-derivation `δ` of `F` extends to an `ℝ`-derivation of `A₁/I`.
  The source needs this for the extension to `F` of the derivation `∂/∂Y` of `ℝ[X, Y] ≅ B`.
* Conclusion. `d e^x ≠ e^x d x` in `Ω_{A/ℝ}`.

Both points were answered in a comment by abx: a homomorphism of fields is always injective, and
in characteristic 0 a derivation of `F` always extends to `A₁/I` (with a reference to Lang's Algebra).
Not treated: the asker's later remark in a comment, whether `I` can be selected in a more concrete
manner, without the hidden use of the axiom of choice.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_412827_c2

theorem main : ∀ x e : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯, (∀ t, x t = t) → (∀ t, e t = Real.exp t) →
    (∃ S : Submonoid C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯,
      (∀ a, a ∈ S ↔ a ∈ Algebra.adjoin ℝ {x, e} ∧ a ≠ 0) ∧
      ∀ I : Ideal (Localization S), I.IsMaximal →
        ∃ ι : FractionRing (Algebra.adjoin ℝ {x, e}) →+* Localization S ⧸ I,
          Function.Injective ι ∧
          (∀ b : Algebra.adjoin ℝ {x, e},
            ι (algebraMap _ _ b) = Ideal.Quotient.mk I (algebraMap _ (Localization S) b.1)) ∧
          ∀ δ : Derivation ℝ (FractionRing (Algebra.adjoin ℝ {x, e}))
              (FractionRing (Algebra.adjoin ℝ {x, e})),
            ∃ δ' : Derivation ℝ (Localization S ⧸ I) (Localization S ⧸ I),
              ∀ f, δ' (ι f) = ι (δ f)) ∧
    KaehlerDifferential.D ℝ C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ e ≠
      e • KaehlerDifferential.D ℝ C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ x := by
  sorry

end OMA.S_mo_412827_c2
