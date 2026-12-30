-- corrects: arxiv-2610.25845
import Mathlib

/-!
# Embedding a reduced finitely generated algebra into a quotient of itself

Source: https://arxiv.org/abs/2610.25845
(Mohsen Asgharzadeh and Elham Mahdavi, "Embedding into Quotient")
Credit: @yhay81

The first question of the paper, which it calls an implicit question of Bass: if `A` is a finitely
generated reduced commutative `R`-algebra and `A → A/J` is an `R`-algebra monomorphism, must `J = 0`?

The edition states the affirmative answer, which the paper gives in its theorem that the question
is true. `R` is any commutative ring, `A` any reduced commutative `R`-algebra of finite type, `J` any
ideal of `A`, and the monomorphism is any injective `R`-algebra homomorphism `A → A/J`, not only
the quotient map.

The former edition stated two facts beside this question (what an isomorphism `A ≅ A/J` implies, and
the example of a polynomial ring in infinitely many variables).

Not treated: the paper's results on non-reduced algebras and on modules, its question whether the
noetherian hypothesis matters in its proposition on modules `M` that embed into `M/JM`, and its
question on `R`-linear epimorphisms between `A` and `J`.
-/

namespace OMA.S_arxiv_2610_25845_c2

/-- Let `A` be a reduced finitely generated commutative `R`-algebra and `J` an ideal of `A`.
If there is an injective `R`-algebra homomorphism `A → A/J`, then `J = 0`. -/
theorem main :
    ∀ (R : Type*) (A : Type*) [CommRing R] [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
      [IsReduced A] (J : Ideal A) (φ : A →ₐ[R] A ⧸ J), Function.Injective φ → J = ⊥ := by
  sorry

end OMA.S_arxiv_2610_25845_c2
