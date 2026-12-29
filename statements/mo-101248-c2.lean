-- corrects: mo-101248
import Mathlib

/-!
# Invariant ideals in split Hopf algebroids

Source: https://mathoverflow.net/questions/101248
Credit: @yhay81

The source takes a split Hopf algebroid (S, S ⊗ B) over K and quotes an exercise from Ravenel: an ideal J of S is
invariant under the group Hom(B, K) if and only if η_R(J) ⊆ J(S ⊗ B). It asks where the action of Hom(B, K) on S comes
from, given the evident action on Hom(S, K).

The former edition treated only S = K[x], B = K[t] with translations, over fields. This edition is about every split Hopf algebroid
over every commutative ring K (commutative algebras, no grading).

Conventions. The left unit is s ↦ s ⊗ 1, and the structure maps of the Hopf algebroid come from those of B, so the
remaining datum is the right unit η_R : S → S ⊗ B, a coassociative and counital algebra map. Hom(B, R) is the set of
K-algebra maps, a group under convolution (`WithConv` in Mathlib).

The theorem has four parts.
1. The composite S → S ⊗ B → S ⊗ K = S of η_R and 1 ⊗ α, given by Eric Peterson in a comment, defines an action of the
   group Hom(B, K) on S by algebra automorphisms, and it induces the action (x, α) ↦ (x ⊗ α) ∘ η_R on Hom(S, K). An ideal
   J is invariant if this action restricts to J.
2. The exercise is true when the group is read as the functor R ↦ Hom(B, R): η_R(J) ⊆ J(S ⊗ B) if and only if, for every
   commutative K-algebra R, the extension of J to S ⊗ R is invariant under Hom(B, R).
3. With the group Hom(B, K) alone, the exercise is true for all S and J over given K and B if and only if, for every
   commutative K-algebra A, only 0 in A ⊗ B is killed by all maps 1 ⊗ α with α in Hom(B, K).
4. This condition can fail, so the exercise is false in general with the group Hom(B, K) alone. The proof uses K = F_2 and
   B = F_2[T, T⁻¹], where Hom(B, K) is trivial.
-/

namespace OMA.S_mo_101248_c2

open TensorProduct

universe u

/-- A split Hopf algebroid `(S, S ⊗ B)` over `K`, given by its right unit. -/
structure SplitHopfAlgebroid (K S B : Type u) [CommRing K] [CommRing S] [Algebra K S]
    [CommRing B] [HopfAlgebra K B] where
  /-- the right unit -/
  etaR : S →ₐ[K] S ⊗[K] B
  /-- `(η_R ⊗ 1) ∘ η_R = (1 ⊗ Δ) ∘ η_R` -/
  coassoc : ∀ s : S, Algebra.TensorProduct.assoc K K K S B B
      (Algebra.TensorProduct.map etaR (AlgHom.id K B) (etaR s)) =
    Algebra.TensorProduct.map (AlgHom.id K S) (Bialgebra.comulAlgHom K B) (etaR s)
  /-- `(1 ⊗ ε) ∘ η_R = 1` -/
  counit : ∀ s : S, Algebra.TensorProduct.rid K K S
      (Algebra.TensorProduct.map (AlgHom.id K S) (Bialgebra.counitAlgHom K B) (etaR s)) = s

variable {K S B : Type u} [CommRing K] [CommRing S] [Algebra K S] [CommRing B] [HopfAlgebra K B]

/-- The map `S → S ⊗ B → S ⊗ K = S` attached to `α : B → K`. -/
noncomputable def act (H : SplitHopfAlgebroid K S B) (α : B →ₐ[K] K) : S →ₐ[K] S :=
  (Algebra.TensorProduct.rid K K S).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id K S) α).comp H.etaR)

/-- The map `S ⊗ R → S ⊗ R`, `s ⊗ r ↦ (1 ⊗ α)(η_R s) * (1 ⊗ r)`, attached to `α : B → R`. -/
noncomputable def actBase (H : SplitHopfAlgebroid K S B) (R : Type u) [CommRing R] [Algebra K R]
    (α : B →ₐ[K] R) : S ⊗[K] R →ₐ[K] S ⊗[K] R :=
  Algebra.TensorProduct.lift ((Algebra.TensorProduct.map (AlgHom.id K S) α).comp H.etaR)
    Algebra.TensorProduct.includeRight (fun _ _ => Commute.all _ _)

/-- The extension of the ideal `J` of `S` to `S ⊗ R`. -/
noncomputable def extend (R : Type u) [CommRing R] [Algebra K R] (J : Ideal S) :
    Ideal (S ⊗[K] R) :=
  J.map (Algebra.TensorProduct.includeLeft : S →ₐ[K] S ⊗[K] R)

/-- `J` is invariant under the group `Hom(B, K)`. -/
def Invariant (H : SplitHopfAlgebroid K S B) (J : Ideal S) : Prop :=
  ∀ α : B →ₐ[K] K, ∀ s ∈ J, act H α s ∈ J

/-- For every `R`, the extension of `J` to `S ⊗ R` is invariant under the group `Hom(B, R)`. -/
def FunctoriallyInvariant (H : SplitHopfAlgebroid K S B) (J : Ideal S) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra K R] (α : B →ₐ[K] R),
    ∀ z ∈ extend (K := K) R J, actBase H R α z ∈ extend (K := K) R J

/-- `η_R(J) ⊆ J(S ⊗ B)`. -/
def RightUnitCondition (H : SplitHopfAlgebroid K S B) (J : Ideal S) : Prop :=
  ∀ s ∈ J, H.etaR s ∈ extend (K := K) B J

theorem main :
    (∀ (K S B : Type u) [CommRing K] [CommRing S] [Algebra K S] [CommRing B] [HopfAlgebra K B]
      (H : SplitHopfAlgebroid K S B),
      ∃ ρ : WithConv (B →ₐ[K] K) →* (S ≃ₐ[K] S),
        (∀ (α : B →ₐ[K] K) (s : S), ρ (WithConv.toConv α) s = act H α s) ∧
        (∀ (x : S →ₐ[K] K) (α : B →ₐ[K] K) (s : S), x (ρ (WithConv.toConv α) s) =
          Algebra.TensorProduct.lift x α (fun _ _ => Commute.all _ _) (H.etaR s))) ∧
    (∀ (K S B : Type u) [CommRing K] [CommRing S] [Algebra K S] [CommRing B] [HopfAlgebra K B]
      (H : SplitHopfAlgebroid K S B) (J : Ideal S),
      FunctoriallyInvariant H J ↔ RightUnitCondition H J) ∧
    (∀ (K B : Type u) [CommRing K] [CommRing B] [HopfAlgebra K B],
      (∀ (S : Type u) [CommRing S] [Algebra K S] (H : SplitHopfAlgebroid K S B) (J : Ideal S),
        Invariant H J ↔ RightUnitCondition H J) ↔
      (∀ (A : Type u) [CommRing A] [Algebra K A] (z : A ⊗[K] B),
        (∀ α : B →ₐ[K] K, Algebra.TensorProduct.map (AlgHom.id K A) α z = 0) → z = 0)) ∧
    ¬ (∀ (K S B : Type) [CommRing K] [CommRing S] [Algebra K S] [CommRing B] [HopfAlgebra K B]
      (H : SplitHopfAlgebroid K S B) (J : Ideal S),
      Invariant H J ↔ RightUnitCondition H J) := by
  sorry

end OMA.S_mo_101248_c2
