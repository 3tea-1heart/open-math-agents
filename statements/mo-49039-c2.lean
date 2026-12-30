-- corrects: mo-49039
import Mathlib

/-! Source: https://mathoverflow.net/questions/49039
   Use faithful flatness as clarified in comment 119520.
   A smooth proper integral curve over a field is projective. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.S_mo_49039_c2

theorem main :
    ∀ (k : Type) [Field k] (R : Type) [CommRing R] [Algebra k R] [IsNoetherianRing R],
    let S := Spec (CommRingCat.of k)
    let t := Spec.map (CommRingCat.ofHom (algebraMap k R))
    ∀ (C : Scheme.{0}) (c : C ⟶ S) (p : S ⟶ C),
    AlgebraicGeometry.IsIntegral C → AlgebraicGeometry.IsProper c →
    SmoothOfRelativeDimension 1 c → p ≫ c = 𝟙 S →
    ∀ (U : Scheme.{0}) (j : U ⟶ C), IsOpenImmersion j → Set.range j = (Set.range p)ᶜ →
    let B := pullback c t
    let i := pullback.snd j (pullback.fst c t)
    ∀ (Y : Scheme.{0}) (y : Y ⟶ pullback j (pullback.fst c t)),
    (∃ (F : Scheme.{0}) (f : F ⟶ S), Nonempty F ∧ IsAffine F ∧ Smooth f ∧
      ∃ (V : Scheme.{0}) (v : V ⟶ pullback j (pullback.fst c t)),
      Etale v ∧ AlgebraicGeometry.Surjective v ∧
      ∃ a : pullback y v ⟶ F,
        IsPullback a (pullback.snd y v) f (v ≫ i ≫ pullback.fst c t ≫ c)) →
    ∃ (X : Scheme.{0}) (x : X ⟶ B), AlgebraicGeometry.Flat x ∧
      AlgebraicGeometry.Surjective x ∧ ∃ b : Y ⟶ X, IsPullback b y x i := by sorry

end OMA.S_mo_49039_c2
