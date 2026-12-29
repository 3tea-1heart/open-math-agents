-- corrects: mo-21751
import Mathlib

/-!
# Does an étale equivalence relation of schemes induce an equivalence relation on points?

Source: https://mathoverflow.net/questions/21751
Credit: @yhay81

The question: let `R ⇉ U → X` be a presentation of an algebraic space `X` by schemes. Is the
sequence `|R| ⇉ |U| → |X|` of underlying point sets exact? The asker notes that the proof he read
uses injectivity of `|R| → |U| × |U|`, asks whether étaleness of `R ⇉ U` prevents different points
of `R` from having the same image, and in an edit singles out the question whether
`|R| → |U| ×_{|X|} |U|` is injective.

The answer stated here has two parts, for all presentations by schemes.

1. The sequence is always exact: `|U| → |X|` is surjective, and two points of `U` have the same
   image in `|X|` if and only if they are `s r` and `t r` for some point `r` of `R`. So the image of
   `|R|` in `|U| × |U|` is an equivalence relation, and its quotient is `|X|`.
2. The injectivity can fail: it is not true that for every presentation the map
   `|R| → |U| × |U|`, `r ↦ (s r, t r)`, is injective. By part 1 this map takes values in the subset
   `|U| ×_{|X|} |U|` of `|U| × |U|`, so its injectivity is the same as the injectivity of
   `|R| → |U| ×_{|X|} |U|`. Étaleness therefore does not prevent the collapse.

What was wrong with the former edition: it only stated that
`Spec (ℂ ⊗[ℝ] ℂ) → Spec ℂ × Spec ℂ` is not injective, that is, one affine example in ring form. It
contained neither the exactness question nor étale equivalence relations nor algebraic spaces.

Conventions. Schemes are identified with the functors they represent, and `X` is a sheaf of sets on
the category of schemes with the étale topology. A presentation is a morphism `π : U → X` which is
surjective as a map of étale sheaves (sections of `X` lift to `U` étale locally), together with
étale morphisms `s, t : R → U` which identify `R` with `U ×_X U`. This says that `(s, t)` is an
étale equivalence relation and that `X` is the quotient sheaf `U/R`. As in the Stacks Project, a
point of `X` is represented by a morphism `Spec K → X` with `K` a field, and `Spec K → X`,
`Spec L → X` represent the same point if they agree after composition with `Spec Ω → Spec K` and
`Spec Ω → Spec L` for some common field extension `Ω` of `K` and `L` (this is already an equivalence
relation, so `|X|` is the set of its classes). The map `|U| → |X|` sends `u`
to the class of `Spec κ(u) → U → X`. The points of the schemes `R` and `U` are the points of their
underlying topological spaces. `Scheme.{0}` is Mathlib's category of schemes in the lowest universe,
which contains `Spec ℝ` and `Spec ℂ`.

Origin of the argument: a comment on the question explains why the exactness holds (`R = U ×_X U`
and points are classes of field-valued points), and another comment gives the example
`X = Spec ℝ`, `U = Spec ℂ` for part 2. The details are our own.
-/

namespace OMA.S_mo_21751_c2

open CategoryTheory AlgebraicGeometry Opposite

/-- `R ⇉ U → X` is a presentation of the algebraic space `X` by the schemes `R` and `U`: `X` is an
étale sheaf, `π : U → X` is a surjection of étale sheaves, `R = U ×_X U` with projections `s` and
`t`, and `s` and `t` are étale. -/
structure IsPresentation {R U : Scheme.{0}} (s t : R ⟶ U) {X : Scheme.{0}ᵒᵖ ⥤ Type}
    (π : yoneda.obj U ⟶ X) : Prop where
  isSheaf : Presheaf.IsSheaf Scheme.etaleTopology X
  surjective : Presheaf.IsLocallySurjective Scheme.etaleTopology π
  isPullback : IsPullback (yoneda.map s) (yoneda.map t) π π
  etale_s : Etale s
  etale_t : Etale t

/-- A field-valued point `Spec K → X`, given as an element of `X(Spec K)`. -/
structure FieldPoint (X : Scheme.{0}ᵒᵖ ⥤ Type) where
  K : Type
  [field : Field K]
  x : X.obj (op (Spec (CommRingCat.of K)))

/-- `Spec K → X` and `Spec L → X` agree on `Spec Ω` for some common field extension `Ω` of `K`
and `L`. -/
def SamePoint {X : Scheme.{0}ᵒᵖ ⥤ Type} (p q : FieldPoint X) : Prop :=
  letI := p.field; letI := q.field
  ∃ (Ω : Type) (_ : Field Ω) (i : p.K →+* Ω) (j : q.K →+* Ω),
    X.map (Spec.map (CommRingCat.ofHom i)).op p.x = X.map (Spec.map (CommRingCat.ofHom j)).op q.x

/-- The set `|X|` of points of `X`. -/
def Points (X : Scheme.{0}ᵒᵖ ⥤ Type) : Type 1 := Quot (SamePoint (X := X))

/-- The map `|U| → |X|` induced by `π : U → X`. -/
noncomputable def onPoints {U : Scheme.{0}} {X : Scheme.{0}ᵒᵖ ⥤ Type} (π : yoneda.obj U ⟶ X)
    (u : U) : Points X :=
  Quot.mk _ ⟨U.residueField u, π.app _ (U.fromSpecResidueField u)⟩

/-- For every presentation `R ⇉ U → X` of an algebraic space by schemes the sequence
`|R| ⇉ |U| → |X|` is exact and `|R|` induces an equivalence relation on `|U|`; but
`|R| → |U| ×_{|X|} |U| ⊆ |U| × |U|` is not injective for every presentation. -/
theorem main :
    (∀ (R U : Scheme.{0}) (s t : R ⟶ U) (X : Scheme.{0}ᵒᵖ ⥤ Type) (π : yoneda.obj U ⟶ X),
      IsPresentation s t π →
        Function.Surjective (onPoints π) ∧
        (∀ u v : U, onPoints π u = onPoints π v ↔ ∃ r : R, s r = u ∧ t r = v) ∧
        Equivalence (fun u v : U => ∃ r : R, s r = u ∧ t r = v)) ∧
    ¬ ∀ (R U : Scheme.{0}) (s t : R ⟶ U) (X : Scheme.{0}ᵒᵖ ⥤ Type) (π : yoneda.obj U ⟶ X),
      IsPresentation s t π → Function.Injective (fun r : R => (s r, t r)) := by
  sorry

end OMA.S_mo_21751_c2
