-- corrects: mo-343158
import Mathlib

/-!
# Writing canonically a transitive action as quotient of a simply transitive action

Source: https://mathoverflow.net/questions/343158 (Martin Hairer, 2019)
Credit: @yhay81

The question. A finite group `G` acts transitively on a finite set `Y`. Can one find a finite group
`Ĝ` acting regularly (freely and transitively) on a finite set `P_Y`, a surjective homomorphism
`φ : Ĝ → G` and a surjective map `π : P_Y → Y` with `π (g p) = φ(g) π(p)`, in such a way that the
construction is canonical, that is, functorial in `(G, Y)`? The asker makes the last condition
precise: let `C` be the category of such pairs `(G, Y)`, a morphism being any pair of a group
homomorphism and a map which is equivariant along it (no surjectivity required). Wanted is a functor
`F : C ⥤ Arr(C)` such that `cod (F A) = A`, `dom (F A)` is regular, and `F A` is an epimorphism.

The answer is no, and it stays no under the weakest functoriality proposed in the comments (by YCor),
where only the isomorphisms of pairs are taken as morphisms.

What was wrong with the former edition. It stated only that the quotient of the quaternion group by
its centre does not embed into the quaternion group. It mentioned neither transitive actions, nor
regular covers, nor functoriality, so it did not answer the question.

Conventions.
* `TransPair` is the category `C`. The set `Y` is required to be nonempty, as usual for a transitive
  action. Groups and sets live in `Type`, which contains a copy of every finite group and set.
* `Arrow TransPair` is Mathlib's arrow category `Arr(C)`, and `Arrow.rightFunc` is the codomain
  functor. The condition `cod (F A) = A` is asked only up to a natural isomorphism. An equality of
  functors gives such an isomorphism, so the negative answer below also covers the strict condition.
* `Core TransPair` has the same objects as `C`, and its morphisms are the isomorphisms of `C`.
  By restriction, the second part also excludes such a construction that is functorial on a larger
  class of morphisms, for instance on all morphisms of `C`, or on the surjective ones, about which
  LSpice asked in the comments.
* The first part has the condition that `F A` is an epimorphism of `C`, as in the asker's precise
  formulation. The second part has instead the condition of the original list that `φ` and `π` are
  surjective.

The argument is the one indicated by YCor in the comments: for the quaternion group `G` and its
centre `H`, functoriality on the automorphisms of the pair `(G, G/H)` conflicts with the fact that the
group of `G`-automorphisms of `G/H` does not embed into `G`.
-/

open CategoryTheory

namespace OMA.S_mo_343158_c2

/-- A finite group `G` together with a transitive action on a nonempty finite set `Y`. -/
structure TransPair where
  G : Type
  Y : Type
  [group : Group G]
  [finG : Finite G]
  [finY : Finite Y]
  [nonempty : Nonempty Y]
  [act : MulAction G Y]
  [trans : MulAction.IsPretransitive G Y]

instance (A : TransPair) : Group A.G := A.group
instance (A : TransPair) : Finite A.G := A.finG
instance (A : TransPair) : Finite A.Y := A.finY
instance (A : TransPair) : Nonempty A.Y := A.nonempty
instance (A : TransPair) : MulAction A.G A.Y := A.act
instance (A : TransPair) : MulAction.IsPretransitive A.G A.Y := A.trans

/-- A morphism `(G, Y) → (G', Y')`: a group homomorphism `G → G'` and a map `Y → Y'` which is
equivariant along it. -/
structure TransPair.Hom (A B : TransPair) where
  onGroup : A.G →* B.G
  onSet : A.Y → B.Y
  map_smul : ∀ (g : A.G) (y : A.Y), onSet (g • y) = onGroup g • onSet y

/-- The category of transitive actions of finite groups on finite sets. -/
instance : Category TransPair where
  Hom := TransPair.Hom
  id A := ⟨MonoidHom.id A.G, id, fun _ _ => rfl⟩
  comp f g := ⟨g.onGroup.comp f.onGroup, g.onSet ∘ f.onSet,
    fun a y => by simp [f.map_smul, g.map_smul]⟩

/-- The action is regular, i.e. free and transitive: any point is moved to any other point by exactly
one group element. -/
def TransPair.IsRegular (A : TransPair) : Prop :=
  ∀ y y' : A.Y, ∃! g : A.G, g • y = y'

/-- Both components of a morphism of pairs, the group homomorphism and the map of sets, are
surjective. -/
def IsSurjective {A B : TransPair} (f : A ⟶ B) : Prop :=
  Function.Surjective (TransPair.Hom.onGroup f) ∧ Function.Surjective (TransPair.Hom.onSet f)

/-- There is no functorial way to write the transitive actions of finite groups as quotients of
regular ones: neither a functor on the whole category of pairs, as asked in the source, nor even one
that is functorial for the isomorphisms of pairs only. -/
theorem main :
    (¬ ∃ F : TransPair ⥤ Arrow TransPair,
      Nonempty (F ⋙ Arrow.rightFunc ≅ 𝟭 TransPair) ∧
      ∀ A : TransPair, (F.obj A).left.IsRegular ∧ Epi (F.obj A).hom) ∧
    (¬ ∃ F : Core TransPair ⥤ Arrow TransPair,
      Nonempty (F ⋙ Arrow.rightFunc ≅ Core.inclusion TransPair) ∧
      ∀ A : Core TransPair, (F.obj A).left.IsRegular ∧ IsSurjective (F.obj A).hom) := by
  sorry

end OMA.S_mo_343158_c2
