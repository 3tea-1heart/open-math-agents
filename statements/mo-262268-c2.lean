-- corrects: mo-262268
import Mathlib

/-!
# Does the orbit space represent the naive orbit functor of a reductive group action?

Source: https://mathoverflow.net/questions/262268
Credit: @yhay81

The question. An algebraic group `G` acts on a scheme `X` over a field `k` (the source allows `k` to be
algebraically closed), and `F` is the functor on schemes over `k` that sends `T` to the set `Hom(T, X)`
modulo the action of the group `Hom(T, G)`. Is it true that the space of orbits `X/G` represents `F`
if `G` is reductive?

The answer stated here is no: over every algebraically closed field `k` there are a reductive group `G`
and an action of `G` on `X` such that no scheme over `k` at all represents `F`, so `X/G` does not,
whichever notion of quotient is meant. In addition `X` can be taken affine and of finite type and the
action free, so the failure comes neither from stabilizers nor from a bad `X`. In the comments
Marc Hoyois says that the claim fails for free actions unless `F` is replaced by its fppf
sheafification. The example used in the proof is the multiplicative group acting on `SL₂` by left
multiplication with `diag(c, c⁻¹)`.

Conventions. Schemes over `k` are the objects of `Over (Spec k)`; group objects, actions and
representable functors are those of Mathlib. `IsReductive` is the usual definition over an algebraically
closed field: smooth, connected, affine, and every closed normal subgroup that is reduced, connected and
unipotent is trivial (for these subgroups reduced means the same as smooth). A subgroup is unipotent if each of its `k`-points acts by a unipotent matrix in
every finite-dimensional representation.

The former edition compared two pairs of rational numbers; no scheme, group action or functor occurred
in it. Not treated here: the request of the source for references, and the asker's follow-up in the
comments whether there are examples where `F` is a sheaf and where it is not.
-/

namespace OMA.S_mo_262268_c2

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory Opposite
open scoped MonObj

universe u

/-- The category of schemes over the field `k`. -/
noncomputable abbrev Sch (k : Type u) [Field k] := Over (Spec (CommRingCat.of k))

section Orbits

variable {k : Type u} [Field k] (G X : Sch k) [GrpObj G] [ModObj G X]

/-- Two morphisms `x y : T ⟶ X` are in the same class if `x = g • y` for some `g : T ⟶ G`. -/
def orbitSetoid (T : Sch k) : Setoid (T ⟶ X) where
  r x y := ∃ g : T ⟶ G, x = g • y
  iseqv :=
    { refl := fun x => ⟨1, (one_smul _ x).symm⟩
      symm := fun {x y} h => by
        obtain ⟨g, rfl⟩ := h
        exact ⟨g⁻¹, (inv_smul_smul g y).symm⟩
      trans := fun {x y z} h h' => by
        obtain ⟨g, rfl⟩ := h
        obtain ⟨g', rfl⟩ := h'
        exact ⟨g * g', (mul_smul g g' z).symm⟩ }

/-- The functor `F` of the source: `T` is sent to `Hom(T, X)` modulo `Hom(T, G)`. -/
noncomputable def orbitFunctor : (Sch k)ᵒᵖ ⥤ Type u where
  obj T := Quotient (orbitSetoid G X T.unop)
  map {T T'} f := TypeCat.ofHom (Quotient.map (fun x => f.unop ≫ x) (by
    rintro _ y ⟨g, rfl⟩
    exact ⟨f.unop ≫ g, ModObj.comp_smul _ _ _⟩))
  map_id T := by
    ext x
    induction x using Quotient.inductionOn
    simp
  map_comp f g := by
    ext x
    induction x using Quotient.inductionOn
    simp

/-- The action is free: over every `T`, only the identity fixes a morphism `T ⟶ X`. -/
def IsFreeAction : Prop :=
  ∀ (T : Sch k) (g : T ⟶ G) (x : T ⟶ X), g • x = x → g = 1

end Orbits

section Reductive

variable {k : Type u} [Field k]

/-- The pullback of a matrix of global functions on `H` along `x : T ⟶ H`. -/
noncomputable def pullMatrix {H T : Sch k} {n : ℕ} (M : Matrix (Fin n) (Fin n) Γ(H.left, ⊤)) (x : T ⟶ H) :
    Matrix (Fin n) (Fin n) Γ(T.left, ⊤) :=
  M.map x.left.appTop.hom

/-- A matrix `M` of functions on the group `H` is a representation of `H` on `kⁿ` if
`x ↦ M(x)` is multiplicative and unital on `T`-points, for every `T`. -/
def IsRepresentation (H : Sch k) [GrpObj H] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) Γ(H.left, ⊤)) : Prop :=
  ∀ T : Sch k, pullMatrix M (1 : T ⟶ H) = 1 ∧
    ∀ x y : T ⟶ H, pullMatrix M (x * y) = pullMatrix M x * pullMatrix M y

/-- Every `k`-point of `H` acts by a unipotent matrix in every finite-dimensional representation. -/
def IsUnipotent (H : Sch k) [GrpObj H] : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) Γ(H.left, ⊤)), IsRepresentation H M →
    ∀ h : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ H, IsNilpotent (pullMatrix M h - 1)

/-- The subgroup `i : H ⟶ G` is normal: `g * i(h) * g⁻¹` lies in `H` for all `T`-points. -/
def IsNormalSubgroup {H G : Sch k} [GrpObj H] [GrpObj G] (i : H ⟶ G) : Prop :=
  ∀ (T : Sch k) (g : T ⟶ G) (h : T ⟶ H), ∃ h' : T ⟶ H, h' ≫ i = g * (h ≫ i) * g⁻¹

/-- Reductive groups over an algebraically closed field `k`: smooth connected affine groups in which
every closed normal reduced connected unipotent subgroup is trivial. -/
structure IsReductive (G : Sch k) [GrpObj G] : Prop where
  affine : IsAffine G.left
  smooth : Smooth G.hom
  connected : ConnectedSpace G.left
  radical : ∀ (H : Sch k) [GrpObj H] (i : H ⟶ G) [IsMonHom i], IsClosedImmersion i.left →
    IsNormalSubgroup i → IsReduced H.left → ConnectedSpace H.left → IsUnipotent H → IsIso H.hom

end Reductive

/-- Over every algebraically closed field there is a free action of a reductive group on an affine
scheme of finite type whose naive orbit functor is not representable by any scheme. -/
theorem main : ∀ (k : Type u) [Field k] [IsAlgClosed k],
    ∃ (G X : Sch k) (_ : GrpObj G) (_ : ModObj G X),
      IsReductive G ∧ IsAffine X.left ∧ LocallyOfFiniteType X.hom ∧ IsFreeAction G X ∧
        ¬ (orbitFunctor G X).IsRepresentable := by
  sorry

end OMA.S_mo_262268_c2
