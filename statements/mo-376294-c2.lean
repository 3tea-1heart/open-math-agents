-- corrects: mo-376294
import Mathlib

/-!
# Stabilisation of crossed modules

Source: https://mathoverflow.net/questions/376294
Credit: @yhay81

The question: is there a stabilisation functor from crossed modules to stable crossed modules
(in the sense of Conduché, Def. 3.1 of the cited paper, recalled in the edit of the post)?

Reading: every stable crossed module is in particular a crossed module, with the action
`ᵐℓ = [[m, f ℓ]] ℓ` given in the post. This defines a forgetful functor from stable crossed modules
to crossed modules, and a stabilisation functor is a left adjoint of it. The post does not spell
out the word `stabilisation`; the left adjoint is the reading given in the comments of
მამუკა ჯიბლაძე and Fernando Muro. The statement says that the left adjoint exists.

The former edition stated only the background remark that a stable crossed module is a crossed
module. Here that remark is a part of the definition of the forgetful functor.

Conventions: the commutator is `[a, b] = a * b * a⁻¹ * b⁻¹`, the one for which `f (ᵐℓ) = m (f ℓ) m⁻¹`
holds. The groups `L` and `M` lie in one arbitrary universe. A morphism is a pair of group
homomorphisms that commutes with `f` and with the action (for crossed modules) or with the bracket
(for stable crossed modules).

Argument: მამუკა ჯიბლაძე's comment proposes to keep `M` and to divide the free product of `L` and
the free group on `M × M` by the required relations. Fernando Muro's comment gives another argument,
by local presentability.

Not treated: the second question of the post, whether it would help to view a crossed module as a
group in categories and to try to define its abelianisation.
-/

namespace OMA.S_mo_376294_c2

open CategoryTheory

universe u

/-- A crossed module: a group morphism `f : L → M` and an action of `M` on `L` by automorphisms such
that `f` is equivariant and the Peiffer identity holds. -/
structure XMod : Type (u + 1) where
  L : Type u
  M : Type u
  [groupL : Group L]
  [groupM : Group M]
  f : L →* M
  act : M →* MulAut L
  f_act : ∀ (m : M) (l : L), f (act m l) = m * f l * m⁻¹
  peiffer : ∀ l l' : L, act (f l) l' = l * l' * l⁻¹

/-- A stable crossed module: a group morphism `f : L → M` and a map `br : M × M → L`, written
`[[m, m']]` in the post, with the four axioms listed there. -/
structure StableXMod : Type (u + 1) where
  L : Type u
  M : Type u
  [groupL : Group L]
  [groupM : Group M]
  f : L →* M
  br : M → M → L
  f_br : ∀ m m' : M, f (br m m') = m * m' * m⁻¹ * m'⁻¹
  br_f : ∀ l l' : L, br (f l) (f l') = l * l' * l⁻¹ * l'⁻¹
  br_symm : ∀ m m' : M, br m' m = (br m m')⁻¹
  br_mul : ∀ m m' m'' : M,
    br (m * m') m'' = br (m * m' * m⁻¹) (m * m'' * m⁻¹) * br m m''

instance (X : XMod.{u}) : Group X.L := X.groupL
instance (X : XMod.{u}) : Group X.M := X.groupM
instance (X : StableXMod.{u}) : Group X.L := X.groupL
instance (X : StableXMod.{u}) : Group X.M := X.groupM

/-- Morphisms of crossed modules. -/
structure XMod.Hom (X Y : XMod.{u}) : Type u where
  onL : X.L →* Y.L
  onM : X.M →* Y.M
  comm : ∀ l, Y.f (onL l) = onM (X.f l)
  map_act : ∀ m l, onL (X.act m l) = Y.act (onM m) (onL l)

/-- Morphisms of stable crossed modules. -/
structure StableXMod.Hom (X Y : StableXMod.{u}) : Type u where
  onL : X.L →* Y.L
  onM : X.M →* Y.M
  comm : ∀ l, Y.f (onL l) = onM (X.f l)
  map_br : ∀ m m', onL (X.br m m') = Y.br (onM m) (onM m')

/-- The category of crossed modules. -/
instance : Category.{u} XMod.{u} where
  Hom := XMod.Hom
  id X := ⟨MonoidHom.id _, MonoidHom.id _, fun _ => rfl, fun _ _ => rfl⟩
  comp a b := ⟨b.onL.comp a.onL, b.onM.comp a.onM,
    fun l => by simp [a.comm, b.comm], fun m l => by simp [a.map_act, b.map_act]⟩

/-- The category of stable crossed modules. -/
instance : Category.{u} StableXMod.{u} where
  Hom := StableXMod.Hom
  id X := ⟨MonoidHom.id _, MonoidHom.id _, fun _ => rfl, fun _ _ => rfl⟩
  comp a b := ⟨b.onL.comp a.onL, b.onM.comp a.onM,
    fun l => by simp [a.comm, b.comm], fun m m' => by simp [a.map_br, b.map_br]⟩

/-- The crossed module underlying a stable crossed module, with the action `ᵐℓ = [[m, f ℓ]] ℓ`. -/
def StableXMod.toXMod (X : StableXMod.{u}) : XMod.{u} :=
  have hf : ∀ m l, X.f (X.br m (X.f l) * l) = m * X.f l * m⁻¹ := fun m l => by
    rw [map_mul, X.f_br]; group
  have hone : ∀ l, X.br 1 (X.f l) * l = l := fun l => by
    have h := X.br_mul 1 1 (X.f l)
    simp only [one_mul, inv_one, mul_one] at h
    rw [left_eq_mul.mp h, one_mul]
  have hmul : ∀ m n l, X.br (m * n) (X.f l) * l
      = X.br m (X.f (X.br n (X.f l) * l)) * (X.br n (X.f l) * l) := fun m n l => by
    have h := X.br_mul n (n⁻¹ * m * n) (X.f l)
    rw [show n * (n⁻¹ * m * n) = m * n by group, show m * n * n⁻¹ = m by group] at h
    rw [h, hf, mul_assoc]
  have hdist : ∀ m l l', X.br m (X.f (l * l')) * (l * l')
      = (X.br m (X.f l) * l) * (X.br m (X.f l') * l') := fun m l l' => by
    have h1 := X.br_mul (X.f l) m (X.f l')
    have h2 := X.br_mul m (m⁻¹ * X.f l * m) (X.f l')
    rw [show m * (m⁻¹ * X.f l * m) = X.f l * m by group,
      show X.f l * m * m⁻¹ = X.f l by group, ← hf, X.br_f, h1, X.br_f] at h2
    have h3 := X.br_mul (X.f l) (X.f l') m
    rw [X.br_symm (X.f l * m * (X.f l)⁻¹)] at h3
    have h4 := X.br_symm m (X.f l * X.f l')
    rw [h3, X.br_symm m (X.f l)] at h4
    have h5 := eq_mul_inv_of_mul_eq h2
    rw [h5] at h4
    rw [map_mul, ← inv_inv (X.br m (X.f l * X.f l')), ← h4]
    group
  { L := X.L
    M := X.M
    f := X.f
    act := MonoidHom.mk' (fun m =>
      { toFun := fun l => X.br m (X.f l) * l
        invFun := fun l => X.br m⁻¹ (X.f l) * l
        left_inv := fun l => by
          beta_reduce; rw [← hmul, inv_mul_cancel, hone]
        right_inv := fun l => by
          beta_reduce; rw [← hmul, mul_inv_cancel, hone]
        map_mul' := hdist m }) (fun m n => MulEquiv.ext (hmul m n))
    f_act := hf
    peiffer := fun l l' => by
      change X.br (X.f l) (X.f l') * l' = _
      rw [X.br_f]; group }

/-- The forgetful functor from stable crossed modules to crossed modules. -/
def forgetful : StableXMod.{u} ⥤ XMod.{u} where
  obj X := X.toXMod
  map {X Y} a := ⟨a.onL, a.onM, a.comm, fun (m : X.M) (l : X.L) => by
    change a.onL (X.br m (X.f l) * l) = Y.br (a.onM m) (Y.f (a.onL l)) * a.onL l
    rw [map_mul, a.map_br, a.comm]⟩

/-- There is a stabilisation functor: the forgetful functor from stable crossed modules to crossed
modules has a left adjoint. -/
theorem main : ∃ F : XMod.{u} ⥤ StableXMod.{u}, Nonempty (F ⊣ forgetful.{u}) := by
  sorry

end OMA.S_mo_376294_c2
