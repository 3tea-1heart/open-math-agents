import Mathlib.Init

namespace OMA.S_mo_222163

/-- Presheaf functor F : C^op → Type. -/
structure PreSh (C : Type) where
  val : C → Type

/-- Natural transformation between presheaves. -/
structure NatTrans {C : Type} (F G : PreSh C) where
  app : ∀ x : C, F.val x → G.val x

def idNat {C : Type} (F : PreSh C) : NatTrans F F where
  app := fun _ v => v

def compNat {C : Type} {F G H : PreSh C} (α : NatTrans F G) (β : NatTrans G H) : NatTrans F H where
  app := fun x v => β.app x (α.app x v)

/-- Yoneda-style representable map on a category with Hom. -/
theorem main :
    (∀ {C : Type} {F G : PreSh C} (α : NatTrans F G), compNat (idNat F) α = α) ∧
    (∀ {C : Type} {F G : PreSh C} (α : NatTrans F G), compNat α (idNat G) = α) ∧
    (∀ {C : Type} {F G H K : PreSh C}
      (α : NatTrans F G) (β : NatTrans G H) (γ : NatTrans H K),
      compNat (compNat α β) γ = compNat α (compNat β γ)) := by
  sorry

end OMA.S_mo_222163
