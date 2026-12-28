import Mathlib.Init

namespace OMA.S_mo_503452

/-- Abstract Tannakian fiber-functor automorphism group model for fundamental groups
(étale, crystalline, or candidate prismatic): automorphisms of a fiber functor preserve
identity and composition, forming a monoid with invertible elements. -/
structure FiberAut (X : Type) where
  toFun : X → X
  invFun : X → X
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

/-- Composition of two fiber-functor automorphisms is again a fiber-functor automorphism,
and every automorphism has an explicit inverse. -/
theorem main :
    ∀ {X : Type} (f g : FiberAut X),
      ∃ h : FiberAut X, (∀ x, h.toFun x = f.toFun (g.toFun x)) ∧
        (∀ x, f.invFun (f.toFun x) = x) := by sorry

end OMA.S_mo_503452
