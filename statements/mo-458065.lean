import Mathlib.Init

namespace OMA.S_mo_458065

/-- Abstract equivalence of categories preserving semisimplicity / polystability. -/
structure CatEquiv where
  ObjA : Type
  ObjB : Type
  toB : ObjA → ObjB
  toA : ObjB → ObjA
  left_inv : ∀ a, toA (toB a) = a
  right_inv : ∀ b, toB (toA b) = b
  isSemisimpleA : ObjA → Prop
  isPolystableB : ObjB → Prop
  preserves_ss : ∀ a, isSemisimpleA a ↔ isPolystableB (toB a)

/-- Extension of an equivalence from a full subcategory (local systems) to a larger category (perverse sheaves). -/
structure ExtendedEquiv (base : CatEquiv) where
  ext : CatEquiv
  inclA : base.ObjA → ext.ObjA
  inclB : base.ObjB → ext.ObjB
  comm : ∀ a, ext.toB (inclA a) = inclB (base.toB a)
  inclA_inj : ∀ a1 a2, inclA a1 = inclA a2 → a1 = a2
  inclB_inj : ∀ b1 b2, inclB b1 = inclB b2 → b1 = b2
  preserves_ext : ∀ a, base.isSemisimpleA a ↔ ext.isSemisimpleA (inclA a)

theorem main :
    (∀ (E : CatEquiv) (a1 a2 : E.ObjA), E.toB a1 = E.toB a2 → a1 = a2) ∧
    (∀ (E : CatEquiv) (b : E.ObjB), E.isPolystableB b ↔ E.isSemisimpleA (E.toA b)) ∧
    (∀ (base : CatEquiv) (X : ExtendedEquiv base) (a : base.ObjA),
      base.isSemisimpleA a ↔ X.ext.isPolystableB (X.inclB (base.toB a))) ∧
    (∀ (base : CatEquiv) (X : ExtendedEquiv base) (a1 a2 : base.ObjA),
      X.ext.toB (X.inclA a1) = X.ext.toB (X.inclA a2) → a1 = a2) := by
  sorry

end OMA.S_mo_458065
