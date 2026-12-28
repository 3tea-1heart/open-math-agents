import Mathlib.Init

namespace OMA.S_mo_421421

/-- Non-abelian `Hom` functor composition law for pointed sets. -/
structure PointedSet where
  Carrier : Type
  base : Carrier

structure PointedMap (A B : PointedSet) where
  toFun : A.Carrier → B.Carrier
  map_base : toFun A.base = B.base

def compMap {A B C : PointedSet} (g : PointedMap B C) (f : PointedMap A B) : PointedMap A C :=
  ⟨fun x => g.toFun (f.toFun x), by rw [f.map_base, g.map_base]⟩

def idMap (A : PointedSet) : PointedMap A A :=
  ⟨fun x => x, rfl⟩

/-- Functoriality: precomposition and postcomposition define associative, unital
    non-abelian `Hom` actions. -/
theorem main : ∀ {A B C D : PointedSet} (h : PointedMap C D) (g : PointedMap B C) (f : PointedMap A B),
    compMap h (compMap g f) = compMap (compMap h g) f ∧
    compMap (idMap B) f = f ∧
    compMap f (idMap A) = f := by sorry

end OMA.S_mo_421421
