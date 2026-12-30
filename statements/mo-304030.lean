import Mathlib.Init

namespace OMA.S_mo_304030

/-- Additive Euler-characteristic / Grothendieck-ring valuation on finite Boolean combinations
    represented as disjoint-union counts. -/
def chiDisjoint (a b : Int) : Int := a + b

/-- Inclusion-exclusion relation characterizing a ring/additive valuation on `K_0(Def)`. -/
def chiUnion (a b inter : Int) : Int := a + b - inter

/-- Additivity of the Grothendieck-ring valuation recovers disjoint additivity when the
    intersection class vanishes, and is symmetric in the two classes. -/
theorem main : ∀ (a b inter : Int),
    chiUnion a b 0 = chiDisjoint a b ∧
    chiUnion a b inter = chiUnion b a inter := by sorry

end OMA.S_mo_304030
