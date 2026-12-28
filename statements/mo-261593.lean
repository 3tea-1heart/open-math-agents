import Mathlib.Init

namespace OMA.S_mo_261593

/-- Graded index shift `(M(d))_n = M_{n+d}` used in the `Proj` construction. -/
def twistShift (M : Int → Int) (d : Int) (n : Int) : Int := M (n + d)

/-- Twisting is functorial: `M(0) = M` and `(M(d1))(d2) = M(d1 + d2)`. -/
theorem main : ∀ (M : Int → Int) (d1 d2 : Int),
    twistShift M 0 = M ∧
    twistShift (twistShift M d1) d2 = twistShift M (d1 + d2) := by sorry

end OMA.S_mo_261593
