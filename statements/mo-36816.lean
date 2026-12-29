import Mathlib.Init

/-!
# Representation-theoretic interpretation of Jack polynomials

Source: https://mathoverflow.net/questions/36816

Partial formalization: Newton's identities relating power sums `p₁, p₂, p₃`
and elementary symmetric polynomials `e₁, e₂, e₃` in three variables over `Int`.
-/

namespace OMA.S_mo_36816

def p1 (x y z : Int) : Int := x + y + z
def p2 (x y z : Int) : Int := x * x + y * y + z * z
def p3 (x y z : Int) : Int := x * x * x + y * y * y + z * z * z

def e1 (x y z : Int) : Int := x + y + z
def e2 (x y z : Int) : Int := x * y + y * z + z * x
def e3 (x y z : Int) : Int := x * y * z

theorem main :
    ∀ x y z : Int,
      (p1 x y z = e1 x y z) ∧
      (p2 x y z = e1 x y z * p1 x y z - 2 * e2 x y z) ∧
      (p3 x y z = e1 x y z * p2 x y z - e2 x y z * p1 x y z + 3 * e3 x y z) := by
  sorry

end OMA.S_mo_36816
