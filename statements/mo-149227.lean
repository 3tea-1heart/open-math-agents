import Mathlib.Init

namespace OMA.S_mo_149227

/-- Second cross-effect (deviation from additivity) of a functor/map `f : Int → Int`:
`cr2 f x y = f (x + y) - f x - f y + f 0`. -/
def cr2 (f : Int → Int) (x y : Int) : Int :=
  f (x + y) - f x - f y + f 0

/-- Statement: the second cross-effect is symmetric in `(x, y)`, vanishes whenever either
argument is `0`, and vanishes identically for every additive map `f`. -/
theorem main :
    (∀ (f : Int → Int) (x y : Int), cr2 f x y = cr2 f y x) ∧
    (∀ (f : Int → Int) (x : Int), cr2 f x 0 = 0) ∧
    (∀ (f : Int → Int),
      (∀ x y : Int, f (x + y) = f x + f y) →
      ∀ x y : Int, cr2 f x y = 0) := by
  sorry

end OMA.S_mo_149227
