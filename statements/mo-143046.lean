import Mathlib.Init

/-!
# Software to draw Euclidean polyhedral surfaces

Source: https://mathoverflow.net/questions/143046

Partial formalization of the discrete Gauss-Bonnet / Euler characteristic
combinatorics of a closed triangulated polyhedral surface (`V` vertices,
`E` edges, `F` faces): `3 F = 2 E`, so `E = 3 V - 6` and `F = 2 V - 4` for a
sphere (`V - E + F = 2`), and in general `V - E + F = 2 - 2 g`.
-/

namespace OMA.S_mo_143046

def eulerChar (V E F : Int) : Int := V - E + F
def IsTriangulated (V E F : Int) : Prop := 3 * F = 2 * E

theorem main :
    (∀ V E F g : Int, IsTriangulated V E F → eulerChar V E F = 2 - 2 * g →
      E = 3 * V - 6 + 6 * g ∧ F = 2 * V - 4 + 4 * g) ∧
    (∀ V E F : Int, IsTriangulated V E F → eulerChar V E F = 2 →
      E = 3 * V - 6 ∧ F = 2 * V - 4) ∧
    (IsTriangulated 4 6 4 ∧ eulerChar 4 6 4 = 2) := by
  sorry

end OMA.S_mo_143046
