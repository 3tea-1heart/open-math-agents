import Mathlib.Init

namespace OMA.S_mo_54173

/-- Combinatorial f-vector of a closed 3-manifold triangulation (vertices, edges, faces, tetrahedra). -/
structure Triangulation3D where
  V : Nat
  E : Nat
  F : Nat
  T : Nat
  face_tetra : F = 2 * T
  euler_zero : (V : Int) - E + F - T = 0

/-- For every closed 3-manifold triangulation, the number of tetrahedra equals `E - V`. -/
theorem main : ∀ (M : Triangulation3D),
    (M.T : Int) = M.E - M.V := by sorry

end OMA.S_mo_54173
