import Mathlib.Init

namespace OMA.S_mo_235209

/-- A 2x2 integer matrix representing the monodromy of a Solv torus bundle. -/
structure Mat2Z where
  a : Int
  b : Int
  c : Int
  d : Int

def Mat2Z.det (M : Mat2Z) : Int := M.a * M.d - M.b * M.c

def Mat2Z.mul (M N : Mat2Z) : Mat2Z :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

def Mat2Z.id : Mat2Z := ⟨1, 0, 0, 1⟩

/-- The Arnold cat map monodromy generating a discrete Solv lattice. -/
def catMat : Mat2Z := ⟨2, 1, 1, 1⟩

/-- Inverse of the Arnold cat map monodromy. -/
def catInv : Mat2Z := ⟨1, -1, -1, 2⟩

/-- Core algebraic property of the discrete Solv monodromy: `catMat ∈ SL(2, ℤ)` and
`catInv` is its two-sided inverse. -/
theorem main :
    catMat.det = 1 ∧ catMat.mul catInv = Mat2Z.id ∧ catInv.mul catMat = Mat2Z.id := by
  sorry

end OMA.S_mo_235209
