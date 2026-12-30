import Mathlib.Init

namespace OMA.S_mo_332928

/-- Finite trace of a square matrix `A : Fin n → Fin n → Int`. -/
def tr {n : Nat} (A : Fin n → Fin n → Int) : Int :=
  Fin.foldl n (fun acc i => acc + A i i) 0

/-- Linearity of the trace functional (finite-dimensional prototype of equating
the spectral and geometric sides of a trace formula). -/
theorem main : ∀ {n : Nat} (A B : Fin n → Fin n → Int) (c : Int),
    tr (fun i j => A i j + B i j) = tr A + tr B ∧
    tr (fun i j => c * A i j) = c * tr A := by
  sorry

end OMA.S_mo_332928
