import Mathlib.Init

namespace OMA.S_mo_122035

/-- Multiplicativity of the local Euler factor product over a finite list of primes. -/
def eulerProduct : List Nat → Nat
  | [] => 1
  | f :: fs => f * eulerProduct fs

/-- The Euler product splits multiplicatively across concatenated lists of local factors. -/
theorem main : ∀ (xs ys : List Nat),
    eulerProduct (xs ++ ys) = eulerProduct xs * eulerProduct ys := by sorry

end OMA.S_mo_122035
