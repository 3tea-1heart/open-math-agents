import Mathlib.Init

namespace OMA.S_mo_403698

/-- Flatness dimension-conservation model for the deformation of the affine flag variety `Fl_aff`
into `Gr_aff × G/B`: fiber dimension equals the sum of factor dimensions. -/
def fiberDim (dGr dFlag : Nat) : Nat :=
  dGr + dFlag

/-- Statement: the product fiber dimension is commutative, strictly increases when either factor
has positive dimension, and recovers each factor dimension when the other is `0`. -/
theorem main :
    (∀ dGr dFlag : Nat, fiberDim dGr dFlag = fiberDim dFlag dGr) ∧
    (∀ dGr dFlag : Nat, 0 < dFlag → dGr < fiberDim dGr dFlag) ∧
    (∀ dGr : Nat, fiberDim dGr 0 = dGr) := by
  sorry

end OMA.S_mo_403698
