import Mathlib.Init

namespace OMA.S_mo_424661

/-- Homological invariants of a proper ideal I in a local Cohen-Macaulay ring R
    satisfying Auslander-Buchsbaum: depth(R/I) + pdim(R/I) = depth(R). -/
structure PerfectIdealInvariants where
  depthR : Nat
  depthMod : Nat
  pdimMod : Nat
  gradeI : Nat
  grade_le_pdim : gradeI ≤ pdimMod
  ab_formula : depthMod + pdimMod = depthR

/-- An ideal is perfect iff grade(I) = pdim(R/I). -/
def isPerfect (x : PerfectIdealInvariants) : Prop :=
  x.gradeI = x.pdimMod

/-- For any perfect ideal satisfying Auslander-Buchsbaum, depth(R/I) + grade(I) = depth(R)
    and grade(I) ≤ depth(R). -/
theorem main :
    ∀ x : PerfectIdealInvariants,
      isPerfect x → x.depthMod + x.gradeI = x.depthR ∧ x.gradeI ≤ x.depthR := by sorry

end OMA.S_mo_424661
