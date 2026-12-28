import Mathlib.Init

namespace OMA.S_mo_501831

/-- Rank-1 filtered `φ`-module encoded by its Newton slope `tN` (valuation of `φ`)
and Hodge filtration jump `tH`. -/
structure FilteredPhi1 where
  tN : Int
  tH : Int

/-- Tensor product of rank-1 filtered `φ`-modules. -/
def FilteredPhi1.tensor (M N : FilteredPhi1) : FilteredPhi1 :=
  ⟨M.tN + N.tN, M.tH + N.tH⟩

/-- Unit object `1` (trivial filtered `φ`-module). -/
def FilteredPhi1.unit : FilteredPhi1 :=
  ⟨0, 0⟩

/-- Dual object `M∨`. -/
def FilteredPhi1.dual (M : FilteredPhi1) : FilteredPhi1 :=
  ⟨-M.tN, -M.tH⟩

/-- Fontaine's weak admissibility condition in rank 1: `tN(D) = tH(D)`. -/
def IsWeaklyAdmissible (M : FilteredPhi1) : Prop :=
  M.tN = M.tH

/-- The admissibility defect `δ(M) = tN(M) - tH(M)`. -/
def defect (M : FilteredPhi1) : Int :=
  M.tN - M.tH

theorem main :
    (∀ M N : FilteredPhi1, FilteredPhi1.tensor M N = FilteredPhi1.tensor N M) ∧
    (∀ M N P : FilteredPhi1,
      FilteredPhi1.tensor (FilteredPhi1.tensor M N) P =
        FilteredPhi1.tensor M (FilteredPhi1.tensor N P)) ∧
    (∀ M : FilteredPhi1,
      FilteredPhi1.tensor FilteredPhi1.unit M = M ∧
      FilteredPhi1.tensor M FilteredPhi1.unit = M) ∧
    (∀ M : FilteredPhi1,
      FilteredPhi1.tensor M (FilteredPhi1.dual M) = FilteredPhi1.unit) ∧
    IsWeaklyAdmissible FilteredPhi1.unit ∧
    (∀ M N : FilteredPhi1,
      IsWeaklyAdmissible M → IsWeaklyAdmissible N →
      IsWeaklyAdmissible (FilteredPhi1.tensor M N)) ∧
    (∀ M : FilteredPhi1,
      IsWeaklyAdmissible M → IsWeaklyAdmissible (FilteredPhi1.dual M)) ∧
    (∀ M N : FilteredPhi1, defect (FilteredPhi1.tensor M N) = defect M + defect N) ∧
    (∀ M : FilteredPhi1, IsWeaklyAdmissible M ↔ defect M = 0) := by sorry

end OMA.S_mo_501831
