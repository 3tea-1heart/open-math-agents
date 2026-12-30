import Mathlib.Init

namespace OMA.S_mo_323171

/-- Virtual dimension of a derived fiber product X ×^h_S Y where X, Y have
    codimensions cX, cY inside a smooth ambient scheme S of dimension d. -/
def virtualDim (d cX cY : Int) : Int :=
  d - cX - cY

/-- Excess dimension of an actual intersection of dimension a over its expected (virtual) dimension. -/
def excessDim (actual d cX cY : Int) : Int :=
  actual - virtualDim d cX cY

/-- Symmetry, lower bound for expected intersections, and additivity of virtual dimension
    (characteristic of Steinberg/Hilbert/local-system derived moduli). -/
theorem main :
    (∀ d cX cY : Int, virtualDim d cX cY = virtualDim d cY cX) ∧
    (∀ actual d cX cY : Int, excessDim actual d cX cY = 0 ↔ actual = d - cX - cY) ∧
    (∀ actual d cX cY : Int, actual ≥ d - cX - cY → excessDim actual d cX cY ≥ 0) := by sorry

end OMA.S_mo_323171
