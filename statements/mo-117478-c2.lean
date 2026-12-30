-- corrects: mo-117478
import Mathlib

/-!
# Best constant in the Gagliardo-Nirenberg inequality outside the unit ball

Source: https://mathoverflow.net/questions/117478
Credit: @yhay81

The source recalls the inequality `‖u‖₄⁴ ≤ C ‖u‖₂ ‖∇u‖₂³` on `ℝ^N` with its best constant `C`, and asks
for the best constant `C₁` in the same inequality on `Ω = ℝ^N \ B₁(0)`, with all norms taken over `Ω`.

Answer stated here, for functions that vanish on the unit sphere (the Dirichlet space `H¹₀(Ω)`): `C₁ = C`.
For every `N ≥ 1` the same constants are admissible on `Ω` and on `ℝ^N`. For `N = 3`, the only dimension
in which both sides of the inequality scale in the same way, a least constant exists, it is positive,
and it is the same number on `ℝ³` and on `Ω`. That `C` is determined by the ground state `Q`, which the
source recalls as known, is not restated.

The source does not name a boundary condition. The zero boundary condition is the reading chosen here;
the problem for all of `H¹(Ω)`, without a boundary condition, is not treated.

The former edition asked for test functions with `ContDiff ℝ ⊤`, which means analytic. With compact support
only `u = 0` is left, so every nonnegative constant was admissible. It imposed no boundary condition.

Idea of the proof: extension by zero in one direction, translation of a compactly supported function far away
from the ball in the other.

Conventions: `InH10 Ω u g` says that `u` belongs to `H¹₀(Ω)` with gradient `g`, that is, `(u, g)` is a limit
in `L²(Ω)` of pairs `(φ, ∇φ)` with `φ` smooth and compactly supported in `Ω`. For `Ω = ℝ^N` this is
`H¹(ℝ^N)`. Functions are real valued. Norms are extended nonnegative numbers, so no integral has a default value.
-/

namespace OMA.S_mo_117478_c2

open MeasureTheory Filter Topology
open scoped NNReal ENNReal ContDiff

/-- Euclidean space `ℝ^N`. -/
abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- The domain outside the closed unit ball. -/
def exterior (N : ℕ) : Set (Space N) := {x | 1 < ‖x‖}

/-- Smooth functions with compact support contained in `Ω`. -/
def IsTest {N : ℕ} (Ω : Set (Space N)) (φ : Space N → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `u` lies in `H¹₀(Ω)` and `g` is its weak gradient. -/
def InH10 {N : ℕ} (Ω : Set (Space N)) (u : Space N → ℝ) (g : Space N → Space N) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧ MemLp g 2 (volume.restrict Ω) ∧
  ∃ φ : ℕ → Space N → ℝ, (∀ n, IsTest Ω (φ n)) ∧
    Tendsto (fun n => eLpNorm (φ n - u) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (gradient (φ n) - g) 2 (volume.restrict Ω)) atTop (𝓝 0)

/-- The constants `C` with `‖u‖₄⁴ ≤ C ‖u‖₂ ‖∇u‖₂³` for all `u` in `H¹₀(Ω)`, norms over `Ω`. -/
def admissible {N : ℕ} (Ω : Set (Space N)) : Set ℝ≥0 :=
  {C | ∀ u g, InH10 Ω u g →
    eLpNorm u 4 (volume.restrict Ω) ^ 4 ≤
      C * eLpNorm u 2 (volume.restrict Ω) * eLpNorm g 2 (volume.restrict Ω) ^ 3}

theorem main :
    (∀ N : ℕ, 1 ≤ N → admissible (exterior N) = admissible (Set.univ : Set (Space N))) ∧
    ∃ C : ℝ≥0, 0 < C ∧ IsLeast (admissible (Set.univ : Set (Space 3))) C ∧
      IsLeast (admissible (exterior 3)) C := by
  sorry

end OMA.S_mo_117478_c2
