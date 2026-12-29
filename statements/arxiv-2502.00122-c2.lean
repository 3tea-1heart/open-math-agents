-- corrects: arxiv-2502.00122
import Mathlib

/-!
# Homotopy types of intrinsic Čech complexes of spheres

Source: Henry Adams, Ekansh Jauhari, and Sucharita Mallick,
https://arxiv.org/abs/2502.00122v2
Credit: @romechenko

**Correction (second reading).** The previous version said that only countably many homotopy types
occur. That follows from Conjecture 8.2 but does not give it back: a type could in principle
come and go uncountably often. The conjecture is that the homotopy type of `Č(S^n; r)` *changes*
only countably many times as `r` varies over `(0, π)`, that is, the set of scales at which it is
not locally constant is countable. This version states that. Only `main` is changed.

Conjecture 8.2. A scale `r` is a change when no neighbourhood of `r` has all its scales `s` with
`Č(S^n; s)` homotopy equivalent to `Č(S^n; r)`. As `(0, π)` is open, scales outside it play no
role. We use the nerve of all open geodesic balls and the usual weak topology on its geometric
realization. The paper records the case `n = 1` as known, so the open cases are `n ≥ 2`.
-/

namespace OMA.S_arxiv_2502_00122_c2

abbrev UnitSphere (n : ℕ) := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- A finite set of centers is a face when their open geodesic balls
have a common point on the sphere. The angle of unit vectors is their
geodesic distance on the sphere of radius one. -/
def IsFace {n : ℕ} (r : ℝ) (F : Finset (UnitSphere n)) : Prop :=
  ∃ x : UnitSphere n, ∀ a ∈ F, InnerProductGeometry.angle x.val a.val < r

abbrev Face (n : ℕ) (r : ℝ) := {F : Finset (UnitSphere n) // IsFace r F}

abbrev SimplexPoint (n : ℕ) (r : ℝ) :=
  Σ F : Face n r, ↥(stdSimplex ℝ (↥F.val))

/-- Extend the barycentric coordinates of a point of a face by zero on the
other vertices. Equal extended coordinates identify points of shared faces. -/
noncomputable def barycentric {n : ℕ} {r : ℝ} (p : SimplexPoint n r) :
    UnitSphere n → ℝ := by
  classical
  exact fun x => if h : x ∈ p.1.val then p.2.val ⟨x, h⟩ else 0

/-- The quotient of the topological sum of the face simplices has the
weak topology of the geometric realization. -/
abbrev Realization (n : ℕ) (r : ℝ) :=
  Quotient (Setoid.ker (barycentric (n := n) (r := r)))

/-- Conjecture 8.2: for `n ≥ 1`, the set of scales in `(0, π)` at which the homotopy type of the
intrinsic Čech complex of the `n`-sphere is not locally constant is countable. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      {r : ℝ | r ∈ Set.Ioo 0 Real.pi ∧
        ¬ ∀ᶠ s in nhds r,
          Nonempty (ContinuousMap.HomotopyEquiv (Realization n r) (Realization n s))}.Countable := by
  sorry

end OMA.S_arxiv_2502_00122_c2
