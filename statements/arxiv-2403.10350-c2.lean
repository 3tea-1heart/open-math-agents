-- corrects: arxiv-2403.10350
import Mathlib

/-!
# Lattice points in the intersection of two cones in dimension at least three

Source: https://arxiv.org/abs/2403.10350
Credit: @yhay81

A. Aksentijević, S. Aleksić, S. Pilipović, On the product of periodic distributions. Product in
shift-invariant spaces. The theorem on products under wave front conditions takes cones `Γ₁`, `Γ₂`
of `ℝ^d` with `Γ₁ ∩ (-Γ₂) = ∅` and assumes its condition a): there are `C > 0` and `γ ≥ 1` with
`card {k ∈ ℤ^d : n - k ∈ Γ₁ and k ∈ Γ₂} ≤ C |n|^γ` for all `n ∈ ℤ^d`. A remark after it treats
`d = 2` with `γ = 2` and states the hypothesis, left without proof there, that a) also holds with
`γ = d` for `d ≥ 3`. The theorem below is this hypothesis, for closed cones. The consequences for
products of distributions, which the source derives from a) and further assumptions, are not stated.

Conventions. A cone is a subset of `ℝ^d` without the origin that is invariant under multiplication
by positive reals; it need not be convex. The cones here are closed in `ℝ^d` without the origin,
which is expressed by saying that the cone together with the origin is closed in `ℝ^d`. The theorem
and the remark of the source write only `cones`; closedness is our reading, and without it the
bound fails (see the example below). The norm is Euclidean, and `C` depends on
`d`, `Γ₁`, `Γ₂` but not on `n`. Finiteness of the set is stated separately, because `Set.ncard` of
an infinite set is `0`.

The former edition had no closedness hypothesis. It therefore allowed `Γ₁` and `-Γ₂` to be disjoint
with a common boundary, as for `Γ₁ = Γ₂ = {x : x₀ > 0}`, where for
`n = (2, 0, ..., 0)` the set contains all `k = (1, m, 0, ..., 0)` and is infinite.
-/

namespace OMA.S_arxiv_2403_10350_c2

open scoped Pointwise

/-- A cone in `ℝ^d` without the origin, closed relative to `ℝ^d` without the origin. -/
structure IsClosedCone {d : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin d))) : Prop where
  zero_notMem : (0 : EuclideanSpace ℝ (Fin d)) ∉ Γ
  smul_mem : ∀ x ∈ Γ, ∀ r : ℝ, 0 < r → r • x ∈ Γ
  isClosed : IsClosed (Γ ∪ {0})

/-- An integer vector as a point of `ℝ^d` with the Euclidean norm. -/
noncomputable def toReal {d : ℕ} (n : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (n i : ℝ))

theorem main : ∀ d : ℕ, 3 ≤ d → ∀ Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)),
    IsClosedCone Γ₁ → IsClosedCone Γ₂ → Γ₁ ∩ (-Γ₂) = ∅ →
    ∃ C : ℝ, 0 < C ∧ ∀ n : Fin d → ℤ,
      {k : Fin d → ℤ | toReal (n - k) ∈ Γ₁ ∧ toReal k ∈ Γ₂}.Finite ∧
      ({k : Fin d → ℤ | toReal (n - k) ∈ Γ₁ ∧ toReal k ∈ Γ₂}.ncard : ℝ) ≤
        C * ‖toReal n‖ ^ d := by
  sorry

end OMA.S_arxiv_2403_10350_c2
