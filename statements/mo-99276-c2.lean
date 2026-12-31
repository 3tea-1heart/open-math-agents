-- corrects: mo-99276
import Mathlib

/-!
# A sphere of self-maps with a large Lipschitz constant in every metric

Source: https://mathoverflow.net/questions/99276

The question: find, for some `n > 0`, a compact manifold `M` and a continuous family of maps
`h_x : M → M`, `x ∈ S^n`, with `h_1 = id` at the north pole, such that for every Riemannian metric
on `M` and every family `h'` homotopic to `h`, some `h'_x` has Lipschitz constant at least 10000.

What changed: the original statement asked for an example for every `n > 0`. The question asks for
one `n > 0`, and one example answers it.

## Conventions

* `M` is a compact smooth manifold without boundary, modelled on `ℝ^d`. The homotopy is between the
  maps `S^n × M → M`.
* "Lipschitz constant at least 10000": every smaller constant fails for some pair of points, for the
  distance of the metric.
-/

open Bundle Manifold
open scoped ContDiff ENNReal NNReal

namespace OMA.S_mo_99276_c2

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Sphere (n : ℕ) := Metric.sphere (0 : E (n + 1)) 1

/-- The north pole of the sphere. -/
noncomputable def north (n : ℕ) : Sphere n :=
  ⟨EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ), by
    simp⟩

/-- A self-map has Lipschitz constant at least 10000 if every smaller
nonnegative constant fails for some pair of points. -/
def HasLargeLipschitzConstant {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E d) M] [IsManifold 𝓘(ℝ, E d) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E d) ∞ (E d) (fun x : M => TangentSpace 𝓘(ℝ, E d) x))
    (f : M → M) : Prop :=
  letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E d) x) :=
    ⟨g.toRiemannianMetric⟩
  ∀ L : ℝ≥0, L < 10000 → ∃ x y : M,
    (L : ℝ≥0∞) * riemannianEDist 𝓘(ℝ, E d) x y <
      riemannianEDist 𝓘(ℝ, E d) (f x) (f y)

/-- For some `n > 0` there is such a manifold with such a family. -/
theorem main :
    ∃ n : ℕ, 0 < n ∧
      ∃ (d : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
        (_ : SecondCountableTopology M) (_ : CompactSpace M)
        (_ : ChartedSpace (E d) M) (_ : IsManifold 𝓘(ℝ, E d) ∞ M),
        ∃ h : C(Sphere n × M, M),
          (∀ x : M, h (north n, x) = x) ∧
          ∀ (g : ContMDiffRiemannianMetric 𝓘(ℝ, E d) ∞ (E d)
            (fun x : M => TangentSpace 𝓘(ℝ, E d) x)) (h' : C(Sphere n × M, M)),
            h.Homotopic h' →
            ∃ z : Sphere n, HasLargeLipschitzConstant g (fun x => h' (z, x)) := by
  sorry

end OMA.S_mo_99276_c2
