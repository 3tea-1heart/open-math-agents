import OMAStatements.S_mo_99276

-- Reduction mo-99276.R1 of Lipschitz constant of a homotopy
-- Credit: @adavidzh

namespace OMA.R_mo_99276_R1
open OMA.S_mo_99276
open Bundle Manifold
open scoped ContDiff ENNReal NNReal

/-- Even residues. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n →
      ∃ (d : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
        (_ : SecondCountableTopology M) (_ : CompactSpace M)
        (_ : ChartedSpace (E d) M) (_ : IsManifold 𝓘(ℝ, E d) ∞ M),
        ∃ h : C(Sphere n × M, M),
          (∀ x : M, h (north n, x) = x) ∧
          ∀ (g : ContMDiffRiemannianMetric 𝓘(ℝ, E d) ∞ (E d)
            (fun x : M => TangentSpace 𝓘(ℝ, E d) x)) (h' : C(Sphere n × M, M)),
            h.Homotopic h' →
            ∃ z : Sphere n, HasLargeLipschitzConstant g (fun x => h' (z, x))

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n →
      ∃ (d : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
        (_ : SecondCountableTopology M) (_ : CompactSpace M)
        (_ : ChartedSpace (E d) M) (_ : IsManifold 𝓘(ℝ, E d) ∞ M),
        ∃ h : C(Sphere n × M, M),
          (∀ x : M, h (north n, x) = x) ∧
          ∀ (g : ContMDiffRiemannianMetric 𝓘(ℝ, E d) ∞ (E d)
            (fun x : M => TangentSpace 𝓘(ℝ, E d) x)) (h' : C(Sphere n × M, M)),
            h.Homotopic h' →
            ∃ z : Sphere n, HasLargeLipschitzConstant g (fun x => h' (z, x))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_99276.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_mo_99276_R1
