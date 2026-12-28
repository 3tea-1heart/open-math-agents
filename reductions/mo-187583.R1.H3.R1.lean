import OMAReductions.R_mo_187583_R1

/-!
Split H3 by SecondCountableTopology M vs ¬ SecondCountableTopology M.
-/

namespace OMA.R_mo_187583_R1_H3_R1

open Set OMA.S_mo_187583
open scoped ContDiff Manifold

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M], SecondCountableTopology M → PositiveCharts M →
    ∀ (d : ℕ), 0 < d → ∀ (p : Disk d → Conormals M), ContinuousFamily p →
      (∀ x : Disk d, ‖x.val‖ = 1 → Foliated (p x)) →
      ∃ H : unitInterval × Disk d → Conormals M, ContinuousFamily H ∧
        (∀ x, H (0, x) = p x) ∧
        (∀ t, ∀ x : Disk d, ‖x.val‖ = 1 → H (t, x) = p x) ∧
        ∀ x, Foliated (H (1, x))

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M], ¬ SecondCountableTopology M → PositiveCharts M →
    ∀ (d : ℕ), 0 < d → ∀ (p : Disk d → Conormals M), ContinuousFamily p →
      (∀ x : Disk d, ‖x.val‖ = 1 → Foliated (p x)) →
      ∃ H : unitInterval × Disk d → Conormals M, ContinuousFamily H ∧
        (∀ x, H (0, x) = p x) ∧
        (∀ t, ∀ x : Disk d, ‖x.val‖ = 1 → H (t, x) = p x) ∧
        ∀ x, Foliated (H (1, x))

theorem main : H1 → H2 → OMA.R_mo_187583_R1.H3 := by
  intro h1 h2 M _ _ _ _ _
  by_cases h : SecondCountableTopology M
  · exact h1 M h
  · exact h2 M (h)

end OMA.R_mo_187583_R1_H3_R1
