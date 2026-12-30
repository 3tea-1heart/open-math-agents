import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4_H1_R1

/-!
Split H2 by SecondCountableTopology M vs ¬ SecondCountableTopology M.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4_H1_R1_H2_R1

open Filter
open scoped Topology
open Set Filter
open scoped Manifold ContDiff Topology
open Set
open Set
open scoped ContDiff Manifold
open Metric Set
open Metric Set Filter
open scoped Manifold ContDiff ContinuousMap Topology

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [SimplyConnectedSpace M] [CompactSpace M], SecondCountableTopology M → ∃ A : M → PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) M ℂ ∞,
      (∀ x, x ∈ (A x).source ∧ A x x = 0) ∧
      ∀ x y w, w ∈ (A x).source → w ∈ (A y).source →
        AnalyticAt ℂ (fun z => A y ((A x).invFun z)) (A x w)

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [SimplyConnectedSpace M] [CompactSpace M], ¬ SecondCountableTopology M → ∃ A : M → PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) M ℂ ∞,
      (∀ x, x ∈ (A x).source ∧ A x x = 0) ∧
      ∀ x y w, w ∈ (A x).source → w ∈ (A y).source →
        AnalyticAt ℂ (fun z => A y ((A x).invFun z)) (A x w)

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4_H1_R1.H2 := by
  intro h1 h2 M _ _ _ _ _ _
  by_cases h : SecondCountableTopology M
  · exact h1 M h
  · exact h2 M (h)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4_H1_R1_H2_R1
