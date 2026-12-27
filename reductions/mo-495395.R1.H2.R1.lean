import OMAReductions.R_mo_495395_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_495395_R1_H2_R1

open scoped Manifold ContDiff
open OMA.S_mo_495395 (IsSmoothingIsotopy)

def H1 : Prop :=
  ∀ (n m : ℕ), n ≤ 300 → ∀ (N M : Type)
    [TopologicalSpace N] [TopologicalSpace M] [T2Space N] [T2Space M]
    [SecondCountableTopology N] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    (h : N → M),
    ¬ (Nonempty (N ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, ℝ)⟯ ℝ) ∧
       Nonempty (M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), 𝓘(ℝ, ℝ)⟯ ℝ)) →
    Topology.IsEmbedding h →
    (∃ F : N × unitInterval → M, IsSmoothingIsotopy n m h F) →
    ∃ G : N × unitInterval → M, IsSmoothingIsotopy n m h G ∧
      ∀ x : N, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
        (fun t => G (x, Set.projIcc 0 1 zero_le_one t)) unitInterval

def H2 : Prop :=
  ∀ (n m : ℕ), 300 < n → ∀ (N M : Type)
    [TopologicalSpace N] [TopologicalSpace M] [T2Space N] [T2Space M]
    [SecondCountableTopology N] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    (h : N → M),
    ¬ (Nonempty (N ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, ℝ)⟯ ℝ) ∧
       Nonempty (M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), 𝓘(ℝ, ℝ)⟯ ℝ)) →
    Topology.IsEmbedding h →
    (∃ F : N × unitInterval → M, IsSmoothingIsotopy n m h F) →
    ∃ G : N × unitInterval → M, IsSmoothingIsotopy n m h G ∧
      ∀ x : N, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
        (fun t => G (x, Set.projIcc 0 1 zero_le_one t)) unitInterval

theorem main : H1 → H2 → OMA.R_mo_495395_R1.H2 := by
  intro h1 h2 n m
  by_cases h : n ≤ 300
  · exact h1 n m h
  · exact h2 n m (Nat.lt_of_not_ge h)

end OMA.R_mo_495395_R1_H2_R1
