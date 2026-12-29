import OMAReductions.R_mo_366431_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_366431_R1_H2_R1_H2_R1

open scoped ContDiff Manifold RealInnerProductSpace
open OMA.S_mo_366431 (E Sphere TwoPointMorse FamilyDimensions)

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M],
    4 ≤ n →
    Nonempty (ContinuousMap.HomotopyEquiv M (Sphere n)) →
    IsGreatest (FamilyDimensions n M) n →
    (¬ ∃ F : M → E (n + 1),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) ∞ F ∧
      ∀ x : Sphere n, TwoPointMorse n (fun y => ⟪(x : E (n + 1)), F y⟫)) →
    Nonempty (Diffeomorph 𝓘(ℝ, E n) 𝓘(ℝ, E n) M (Sphere n) ∞)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M],
    4 ≤ n →
    Nonempty (ContinuousMap.HomotopyEquiv M (Sphere n)) →
    IsGreatest (FamilyDimensions n M) n →
    (¬ ∃ F : M → E (n + 1),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) ∞ F ∧
      ∀ x : Sphere n, TwoPointMorse n (fun y => ⟪(x : E (n + 1)), F y⟫)) →
    Nonempty (Diffeomorph 𝓘(ℝ, E n) 𝓘(ℝ, E n) M (Sphere n) ∞)

theorem main : H1 → H2 → OMA.R_mo_366431_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_366431_R1_H2_R1_H2_R1
