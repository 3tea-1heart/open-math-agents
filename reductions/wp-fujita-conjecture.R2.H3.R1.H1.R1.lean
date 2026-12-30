import OMAReductions.R_wp_fujita_conjecture_R2_H3_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_wp_fujita_conjecture_R2_H3_R1_H1_R1

open OMA.S_wp_fujita_conjecture
open scoped Manifold ContDiff

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (_ : 3 ≤ n) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ω M]
    (L : HolomorphicLineBundle n M), IsPositive L →
    ∃ k : ℕ, 0 < k ∧ SpannedBySections L (fun i j x => L.transition i j x ^ k)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (_ : 3 ≤ n) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ω M]
    (L : HolomorphicLineBundle n M), IsPositive L →
    ∃ k : ℕ, 0 < k ∧ SpannedBySections L (fun i j x => L.transition i j x ^ k)

theorem main : H1 → H2 → OMA.R_wp_fujita_conjecture_R2_H3_R1.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_wp_fujita_conjecture_R2_H3_R1_H1_R1
