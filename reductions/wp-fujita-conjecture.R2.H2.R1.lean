import OMAReductions.R_wp_fujita_conjecture_R2

/-!
# Split of Surface Fujita Conjecture (`wp-fujita-conjecture.R2.H2`, Reider's Theorem) into Freeness vs Very Ampleness

Separates the complex surface case (`dim = 2`) into:
- `H1`: base-point freeness (`3 ≤ m → SpannedBySections L (adjointTransition L m)`),
- `H2`: very ampleness (`4 ≤ m → VeryAmple L (adjointTransition L m)`).
-/

open OMA.S_wp_fujita_conjecture
open scoped Manifold ContDiff

namespace OMA.R_wp_fujita_conjecture_R2_H2_R1

/-- Base-point freeness of `K_M + m L` (`3 ≤ m`) on compact complex surfaces (Reider Part I). -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates 2) M] [IsManifold (𝓘(ℂ, Coordinates 2)) ω M]
    (L : HolomorphicLineBundle 2 M), IsPositive L → ∀ m : ℕ,
    3 ≤ m → SpannedBySections L (adjointTransition L m)

/-- Very ampleness of `K_M + m L` (`4 ≤ m`) on compact complex surfaces (Reider Part II). -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates 2) M] [IsManifold (𝓘(ℂ, Coordinates 2)) ω M]
    (L : HolomorphicLineBundle 2 M), IsPositive L → ∀ m : ℕ,
    4 ≤ m → VeryAmple L (adjointTransition L m)

theorem main : H1 → H2 → OMA.R_wp_fujita_conjecture_R2.H2 := by
  intro h1 h2 M _ _ _ _ _ L hpos m
  exact ⟨h1 M L hpos m, h2 M L hpos m⟩

end OMA.R_wp_fujita_conjecture_R2_H2_R1
