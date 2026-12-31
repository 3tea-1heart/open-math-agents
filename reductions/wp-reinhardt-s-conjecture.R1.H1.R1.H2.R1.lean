import OMAReductions.R_wp_reinhardt_s_conjecture_R1_H1_R1

/-!
Split H2 by 0 ∈ K vs 0 ∉ K.
-/

namespace OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1_H2_R1

open MeasureTheory OMA.S_wp_reinhardt_s_conjecture

def H1 : Prop :=
  ∀ (K : Set E), 0 ∈ K → IsCompact K →
    Convex ℝ K →
    (interior K).Nonempty →
    (∀ x ∈ K, -x ∈ K) →
    (0 < smoothedOctagonDensity ∧ smoothedOctagonDensity < 1) →
    BddAbove {δ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧ Packs K b₁ b₂ ∧
      δ = (volume K).toReal / covol b₁ b₂} →
    latticePackingDensity K ≤ 1 →
    (∀ T : E ≃L[ℝ] E, latticePackingDensity (T '' K) = latticePackingDensity K) →
    (∃ p ∈ frontier K, ∃ q ∈ frontier K, p ≠ q ∧ segment ℝ p q ⊆ frontier K) →
    ¬ ((∃ T : E ≃L[ℝ] E, K = T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}) ∨
      (∃ T : E ≃L[ℝ] E, K = T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1})) →
    smoothedOctagonDensity ≤ latticePackingDensity K

def H2 : Prop :=
  ∀ (K : Set E), 0 ∉ K → IsCompact K →
    Convex ℝ K →
    (interior K).Nonempty →
    (∀ x ∈ K, -x ∈ K) →
    (0 < smoothedOctagonDensity ∧ smoothedOctagonDensity < 1) →
    BddAbove {δ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧ Packs K b₁ b₂ ∧
      δ = (volume K).toReal / covol b₁ b₂} →
    latticePackingDensity K ≤ 1 →
    (∀ T : E ≃L[ℝ] E, latticePackingDensity (T '' K) = latticePackingDensity K) →
    (∃ p ∈ frontier K, ∃ q ∈ frontier K, p ≠ q ∧ segment ℝ p q ⊆ frontier K) →
    ¬ ((∃ T : E ≃L[ℝ] E, K = T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}) ∨
      (∃ T : E ≃L[ℝ] E, K = T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1})) →
    smoothedOctagonDensity ≤ latticePackingDensity K

theorem main : H1 → H2 → OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 K
  by_cases h : 0 ∈ K
  · exact h1 K h
  · exact h2 K (h)

end OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1_H2_R1
