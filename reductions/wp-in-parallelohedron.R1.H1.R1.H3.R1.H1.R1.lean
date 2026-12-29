import OMAReductions.R_wp_in_parallelohedron_R1_H1_R1_H3_R1

/-!
Split H1 at d = 304.
-/

namespace OMA.R_wp_in_parallelohedron_R1_H1_R1_H3_R1_H1_R1

open Set OMA.S_wp_in_parallelohedron
open scoped RealInnerProductSpace

def H1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → d ≤ 304 → d ≤ 5 → ∀ P : Set (EuclideanSpace ℝ (Fin d)), IsParallelohedron P →
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P →
    ¬ (∃ A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
      P = A '' {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| ≤ 1}) →
    ∃ (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d))
      (F : Finset (EuclideanSpace ℝ (Fin d)))
      (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (e : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      (
      (∀ x, ∃ t ∈ lattice b, x - t ∈ P) ∧
      (∀ t ∈ lattice b, t ≠ 0 → Disjoint ((fun x => t + x) '' interior P) (interior P)) ∧
      (∀ x, x ∈ P ↔ ∀ v ∈ F, 2 * ⟪n v, x - c⟫ ≤ 1) ∧
      (∀ x, c + x ∈ P ↔ c - x ∈ P) ∧
      ∀ v ∈ F, v ∈ lattice b ∧ ⟪n v, v⟫ = 1 ∧
        (∀ u ∈ F, u ≠ v → ⟪n u, v⟫ < 1) ∧
        ∀ x ∈ P, 2 * ⟪n v, x - c⟫ = 1 → x - v ∈ P) ∧ ∀ i, e i ∈ F

def H2 : Prop :=
  ∀ d : ℕ, 304 < d → d ≤ 5 → ∀ P : Set (EuclideanSpace ℝ (Fin d)), IsParallelohedron P →
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P →
    ¬ (∃ A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
      P = A '' {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| ≤ 1}) →
    ∃ (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d))
      (F : Finset (EuclideanSpace ℝ (Fin d)))
      (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (e : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      (
      (∀ x, ∃ t ∈ lattice b, x - t ∈ P) ∧
      (∀ t ∈ lattice b, t ≠ 0 → Disjoint ((fun x => t + x) '' interior P) (interior P)) ∧
      (∀ x, x ∈ P ↔ ∀ v ∈ F, 2 * ⟪n v, x - c⟫ ≤ 1) ∧
      (∀ x, c + x ∈ P ↔ c - x ∈ P) ∧
      ∀ v ∈ F, v ∈ lattice b ∧ ⟪n v, v⟫ = 1 ∧
        (∀ u ∈ F, u ≠ v → ⟪n u, v⟫ < 1) ∧
        ∀ x ∈ P, 2 * ⟪n v, x - c⟫ = 1 → x - v ∈ P) ∧ ∀ i, e i ∈ F

theorem main : H1 → H2 → OMA.R_wp_in_parallelohedron_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 d hn
  by_cases h : d ≤ 304
  · exact h1 d hn h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_wp_in_parallelohedron_R1_H1_R1_H3_R1_H1_R1
