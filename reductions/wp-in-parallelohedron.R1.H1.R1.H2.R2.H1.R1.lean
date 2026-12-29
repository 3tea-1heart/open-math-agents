import OMAReductions.R_wp_in_parallelohedron_R1_H1_R1_H2_R2

/-!
Split H1 at d = 302.
-/

namespace OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R2_H1_R1

open Set Module OMA.S_wp_in_parallelohedron
open scoped RealInnerProductSpace

def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 302 → d ≤ 3 → ∀ P : Set (EuclideanSpace ℝ (Fin d)), IsParallelohedron P →
    ∃ (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)),
      c ∈ interior P ∧ (∀ x, c+x ∈ P ↔ c-x ∈ P) ∧
      (∀ x, ∃ t ∈ lattice b, x - t ∈ P) ∧
      (∀ t ∈ lattice b, t ≠ 0 → Disjoint ((fun x => t + x) '' interior P) (interior P)) ∧
      ∀ t ∈ lattice b, t ≠ 0 → IsExposed ℝ P {y ∈ P | y-t ∈ P}

def H2 : Prop :=
  ∀ d : ℕ, 302 < d → d ≤ 3 → ∀ P : Set (EuclideanSpace ℝ (Fin d)), IsParallelohedron P →
    ∃ (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)),
      c ∈ interior P ∧ (∀ x, c+x ∈ P ↔ c-x ∈ P) ∧
      (∀ x, ∃ t ∈ lattice b, x - t ∈ P) ∧
      (∀ t ∈ lattice b, t ≠ 0 → Disjoint ((fun x => t + x) '' interior P) (interior P)) ∧
      ∀ t ∈ lattice b, t ≠ 0 → IsExposed ℝ P {y ∈ P | y-t ∈ P}

theorem main : H1 → H2 → OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R2.H1 := by
  intro h1 h2 d hn
  by_cases h : d ≤ 302
  · exact h1 d hn h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R2_H1_R1
