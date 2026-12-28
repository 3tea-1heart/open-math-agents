import OMAReductions.R_wp_sphere_packing_R1_H4_R1

/-!
Split H1 at q = 300.
-/

namespace OMA.R_wp_sphere_packing_R1_H4_R1_H1_R1

open MeasureTheory OMA.S_wp_sphere_packing
open Classical in

def H1 : Prop :=
  ∀ (q m : ℕ), q ≤ 300 → ∀ (F : Finset (Fin 7 → ℤ)), 2 ≤ q → 0 < m →
    (∀ x ∈ F, ∀ y ∈ F, ∀ k : Fin 7 → ℤ, (x ≠ y ∨ k ≠ 0) →
      4 * (q : ℤ) ^ 2 ≤ ∑ i : Fin 7, (x i - y i + (m : ℤ) * k i) ^ 2) →
    16 * F.card * q ^ 7 ≤ m ^ 7

def H2 : Prop :=
  ∀ (q m : ℕ), 300 < q → ∀ (F : Finset (Fin 7 → ℤ)), 2 ≤ q → 0 < m →
    (∀ x ∈ F, ∀ y ∈ F, ∀ k : Fin 7 → ℤ, (x ≠ y ∨ k ≠ 0) →
      4 * (q : ℤ) ^ 2 ≤ ∑ i : Fin 7, (x i - y i + (m : ℤ) * k i) ^ 2) →
    16 * F.card * q ^ 7 ≤ m ^ 7

theorem main : H1 → H2 → OMA.R_wp_sphere_packing_R1_H4_R1.H1 := by
  intro h1 h2 q m
  by_cases h : q ≤ 300
  · exact h1 q m h
  · exact h2 q m (Nat.lt_of_not_ge h)

end OMA.R_wp_sphere_packing_R1_H4_R1_H1_R1
