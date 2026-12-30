import OMAReductions.R_wp_sphere_packing_R2_H2_R1

/-!
Split H4 at Q = 300.
-/

namespace OMA.R_wp_sphere_packing_R2_H2_R1_H4_R1

open MeasureTheory Metric Filter OMA.S_wp_sphere_packing
open scoped Classical

def H1 : Prop :=
  ∀ Q : ℕ, Q ≤ 300 → ∃ q : ℕ, Q ≤ q ∧
    ∀ F U : Finset (Fin 7 → ℤ), F.Nonempty →
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → (2 * (q : ℤ))^2 ≤ ∑ i, (x i - y i)^2) →
    (∀ z, z ∈ U ↔ ∃ x ∈ F, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
    (∀ A : Finset (Fin 7 → ℤ), A ⊂ F → A.Nonempty →
      ∀ V : Finset (Fin 7 → ℤ),
        (∀ z, z ∈ V ↔ ∃ x ∈ A, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
        (U.card - V.card)^2 < 256 * (q^7 * (F.card - A.card))^2) →
    256 * (q^7 * F.card)^2 ≤ U.card^2

def H2 : Prop :=
  ∀ Q : ℕ, 300 < Q → ∃ q : ℕ, Q ≤ q ∧
    ∀ F U : Finset (Fin 7 → ℤ), F.Nonempty →
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → (2 * (q : ℤ))^2 ≤ ∑ i, (x i - y i)^2) →
    (∀ z, z ∈ U ↔ ∃ x ∈ F, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
    (∀ A : Finset (Fin 7 → ℤ), A ⊂ F → A.Nonempty →
      ∀ V : Finset (Fin 7 → ℤ),
        (∀ z, z ∈ V ↔ ∃ x ∈ A, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
        (U.card - V.card)^2 < 256 * (q^7 * (F.card - A.card))^2) →
    256 * (q^7 * F.card)^2 ≤ U.card^2

theorem main : H1 → H2 → OMA.R_wp_sphere_packing_R2_H2_R1.H4 := by
  intro h1 h2 Q
  by_cases h : Q ≤ 300
  · exact h1 Q h
  · exact h2 Q (Nat.lt_of_not_ge h)

end OMA.R_wp_sphere_packing_R2_H2_R1_H4_R1
