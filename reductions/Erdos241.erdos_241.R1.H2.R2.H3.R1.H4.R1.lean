import OMAReductions.R_Erdos241_erdos_241_R1_H2_R2_H3_R1

/-!
Refine H4 at q = 10.
-/

namespace OMA.R_Erdos241_erdos_241_R1_H2_R2_H3_R1_H4_R1

open Finset Filter

def H1 : Prop :=
  ∀ q : ℕ, 0 < q → q ≤ 10 → ∀ᶠ k : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Icc 1 (k^3) → A.card = k → (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v) → (∀ x ∈ A, ∀ y : ℕ, 1 ≤ y → y < x → y ∉ A →
        ¬ (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
          (∀ z ∈ u, z ∈ insert y (A.erase x)) → (∀ z ∈ v, z ∈ insert y (A.erase x)) →
          u.sum = v.sum → u = v)) →
    ∀ j : ℕ, j ≤ q → q * (A.filter fun a => q * a ≤ j * k^3).card ≤ (j+1) * k

set_option maxHeartbeats 500000 in

def H2 : Prop :=
  ∀ q : ℕ, 10 < q → ∀ᶠ k : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Icc 1 (k^3) → A.card = k → (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v) → (∀ x ∈ A, ∀ y : ℕ, 1 ≤ y → y < x → y ∉ A →
        ¬ (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
          (∀ z ∈ u, z ∈ insert y (A.erase x)) → (∀ z ∈ v, z ∈ insert y (A.erase x)) →
          u.sum = v.sum → u = v)) →
    ∀ j : ℕ, j ≤ q → q * (A.filter fun a => q * a ≤ j * k^3).card ≤ (j+1) * k

set_option maxHeartbeats 500000 in

theorem main : H1 → H2 → OMA.R_Erdos241_erdos_241_R1_H2_R2_H3_R1.H4 := by
  intro h1 h2 q hlo
  by_cases h : q ≤ 10
  · exact h1 q hlo h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_Erdos241_erdos_241_R1_H2_R2_H3_R1_H4_R1
