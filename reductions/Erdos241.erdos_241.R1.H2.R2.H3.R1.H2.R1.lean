import OMAReductions.R_Erdos241_erdos_241_R1_H2_R2_H3_R1

/-!
Refine H2 at k = 10.
-/

namespace OMA.R_Erdos241_erdos_241_R1_H2_R2_H3_R1_H2_R1

open Finset Filter

def H1 : Prop :=
  ∀ k q : ℕ, 0 < k → k ≤ 10 → 0 < q →
    (∀ B : Finset ℕ, B ⊆ Icc 1 (k^3) → B.card = k → (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ B) → (∀ x ∈ v, x ∈ B) → u.sum = v.sum → u = v) →
      ∀ j : ℕ, j ≤ q → q * (B.filter fun a => q * a ≤ j * k^3).card ≤ (j+1) * k) →
    ∀ (A : Finset ℕ) (N : ℕ), N ≤ k^3 → A ⊆ Icc 1 N → A.card = k →
      (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v) → (∀ a b : ℕ, a ≤ b → b ≤ N →
      q * k^2 * (A.filter fun x => a < x ∧ x ≤ b).card ≤ q * (b - a) + 4 * k^3)

def H2 : Prop :=
  ∀ k q : ℕ, 10 < k → 0 < q →
    (∀ B : Finset ℕ, B ⊆ Icc 1 (k^3) → B.card = k → (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ B) → (∀ x ∈ v, x ∈ B) → u.sum = v.sum → u = v) →
      ∀ j : ℕ, j ≤ q → q * (B.filter fun a => q * a ≤ j * k^3).card ≤ (j+1) * k) →
    ∀ (A : Finset ℕ) (N : ℕ), N ≤ k^3 → A ⊆ Icc 1 N → A.card = k →
      (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v) → (∀ a b : ℕ, a ≤ b → b ≤ N →
      q * k^2 * (A.filter fun x => a < x ∧ x ≤ b).card ≤ q * (b - a) + 4 * k^3)

theorem main : H1 → H2 → OMA.R_Erdos241_erdos_241_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2 k q hlo
  by_cases h : k ≤ 10
  · exact h1 k q hlo h
  · exact h2 k q (Nat.lt_of_not_ge h)

end OMA.R_Erdos241_erdos_241_R1_H2_R2_H3_R1_H2_R1
