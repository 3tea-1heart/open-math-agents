import OMAReductions.R_oeis_a002048_R1

/-!
Split H1 on 0 ∈ S.
-/

namespace OMA.R_oeis_a002048_R1_H1_R1

open OMA.S_oeis_a002048 Filter Topology Real Classical

def H1 : Prop :=
  ∀ S : Set ℕ, 0 ∈ S → (∀ m : ℕ, m ∈ S ↔ 1 ≤ m ∧ ¬ ∃ x ∈ S, ∃ y ∈ S, x < y ∧ y < m ∧
        ∑ z ∈ (Finset.Icc x y).filter (· ∈ S), z = m) →
    ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      1 - 1 / ((k : ℝ) + 1) ≤
        (n : ℝ) * log n / ((Nat.nth (· ∈ S) (n - 1) : ℝ) * log (log n))

def H2 : Prop :=
  ∀ S : Set ℕ, 0 ∉ S → (∀ m : ℕ, m ∈ S ↔ 1 ≤ m ∧ ¬ ∃ x ∈ S, ∃ y ∈ S, x < y ∧ y < m ∧
        ∑ z ∈ (Finset.Icc x y).filter (· ∈ S), z = m) →
    ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      1 - 1 / ((k : ℝ) + 1) ≤
        (n : ℝ) * log n / ((Nat.nth (· ∈ S) (n - 1) : ℝ) * log (log n))

theorem main : H1 → H2 → OMA.R_oeis_a002048_R1.H1 := by
  intro h1 h2 S
  by_cases h : 0 ∈ S
  · exact h1 S h
  · exact h2 S h

end OMA.R_oeis_a002048_R1_H1_R1
