import OMAReductions.R_oeis_a399898_R3

/-!
Split H2 at g 0 0 = 300.
-/

namespace OMA.R_oeis_a399898_R3_H2_R1

open OMA.S_oeis_a399898 Finset Filter
open scoped Topology Classical

def H1 : Prop :=
  ∀ g : ℕ → ℕ → ℕ, g 0 0 ≤ 300 → IsConstruction g →
    (∀ B : ℕ, ∃ i : ℕ, B ≤ i ∧ 1 ≤ i ∧
      (∀ r < i, ∀ c : ℕ, 0 < c → sumPrefix g r c ≠ g i 0 + 2)) →
    ∀ B : ℕ, ∃ i : ℕ, B ≤ i ∧ 1 ≤ i ∧
      (∀ r < i, ∀ c : ℕ, 0 < c → sumPrefix g r c ≠ g i 0 + 2) ∧
      (∃ r < i, ∃ c : ℕ, 0 < c ∧ sumPrefix g r c = g i 0 + 3)

def H2 : Prop :=
  ∀ g : ℕ → ℕ → ℕ, 300 < g 0 0 → IsConstruction g →
    (∀ B : ℕ, ∃ i : ℕ, B ≤ i ∧ 1 ≤ i ∧
      (∀ r < i, ∀ c : ℕ, 0 < c → sumPrefix g r c ≠ g i 0 + 2)) →
    ∀ B : ℕ, ∃ i : ℕ, B ≤ i ∧ 1 ≤ i ∧
      (∀ r < i, ∀ c : ℕ, 0 < c → sumPrefix g r c ≠ g i 0 + 2) ∧
      (∃ r < i, ∃ c : ℕ, 0 < c ∧ sumPrefix g r c = g i 0 + 3)

theorem main : H1 → H2 → OMA.R_oeis_a399898_R3.H2 := by
  intro h1 h2 g
  by_cases h : g 0 0 ≤ 300
  · exact h1 g h
  · exact h2 g (Nat.lt_of_not_ge h)

end OMA.R_oeis_a399898_R3_H2_R1
