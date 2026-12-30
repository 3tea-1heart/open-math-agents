import OMAReductions.R_Margulis_conjecture_1_1_R1_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_Margulis_conjecture_1_1_R1_H1_R1_H1_R1

open Matrix SpecialLinearGroup
open scoped MatrixGroups

def H1 : Prop :=
  ∀ {n : ℕ}, n ≤ 300 → 3 ≤ n →
    ∀ K : Set (SL(n, ℝ) ⧸ Subgroup.map (map (Int.castRingHom ℝ)) ⊤),
      K.Nonempty → IsCompact K →
      (∀ d : diagonalSubgroup (Fin n) ℝ, (∀ i, 0 < d.1.1 i i) → ∀ x ∈ K, d • x ∈ K) →
      (∀ y ∈ K, closure {z | ∃ d : diagonalSubgroup (Fin n) ℝ,
        (∀ i, 0 < d.1.1 i i) ∧ d • y = z} = K) →
      ∃ y ∈ K, ∃ d : diagonalSubgroup (Fin n) ℝ,
        (∀ i, 0 < d.1.1 i i) ∧ d ≠ 1 ∧ d • y = y

def H2 : Prop :=
  ∀ {n : ℕ}, 300 < n → 3 ≤ n →
    ∀ K : Set (SL(n, ℝ) ⧸ Subgroup.map (map (Int.castRingHom ℝ)) ⊤),
      K.Nonempty → IsCompact K →
      (∀ d : diagonalSubgroup (Fin n) ℝ, (∀ i, 0 < d.1.1 i i) → ∀ x ∈ K, d • x ∈ K) →
      (∀ y ∈ K, closure {z | ∃ d : diagonalSubgroup (Fin n) ℝ,
        (∀ i, 0 < d.1.1 i i) ∧ d • y = z} = K) →
      ∃ y ∈ K, ∃ d : diagonalSubgroup (Fin n) ℝ,
        (∀ i, 0 < d.1.1 i i) ∧ d ≠ 1 ∧ d • y = y

theorem main : H1 → H2 → OMA.R_Margulis_conjecture_1_1_R1_H1_R1.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_Margulis_conjecture_1_1_R1_H1_R1_H1_R1
