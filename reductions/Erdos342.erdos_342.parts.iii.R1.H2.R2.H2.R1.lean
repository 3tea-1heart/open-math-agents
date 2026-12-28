import OMAReductions.R_Erdos342_erdos_342_parts_iii_R1_H2_R2

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R2_H2_R1

open Filter Finset SimpleGraph TripartiteFromTriangles
open scoped Classical

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → Erdos342.IsUlamSequence a → ∀ l r : ℕ → ℕ,
    (∀ k, 2 ≤ k → l k < r k ∧ r k < k ∧ a k = a (l k) + a (r k)) →
    ∀ M : ℕ, ∃ K : ℕ, ∀ᶠ n : ℕ in atTop,
      M * ((Icc 2 n).filter fun k => ∃ i ∈ ({l k,r k} : Finset ℕ), K ≤ i ∧
        K < ((Icc 2 n).filter fun j => i ∈ ({l j,r j} : Finset ℕ)).card).card ≤ a n

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → Erdos342.IsUlamSequence a → ∀ l r : ℕ → ℕ,
    (∀ k, 2 ≤ k → l k < r k ∧ r k < k ∧ a k = a (l k) + a (r k)) →
    ∀ M : ℕ, ∃ K : ℕ, ∀ᶠ n : ℕ in atTop,
      M * ((Icc 2 n).filter fun k => ∃ i ∈ ({l k,r k} : Finset ℕ), K ≤ i ∧
        K < ((Icc 2 n).filter fun j => i ∈ ({l j,r j} : Finset ℕ)).card).card ≤ a n

theorem main : H1 → H2 → OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R2.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R2_H2_R1
