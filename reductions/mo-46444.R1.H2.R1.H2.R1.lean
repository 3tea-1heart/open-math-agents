import OMAReductions.R_mo_46444_R1_H2_R1

/-!
Split H2 at n = 301.
-/

namespace OMA.R_mo_46444_R1_H2_R1_H2_R1

open OMA.S_mo_46444

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → (∃ (G : Type) (_ : Group G), Nat.card G = n ∧ ∃ x y : G, x*y ≠ y*x) →
    ¬ HasGnu n n

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → (∃ (G : Type) (_ : Group G), Nat.card G = n ∧ ∃ x y : G, x*y ≠ y*x) →
    ¬ HasGnu n n

theorem main : H1 → H2 → OMA.R_mo_46444_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 301
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_46444_R1_H2_R1_H2_R1
