import OMAReductions.R_mo_302465_R1_H2_R1_H2_R1

/-!
Split H2 by k ≤ 10 vs 10 < k.
-/

namespace OMA.R_mo_302465_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (k b : Nat), k ≤ 10 → ¬ (k = 0 ∧ b ≤ 16) →
    ∃ w u v : Int, (w % 16 = 7 ∨ w % 16 = 9) ∧
      ((4 ^ (2 * k + 4) * (8 * b + 7) + 1 : Nat) : Int) - 16 = w ^ 2 + 16 * (u ^ 2 + v ^ 2)

def H2 : Prop :=
  ∀ (k b : Nat), 10 < k → ¬ (k = 0 ∧ b ≤ 16) →
    ∃ w u v : Int, (w % 16 = 7 ∨ w % 16 = 9) ∧
      ((4 ^ (2 * k + 4) * (8 * b + 7) + 1 : Nat) : Int) - 16 = w ^ 2 + 16 * (u ^ 2 + v ^ 2)

theorem main : H1 → H2 → OMA.R_mo_302465_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k b
  by_cases h : k ≤ 10
  · exact h1 k b h
  · exact h2 k b (Nat.lt_of_not_ge h)

end OMA.R_mo_302465_R1_H2_R1_H2_R1_H2_R1
