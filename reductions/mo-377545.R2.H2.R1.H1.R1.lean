import OMAReductions.R_mo_377545_R2_H2_R1

/-!
Split H1 at n = 302.
-/

namespace OMA.R_mo_377545_R2_H2_R1_H1_R1

open OMA.S_mo_377545
open scoped unitInterval

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → ∃ x : Sphere n, Infinite (HomotopyGroup.Pi n (Sphere n) x)

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → ∃ x : Sphere n, Infinite (HomotopyGroup.Pi n (Sphere n) x)

theorem main : H1 → H2 → OMA.R_mo_377545_R2_H2_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 302
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_377545_R2_H2_R1_H1_R1
