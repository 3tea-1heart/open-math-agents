import OMAReductions.R_OeisA229969_conjecture_3b_R2_H1_R1_H1_R1

/-!
Bisect H1 band (3, 303] at n = 153.
-/

namespace OMA.R_OeisA229969_conjecture_3b_R2_H1_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 153 → 3 ∣ n →
    ∃ x y z : ℕ, x ∈ ({1,2,3} : Finset ℕ) ∧ 0 < y ∧ y ≤ z ∧ x+y+z = n ∧
      (2*y+1).Prime ∧ (2*z+1).Prime ∧ 2*x*y*z+1 < (2*x*y*z+1).minFac ^ 3

def H2 : Prop :=
  ∀ n : ℕ, 153 < n → n ≤ 303 → 3 ∣ n →
    ∃ x y z : ℕ, x ∈ ({1,2,3} : Finset ℕ) ∧ 0 < y ∧ y ≤ z ∧ x+y+z = n ∧
      (2*y+1).Prime ∧ (2*z+1).Prime ∧ 2*x*y*z+1 < (2*x*y*z+1).minFac ^ 3

theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_3b_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 153
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA229969_conjecture_3b_R2_H1_R1_H1_R1_H1_R1
