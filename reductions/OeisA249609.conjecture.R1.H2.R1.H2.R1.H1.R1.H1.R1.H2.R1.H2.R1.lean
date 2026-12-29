import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 300 → q % 9450 ∈ ([656, 971, 1811, 1916, 2546, 2861, 3701, 4436, 5381, 5696, 6536, 6641, 7271, 7586,
   8426, 9161] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240*q+209)),
      OeisA249609.isEvil ((2 ^ (3240*q+209)).choose k) = true

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → q % 9450 ∈ ([656, 971, 1811, 1916, 2546, 2861, 3701, 4436, 5381, 5696, 6536, 6641, 7271, 7586,
   8426, 9161] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240*q+209)),
      OeisA249609.isEvil ((2 ^ (3240*q+209)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 q
  by_cases h : q ≤ 300
  · exact h1 q h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
