import OMAReductions.R_OeisA231577_conjecture_R1_H2_R1_H2_R1

/-!
Split H3 at n = 28348.
-/

namespace OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ n ∈ ([25291, 28348, 38891, 48568, 61943] : List ℕ), n ≤ 28348 → 0 < OeisA231577.a n

def H2 : Prop :=
  ∀ n ∈ ([25291, 28348, 38891, 48568, 61943] : List ℕ), 28348 < n → 0 < OeisA231577.a n

theorem main : H1 → H2 → OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 n hmem
  by_cases h : n ≤ 28348
  · exact h1 n hmem h
  · exact h2 n hmem (Nat.lt_of_not_ge h)

end OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1_H3_R1
