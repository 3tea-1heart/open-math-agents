import OMAReductions.R_arxiv_2303_02832_R2_H1_R1

/-!
Refine H2 at j = 600.
-/

namespace OMA.R_arxiv_2303_02832_R2_H1_R1_H2_R1

open OMA.S_arxiv_2303_02832
open scoped BigOperators
open OMA.S_arxiv_2303_02832

def H1 : Prop :=
  ∀ j n : ℕ, 300 < j → j ≤ 600 → 2 ≤ j → 2 ≤ n →
    (fun r : ℝ => Real.exp (r - 1))^[j-1] 2 < (h 1 n : ℝ) →
      h j n ≠ 2

def H2 : Prop :=
  ∀ j n : ℕ, 600 < j → 2 ≤ j → 2 ≤ n →
    (fun r : ℝ => Real.exp (r - 1))^[j-1] 2 < (h 1 n : ℝ) →
      h j n ≠ 2

theorem main : H1 → H2 → OMA.R_arxiv_2303_02832_R2_H1_R1.H2 := by
  intro h1 h2 j n hlo
  by_cases h : j ≤ 600
  · exact h1 j n hlo h
  · exact h2 j n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2303_02832_R2_H1_R1_H2_R1
