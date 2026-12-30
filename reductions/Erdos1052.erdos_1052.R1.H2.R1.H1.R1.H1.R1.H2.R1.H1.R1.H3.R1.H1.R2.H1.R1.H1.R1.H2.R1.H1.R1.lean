import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H1_R1_H2_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ (a C : ℕ), a ≤ 300 → ∀ (R : Finset ℕ), 262 ≤ a →
    ((∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
      Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ) ∧ 5 ∈ R ∧
      C * 257 = 2^a + 1 ∧
      C * 2^18 * (∏ q ∈ R, (q+1)) = 2^(a+1) * 3^6 * (∏ q ∈ R, q) ∧
      (∑ q ∈ R, (q+1).factorization 3) ≤ 6) →
    19 ∈ R.erase 5 → (∀ r ∈ R.erase 5, 19 ≤ r) → 23 ∉ R → 31 ∈ R →
    R.filter (fun q => q ≤ 6143) = ([5,19,31,37,47,61,73,127,383,487,751,6143] : List ℕ).toFinset ∨
    R.filter (fun q => q ≤ 1531) = ([5,19,31,37,47,61,73,127,383,751,1523,1531] : List ℕ).toFinset

def H2 : Prop :=
  ∀ (a C : ℕ), 300 < a → ∀ (R : Finset ℕ), 262 ≤ a →
    ((∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
      Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ) ∧ 5 ∈ R ∧
      C * 257 = 2^a + 1 ∧
      C * 2^18 * (∏ q ∈ R, (q+1)) = 2^(a+1) * 3^6 * (∏ q ∈ R, q) ∧
      (∑ q ∈ R, (q+1).factorization 3) ≤ 6) →
    19 ∈ R.erase 5 → (∀ r ∈ R.erase 5, 19 ≤ r) → 23 ∉ R → 31 ∈ R →
    R.filter (fun q => q ≤ 6143) = ([5,19,31,37,47,61,73,127,383,487,751,6143] : List ℕ).toFinset ∨
    R.filter (fun q => q ≤ 1531) = ([5,19,31,37,47,61,73,127,383,751,1523,1531] : List ℕ).toFinset

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 a C
  by_cases h : a ≤ 300
  · exact h1 a C h
  · exact h2 a C (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1
