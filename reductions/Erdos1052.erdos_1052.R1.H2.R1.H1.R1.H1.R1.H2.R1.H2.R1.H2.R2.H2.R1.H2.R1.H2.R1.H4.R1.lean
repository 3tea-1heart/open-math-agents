import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H4
-- Credit: @masonhargrave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.lean
-- Split 31 | n, 53 | n, 127 | n, not 23, 47, 61, 71 into 3 disjoint cases on 107 and 383.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1

-- Case 107 ∣ n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    31 ∣ n → ¬ 23 ∣ n →
    ¬ 47 ∣ n → 53 ∣ n → ¬ 61 ∣ n → ¬ 71 ∣ n → 127 ∣ n →
    107 ∣ n →
    padicValNat 2 n ≤ A

-- Case ¬ 107 ∣ n and ¬ 383 ∣ n.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    31 ∣ n → ¬ 23 ∣ n →
    ¬ 47 ∣ n → 53 ∣ n → ¬ 61 ∣ n → ¬ 71 ∣ n → 127 ∣ n →
    ¬ 107 ∣ n → ¬ 383 ∣ n →
    padicValNat 2 n ≤ A

-- Case ¬ 107 ∣ n and 383 ∣ n.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    31 ∣ n → ¬ 23 ∣ n →
    ¬ 47 ∣ n → 53 ∣ n → ¬ 61 ∣ n → ¬ 71 ∣ n → 127 ∣ n →
    ¬ 107 ∣ n → 383 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H4 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max (max A1 A2) A3, ?_⟩
  intro n hU hSq h3f hmod h262 hSieve hBase h31 h23 h47 h53 h61 h71 h127
  by_cases h107 : 107 ∣ n
  · exact (h1 n hU hSq h3f hmod h262 hSieve hBase h31 h23 h47 h53 h61 h71 h127 h107).trans ((le_max_left A1 A2).trans (le_max_left _ _))
  · by_cases h383 : 383 ∣ n
    · exact (h3 n hU hSq h3f hmod h262 hSieve hBase h31 h23 h47 h53 h61 h71 h127 h107 h383).trans (le_max_right _ _)
    · exact (h2 n hU hSq h3f hmod h262 hSieve hBase h31 h23 h47 h53 h61 h71 h127 h107 h383).trans ((le_max_right A1 A2).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1
