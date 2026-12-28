import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2
-- Credit: @masonhargrave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1.lean
-- Split the 31 | n, 53 | n, not 23, not 47 step into 4 disjoint cases on 61, 71, 127.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Case 61 ∣ n.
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
    ¬ 47 ∣ n → 53 ∣ n →
    61 ∣ n →
    padicValNat 2 n ≤ A

-- Case ¬ 61 ∣ n and 71 ∣ n.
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
    ¬ 47 ∣ n → 53 ∣ n →
    ¬ 61 ∣ n → 71 ∣ n →
    padicValNat 2 n ≤ A

-- Case ¬ 61 ∣ n, ¬ 71 ∣ n, and ¬ 127 ∣ n.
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
    ¬ 47 ∣ n → 53 ∣ n →
    ¬ 61 ∣ n → ¬ 71 ∣ n → ¬ 127 ∣ n →
    padicValNat 2 n ≤ A

-- Case ¬ 61 ∣ n, ¬ 71 ∣ n, and 127 ∣ n.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    31 ∣ n → ¬ 23 ∣ n →
    ¬ 47 ∣ n → 53 ∣ n →
    ¬ 61 ∣ n → ¬ 71 ∣ n → 127 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), ?_⟩
  intro n hU hSq h3f hmod h262 hSieve hBase h31 h23 h47 h53
  by_cases h61 : 61 ∣ n
  · exact (h1 n hU hSq h3f hmod h262 hSieve hBase h31 h23 h47 h53 h61).trans ((le_max_left A1 A2).trans (le_max_left _ _))
  · by_cases h71 : 71 ∣ n
    · exact (h2 n hU hSq h3f hmod h262 hSieve hBase h31 h23 h47 h53 h61 h71).trans ((le_max_right A1 A2).trans (le_max_left _ _))
    · by_cases h127 : 127 ∣ n
      · exact (h4 n hU hSq h3f hmod h262 hSieve hBase h31 h23 h47 h53 h61 h71 h127).trans ((le_max_right A3 A4).trans (le_max_right _ _))
      · exact (h3 n hU hSq h3f hmod h262 hSieve hBase h31 h23 h47 h53 h61 h71 h127).trans ((le_max_left A3 A4).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
