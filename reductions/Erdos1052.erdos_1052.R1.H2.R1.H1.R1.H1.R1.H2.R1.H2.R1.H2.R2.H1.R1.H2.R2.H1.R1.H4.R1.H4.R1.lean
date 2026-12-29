import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2_H1_R1_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R2.H1.R1.H4.R1.H4.R1
-- of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R2.H1.R1.H4.R1.H4
-- Credit: @masonhargrave (parent reduction style), @aroth01 (window search method)
--
-- Split the remaining H1.R1.H4.R1.H4 branch (751 | n, 1531 | n, 6121 | n, which forces 3061 | n
-- since 6121 + 1 = 2 * 3061; 147,048 search nodes) into four disjoint cases by divisibility
-- by 6007, 6143, and 35311:
-- H1 (6007 | n): 50,937 nodes; H2 (not 6007, not 6143): 11,283 nodes;
-- H3 (not 6007, 6143, not 35311): 32,272 nodes; H4 (not 6007, 6143, 35311): final leaf.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2_H1_R1_H4_R1_H4_R1

-- H1: 6007 divides n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    23 ∣ n → ¬ 31 ∣ n →
    47 ∣ n → ¬ 53 ∣ n → ¬ 71 ∣ n → ¬ 127 ∣ n →
    ¬ 191 ∣ n → 383 ∣ n → ¬ 563 ∣ n →
    751 ∣ n → 1531 ∣ n → 6121 ∣ n →
    6007 ∣ n →
    padicValNat 2 n ≤ A

-- H2: neither 6007 nor 6143 divides n.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    23 ∣ n → ¬ 31 ∣ n →
    47 ∣ n → ¬ 53 ∣ n → ¬ 71 ∣ n → ¬ 127 ∣ n →
    ¬ 191 ∣ n → 383 ∣ n → ¬ 563 ∣ n →
    751 ∣ n → 1531 ∣ n → 6121 ∣ n →
    ¬ 6007 ∣ n → ¬ 6143 ∣ n →
    padicValNat 2 n ≤ A

-- H3: 6143 divides n, while neither 6007 nor 35311 divides n.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    23 ∣ n → ¬ 31 ∣ n →
    47 ∣ n → ¬ 53 ∣ n → ¬ 71 ∣ n → ¬ 127 ∣ n →
    ¬ 191 ∣ n → 383 ∣ n → ¬ 563 ∣ n →
    751 ∣ n → 1531 ∣ n → 6121 ∣ n →
    ¬ 6007 ∣ n → 6143 ∣ n → ¬ 35311 ∣ n →
    padicValNat 2 n ≤ A

-- H4: 6143 and 35311 divide n, while 6007 does not divide n.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    23 ∣ n → ¬ 31 ∣ n →
    47 ∣ n → ¬ 53 ∣ n → ¬ 71 ∣ n → ¬ 127 ∣ n →
    ¬ 191 ∣ n → 383 ∣ n → ¬ 563 ∣ n →
    751 ∣ n → 1531 ∣ n → 6121 ∣ n →
    ¬ 6007 ∣ n → 6143 ∣ n → 35311 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2_H1_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h1
  obtain ⟨B, hB⟩ := h2
  obtain ⟨C, hC⟩ := h3
  obtain ⟨D, hD⟩ := h4
  refine ⟨max (max A B) (max C D), ?_⟩
  intro n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71 h127 h191 h383 h563 h751 h1531 h6121
  classical
  by_cases c6007 : 6007 ∣ n
  · exact (hA n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71 h127
      h191 h383 h563 h751 h1531 h6121 c6007).trans ((Nat.le_max_left A B).trans (Nat.le_max_left _ _))
  · by_cases c6143 : 6143 ∣ n
    · by_cases c35311 : 35311 ∣ n
      · exact (hD n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71 h127
          h191 h383 h563 h751 h1531 h6121 c6007 c6143 c35311).trans ((Nat.le_max_right C D).trans (Nat.le_max_right _ _))
      · exact (hC n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71 h127
          h191 h383 h563 h751 h1531 h6121 c6007 c6143 c35311).trans ((Nat.le_max_left C D).trans (Nat.le_max_right _ _))
    · exact (hB n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71 h127
        h191 h383 h563 h751 h1531 h6121 c6007 c6143).trans ((Nat.le_max_right A B).trans (Nat.le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2_H1_R1_H4_R1_H4_R1
