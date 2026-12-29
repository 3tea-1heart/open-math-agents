import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R2.H1.R1.H4.R1
-- of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R2.H1.R1.H4
-- Credit: @masonhargrave (parent reduction style), @aroth01 (window search method)
--
-- Split the H1.R1.H4 branch (47 | n, not 53, not 71, not 127, not 191, 383 | n, not 563;
-- 208,135 search nodes) into four disjoint cases by divisibility by 751, 1531, and 6121.
-- H1 (not 751): 15,395 nodes; H2 (751, not 1531): 16,458 nodes;
-- H3 (751, 1531, not 6121): 54,447 nodes; H4 (751, 1531, 6121): remaining deep subtree.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2_H1_R1_H4_R1

-- H1: 751 does not divide n (15,395 search nodes).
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
    ¬ 751 ∣ n →
    padicValNat 2 n ≤ A

-- H2: 751 divides n and 1531 does not divide n (16,458 search nodes).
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
    751 ∣ n → ¬ 1531 ∣ n →
    padicValNat 2 n ≤ A

-- H3: 751 and 1531 divide n and 6121 does not divide n (54,447 search nodes).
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
    751 ∣ n → 1531 ∣ n → ¬ 6121 ∣ n →
    padicValNat 2 n ≤ A

-- H4: 751, 1531, and 6121 all divide n.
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
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2_H1_R1.H4 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h1
  obtain ⟨B, hB⟩ := h2
  obtain ⟨C, hC⟩ := h3
  obtain ⟨D, hD⟩ := h4
  refine ⟨max (max A B) (max C D), ?_⟩
  intro n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71 h127 h191 h383 h563
  classical
  by_cases c751 : 751 ∣ n
  · by_cases c1531 : 1531 ∣ n
    · by_cases c6121 : 6121 ∣ n
      · exact (hD n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71 h127
          h191 h383 h563 c751 c1531 c6121).trans ((Nat.le_max_right C D).trans (Nat.le_max_right _ _))
      · exact (hC n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71 h127
          h191 h383 h563 c751 c1531 c6121).trans ((Nat.le_max_left C D).trans (Nat.le_max_right _ _))
    · exact (hB n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71 h127
        h191 h383 h563 c751 c1531).trans ((Nat.le_max_right A B).trans (Nat.le_max_left _ _))
  · exact (hA n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71 h127
      h191 h383 h563 c751).trans ((Nat.le_max_left A B).trans (Nat.le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2_H1_R1_H4_R1
