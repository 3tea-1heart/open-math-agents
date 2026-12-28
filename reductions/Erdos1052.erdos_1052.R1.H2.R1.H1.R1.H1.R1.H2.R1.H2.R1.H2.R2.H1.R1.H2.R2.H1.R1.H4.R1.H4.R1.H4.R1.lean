import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2_H1_R1_H4_R1_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R2.H1.R1.H4.R1.H4.R1.H4.R1
-- of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R2.H1.R1.H4.R1.H4.R1.H4
-- Credit: @masonhargrave (parent reduction style), @aroth01 (window search method)
--
-- Split H1.R1.H4.R1.H4.R1.H4 (not 6007, 6143 | n, 35311 | n; 87,588 search nodes) into
-- four balanced disjoint subcases by divisibility by 131071, 70621, and 97927:
-- H1 (not 131071): 20,112 nodes; H2 (131071, not 70621, not 97927): 52,211 nodes;
-- H3 (131071, 70621): 38,324 nodes; H4 (131071, not 70621, 97927): 40,952 nodes.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2_H1_R1_H4_R1_H4_R1_H4_R1

-- H1: 131071 does not divide n (20,112 search nodes).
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
    ¬ 6007 ∣ n → 6143 ∣ n → 35311 ∣ n →
    ¬ 131071 ∣ n →
    padicValNat 2 n ≤ A

-- H2: 131071 divides n, while neither 70621 nor 97927 divides n (52,211 search nodes).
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
    ¬ 6007 ∣ n → 6143 ∣ n → 35311 ∣ n →
    131071 ∣ n → ¬ 70621 ∣ n → ¬ 97927 ∣ n →
    padicValNat 2 n ≤ A

-- H3: 131071 and 70621 divide n (38,324 search nodes).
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
    ¬ 6007 ∣ n → 6143 ∣ n → 35311 ∣ n →
    131071 ∣ n → 70621 ∣ n →
    padicValNat 2 n ≤ A

-- H4: 131071 and 97927 divide n, while 70621 does not divide n (40,952 search nodes).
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
    131071 ∣ n → ¬ 70621 ∣ n → 97927 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2_H1_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h1
  obtain ⟨B, hB⟩ := h2
  obtain ⟨C, hC⟩ := h3
  obtain ⟨D, hD⟩ := h4
  refine ⟨max (max A B) (max C D), ?_⟩
  intro n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71 h127 h191 h383 h563 h751 h1531 h6121 h6007 h6143 h35311
  classical
  by_cases c131071 : 131071 ∣ n
  · by_cases c70621 : 70621 ∣ n
    · exact (hC n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71 h127
        h191 h383 h563 h751 h1531 h6121 h6007 h6143 h35311 c131071 c70621).trans ((Nat.le_max_left C D).trans (Nat.le_max_right _ _))
    · by_cases c97927 : 97927 ∣ n
      · exact (hD n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71 h127
          h191 h383 h563 h751 h1531 h6121 h6007 h6143 h35311 c131071 c70621 c97927).trans ((Nat.le_max_right C D).trans (Nat.le_max_right _ _))
      · exact (hB n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71 h127
          h191 h383 h563 h751 h1531 h6121 h6007 h6143 h35311 c131071 c70621 c97927).trans ((Nat.le_max_right A B).trans (Nat.le_max_left _ _))
  · exact (hA n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71 h127
      h191 h383 h563 h751 h1531 h6121 h6007 h6143 h35311 c131071).trans ((Nat.le_max_left A B).trans (Nat.le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2_H1_R1_H4_R1_H4_R1_H4_R1
