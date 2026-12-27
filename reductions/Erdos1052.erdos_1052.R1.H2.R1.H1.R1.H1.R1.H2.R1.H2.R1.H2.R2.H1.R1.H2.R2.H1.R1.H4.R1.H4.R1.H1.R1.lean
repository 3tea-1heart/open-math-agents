import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2_H1_R1_H4_R1_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R2.H1.R1.H4.R1.H4.R1.H1.R1
-- of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R2.H1.R1.H4.R1.H4.R1.H1
-- Credit: @masonhargrave (parent reduction style), @aroth01 (window search method)
--
-- Split H1.R1.H4.R1.H4.R1.H1 (6007 | n; 67,497 search nodes) into three disjoint subcases
-- by divisibility by 131071 and 35311:
-- H1 (not 131071): 20,275 nodes; H2 (131071, not 35311): 21,291 nodes;
-- H3 (131071, 35311, forcing 2207): 53,507 nodes.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2_H1_R1_H4_R1_H4_R1_H1_R1

-- H1: 131071 does not divide n (20,275 search nodes).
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
    ¬ 131071 ∣ n →
    padicValNat 2 n ≤ A

-- H2: 131071 divides n and 35311 does not divide n (21,291 search nodes).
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
    6007 ∣ n →
    131071 ∣ n → ¬ 35311 ∣ n →
    padicValNat 2 n ≤ A

-- H3: 131071 and 35311 both divide n (53,507 search nodes).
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
    6007 ∣ n →
    131071 ∣ n → 35311 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2_H1_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3
  obtain ⟨A, hA⟩ := h1
  obtain ⟨B, hB⟩ := h2
  obtain ⟨C, hC⟩ := h3
  refine ⟨max A (max B C), ?_⟩
  intro n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71 h127 h191 h383 h563 h751 h1531 h6121 h6007
  classical
  by_cases c131071 : 131071 ∣ n
  · by_cases c35311 : 35311 ∣ n
    · exact (hC n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71 h127
        h191 h383 h563 h751 h1531 h6121 h6007 c131071 c35311).trans ((Nat.le_max_right B C).trans (Nat.le_max_right _ _))
    · exact (hB n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71 h127
        h191 h383 h563 h751 h1531 h6121 h6007 c131071 c35311).trans ((Nat.le_max_left B C).trans (Nat.le_max_right _ _))
  · exact (hA n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71 h127
      h191 h383 h563 h751 h1531 h6121 h6007 c131071).trans (Nat.le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2_H1_R1_H4_R1_H4_R1_H1_R1
