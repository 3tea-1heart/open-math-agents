import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R2.H3.R1
-- of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R2.H3
-- Credit: @masonhargrave (parent reduction style), @aroth01 (window search method)
--
-- Split the 71 | n (not 47, not 53) branch into four disjoint cases by divisibility by 127,
-- 283, and 383. In every case the jump floor of the forced prime support strictly exceeds the
-- largest forced prime (77 > 71, 606 > 283, 193 > 127, 389 > 383), and an exact-arithmetic
-- replay of the window search terminates in at most 55,000 nodes per case (25,569 for H1,
-- 35,397 for H2, 7,621 for H3, and 54,655 for H4), keeping each proof certificate well within
-- single-file size and verification budgets.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2_H3_R1

-- H1: 127 does not divide n (25,569 search nodes).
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
    ¬ 47 ∣ n → ¬ 53 ∣ n → 71 ∣ n →
    ¬ 127 ∣ n →
    padicValNat 2 n ≤ A

-- H2: 127 and 283 both divide n (35,397 search nodes; jump floor 606 > 283).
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
    ¬ 47 ∣ n → ¬ 53 ∣ n → 71 ∣ n →
    127 ∣ n → 283 ∣ n →
    padicValNat 2 n ≤ A

-- H3: 127 divides n, and neither 283 nor 383 divides n (7,621 search nodes; jump floor 193 > 127).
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
    ¬ 47 ∣ n → ¬ 53 ∣ n → 71 ∣ n →
    127 ∣ n → ¬ 283 ∣ n → ¬ 383 ∣ n →
    padicValNat 2 n ≤ A

-- H4: 127 and 383 divide n, and 283 does not divide n (54,655 search nodes; jump floor 389 > 383).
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
    ¬ 47 ∣ n → ¬ 53 ∣ n → 71 ∣ n →
    127 ∣ n → ¬ 283 ∣ n → 383 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2.H3 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h1
  obtain ⟨B, hB⟩ := h2
  obtain ⟨C, hC⟩ := h3
  obtain ⟨D, hD⟩ := h4
  refine ⟨max (max A B) (max C D), ?_⟩
  intro n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71
  classical
  by_cases c127 : 127 ∣ n
  · by_cases c283 : 283 ∣ n
    · exact (hB n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71
        c127 c283).trans ((Nat.le_max_right A B).trans (Nat.le_max_left _ _))
    · by_cases c383 : 383 ∣ n
      · exact (hD n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71
          c127 c283 c383).trans ((Nat.le_max_right C D).trans (Nat.le_max_right _ _))
      · exact (hC n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71
          c127 c283 c383).trans ((Nat.le_max_left C D).trans (Nat.le_max_right _ _))
  · exact (hA n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h47 h53 h71
      c127).trans ((Nat.le_max_left A B).trans (Nat.le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2_H3_R1
