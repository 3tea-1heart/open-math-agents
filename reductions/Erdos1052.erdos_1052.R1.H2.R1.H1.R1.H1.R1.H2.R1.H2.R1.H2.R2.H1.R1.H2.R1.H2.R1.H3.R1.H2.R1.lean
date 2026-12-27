import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1
-- of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H3.R1.H2
-- Credit: @masonhargrave (parent reduction style), @aroth01 (window search method)
--
-- Split H3.R1.H2 (71 | n, not 47, not 53, 524287 | n, not 1048573; 74,094 search nodes)
-- into three disjoint balanced cases by divisibility by 127 and 383:
-- H1 (not 127): 15,137 nodes; H2 (127, not 383): 24,812 nodes; H3 (127, 383): 34,145 nodes.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- H1: 127 does not divide n (15,137 search nodes).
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
    524287 ∣ n → ¬ 1048573 ∣ n →
    ¬ 127 ∣ n →
    16 ≤ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))).card →
    padicValNat 2 n ≤ A

-- H2: 127 divides n and 383 does not divide n (24,812 search nodes).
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
    524287 ∣ n → ¬ 1048573 ∣ n →
    127 ∣ n → ¬ 383 ∣ n →
    16 ≤ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))).card →
    padicValNat 2 n ≤ A

-- H3: 127 and 383 both divide n (34,145 search nodes).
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
    524287 ∣ n → ¬ 1048573 ∣ n →
    127 ∣ n → 383 ∣ n →
    16 ≤ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))).card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3
  obtain ⟨A, hA⟩ := h1
  obtain ⟨B, hB⟩ := h2
  obtain ⟨C, hC⟩ := h3
  refine ⟨max A (max B C), ?_⟩
  intro n hUnitary hOdd h13 h8 h262 hSieve hCore h23 h31 h47 h53 h71 h524 h1048 hCard
  classical
  by_cases c127 : 127 ∣ n
  · by_cases c383 : 383 ∣ n
    · exact (hC n hUnitary hOdd h13 h8 h262 hSieve hCore h23 h31 h47 h53 h71 h524 h1048 c127 c383 hCard).trans
        ((Nat.le_max_right B C).trans (Nat.le_max_right _ _))
    · exact (hB n hUnitary hOdd h13 h8 h262 hSieve hCore h23 h31 h47 h53 h71 h524 h1048 c127 c383 hCard).trans
        ((Nat.le_max_left B C).trans (Nat.le_max_right _ _))
  · exact (hA n hUnitary hOdd h13 h8 h262 hSieve hCore h23 h31 h47 h53 h71 h524 h1048 c127 hCard).trans
      (Nat.le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
