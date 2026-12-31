import OMAReductions.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275001.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1800 (cases in [1651, 1800]). -/

namespace OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1651 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1651 :=
  ⟨8, by norm_num, ![2, 3, 3, 3, 3, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1652 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1652 :=
  ⟨8, by norm_num, ![2, 2, 2, 2, 5, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1653 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1653 :=
  ⟨7, by norm_num, ![2, 2, 3, 5, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1654 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1654 :=
  ⟨6, by norm_num, ![3, 3, 5, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1655 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1655 :=
  ⟨7, by norm_num, ![3, 3, 5, 5, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1656 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1656 :=
  ⟨8, by norm_num, ![3, 3, 3, 3, 3, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1657 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1657 :=
  ⟨8, by norm_num, ![2, 2, 2, 3, 5, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1658 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1658 :=
  ⟨2, by norm_num, ![17, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1659 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1659 :=
  ⟨3, by norm_num, ![11, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1660 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1660 :=
  ⟨4, by norm_num, ![7, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1661 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1661 :=
  ⟨5, by norm_num, ![5, 5, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1662 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1662 :=
  ⟨3, by norm_num, ![2, 17, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1663 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1663 :=
  ⟨4, by norm_num, ![2, 11, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1664 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1664 :=
  ⟨5, by norm_num, ![2, 7, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1665 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1665 :=
  ⟨6, by norm_num, ![2, 5, 5, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1666 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1666 :=
  ⟨4, by norm_num, ![2, 2, 17, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1667 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1667 :=
  ⟨3, by norm_num, ![3, 17, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1668 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1668 :=
  ⟨4, by norm_num, ![3, 11, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1669 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1669 :=
  ⟨5, by norm_num, ![3, 7, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1670 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1670 :=
  ⟨5, by norm_num, ![2, 2, 2, 17, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1671 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1671 :=
  ⟨4, by norm_num, ![2, 3, 17, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1672 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1672 :=
  ⟨5, by norm_num, ![2, 3, 11, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1673 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1673 :=
  ⟨6, by norm_num, ![2, 3, 7, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1674 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1674 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 17, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1675 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1675 :=
  ⟨5, by norm_num, ![2, 2, 3, 17, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1676 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1676 :=
  ⟨4, by norm_num, ![3, 3, 17, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1677 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1677 :=
  ⟨5, by norm_num, ![3, 3, 11, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1678 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1678 :=
  ⟨6, by norm_num, ![3, 3, 7, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1679 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1679 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 17, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1680 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1680 :=
  ⟨5, by norm_num, ![2, 3, 3, 17, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1681 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1681 :=
  ⟨1, by norm_num, ![41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1682 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1682 :=
  ⟨2, by norm_num, ![29, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1683 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1683 :=
  ⟨3, by norm_num, ![5, 17, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1684 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1684 :=
  ⟨4, by norm_num, ![5, 11, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1685 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1685 :=
  ⟨2, by norm_num, ![2, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1686 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1686 :=
  ⟨3, by norm_num, ![2, 29, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1687 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1687 :=
  ⟨4, by norm_num, ![2, 5, 17, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1688 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1688 :=
  ⟨5, by norm_num, ![2, 5, 11, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1689 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1689 :=
  ⟨3, by norm_num, ![2, 2, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1690 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1690 :=
  ⟨2, by norm_num, ![3, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1691 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1691 :=
  ⟨3, by norm_num, ![3, 29, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1692 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1692 :=
  ⟨4, by norm_num, ![3, 5, 17, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1693 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1693 :=
  ⟨4, by norm_num, ![2, 2, 2, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1694 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1694 :=
  ⟨3, by norm_num, ![2, 3, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1695 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1695 :=
  ⟨4, by norm_num, ![2, 3, 29, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1696 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1696 :=
  ⟨5, by norm_num, ![2, 3, 5, 17, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1697 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1697 :=
  ⟨5, by norm_num, ![2, 2, 2, 2, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1698 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1698 :=
  ⟨4, by norm_num, ![2, 2, 3, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1699 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1699 :=
  ⟨3, by norm_num, ![3, 3, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1700 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1700 :=
  ⟨4, by norm_num, ![3, 3, 29, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1701 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1701 :=
  ⟨5, by norm_num, ![3, 3, 5, 17, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1702 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1702 :=
  ⟨5, by norm_num, ![2, 2, 2, 3, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1703 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1703 :=
  ⟨4, by norm_num, ![2, 3, 3, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1704 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1704 :=
  ⟨5, by norm_num, ![2, 3, 3, 29, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1705 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1705 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 17, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1706 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1706 :=
  ⟨2, by norm_num, ![5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1707 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1707 :=
  ⟨3, by norm_num, ![5, 29, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1708 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1708 :=
  ⟨4, by norm_num, ![3, 3, 3, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1709 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1709 :=
  ⟨5, by norm_num, ![3, 3, 3, 29, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1710 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1710 :=
  ⟨3, by norm_num, ![2, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1711 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1711 :=
  ⟨4, by norm_num, ![2, 5, 29, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1712 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1712 :=
  ⟨5, by norm_num, ![2, 3, 3, 3, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1713 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1713 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 29, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1714 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1714 :=
  ⟨4, by norm_num, ![2, 2, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1715 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1715 :=
  ⟨3, by norm_num, ![3, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1716 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1716 :=
  ⟨4, by norm_num, ![3, 5, 29, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1717 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1717 :=
  ⟨5, by norm_num, ![3, 3, 3, 3, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1718 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1718 :=
  ⟨5, by norm_num, ![2, 2, 2, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1719 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1719 :=
  ⟨4, by norm_num, ![2, 3, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1720 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1720 :=
  ⟨5, by norm_num, ![2, 3, 5, 29, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1721 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1721 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 3, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1722 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1722 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1723 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1723 :=
  ⟨5, by norm_num, ![2, 2, 3, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1724 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1724 :=
  ⟨4, by norm_num, ![3, 3, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1725 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1725 :=
  ⟨5, by norm_num, ![3, 3, 5, 29, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1726 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1726 :=
  ⟨6, by norm_num, ![3, 3, 3, 3, 3, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1727 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1727 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1728 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1728 :=
  ⟨5, by norm_num, ![2, 3, 3, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1729 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1729 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 29, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1730 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1730 :=
  ⟨2, by norm_num, ![7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1731 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1731 :=
  ⟨3, by norm_num, ![5, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1732 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1732 :=
  ⟨4, by norm_num, ![5, 5, 29, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1733 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1733 :=
  ⟨5, by norm_num, ![3, 3, 3, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1734 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1734 :=
  ⟨3, by norm_num, ![2, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1735 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1735 :=
  ⟨4, by norm_num, ![2, 5, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1736 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1736 :=
  ⟨5, by norm_num, ![2, 5, 5, 29, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1737 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1737 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1738 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1738 :=
  ⟨4, by norm_num, ![2, 2, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1739 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1739 :=
  ⟨3, by norm_num, ![3, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1740 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1740 :=
  ⟨4, by norm_num, ![3, 5, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1741 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1741 :=
  ⟨5, by norm_num, ![3, 5, 5, 29, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1742 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1742 :=
  ⟨5, by norm_num, ![2, 2, 2, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1743 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1743 :=
  ⟨4, by norm_num, ![2, 3, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1744 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1744 :=
  ⟨5, by norm_num, ![2, 3, 5, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1745 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1745 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 29, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1746 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1746 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1747 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1747 :=
  ⟨5, by norm_num, ![2, 2, 3, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1748 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1748 :=
  ⟨4, by norm_num, ![3, 3, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1749 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1749 :=
  ⟨5, by norm_num, ![3, 3, 5, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1750 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1750 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 29, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1751 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1751 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1752 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1752 :=
  ⟨5, by norm_num, ![2, 3, 3, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1753 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1753 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1754 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1754 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 5, 29, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1755 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1755 :=
  ⟨3, by norm_num, ![5, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1756 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1756 :=
  ⟨4, by norm_num, ![5, 5, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1757 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1757 :=
  ⟨5, by norm_num, ![3, 3, 3, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1758 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1758 :=
  ⟨6, by norm_num, ![3, 3, 3, 5, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1759 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1759 :=
  ⟨4, by norm_num, ![2, 5, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1760 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1760 :=
  ⟨5, by norm_num, ![2, 5, 5, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1761 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1761 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1762 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1762 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 5, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1763 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1763 :=
  ⟨5, by norm_num, ![2, 2, 5, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1764 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1764 :=
  ⟨4, by norm_num, ![3, 5, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1765 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1765 :=
  ⟨5, by norm_num, ![3, 5, 5, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1766 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1766 :=
  ⟨6, by norm_num, ![3, 3, 3, 3, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1767 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1767 :=
  ⟨6, by norm_num, ![2, 2, 2, 5, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1768 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1768 :=
  ⟨5, by norm_num, ![2, 3, 5, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1769 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1769 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1770 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1770 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 3, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1771 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1771 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 5, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1772 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1772 :=
  ⟨6, by norm_num, ![2, 2, 3, 5, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1773 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1773 :=
  ⟨5, by norm_num, ![3, 3, 5, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1774 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1774 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1775 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1775 :=
  ⟨7, by norm_num, ![3, 3, 3, 3, 3, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1776 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1776 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 5, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1777 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1777 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1778 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1778 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 5, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1779 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1779 :=
  ⟨3, by norm_num, ![7, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1780 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1780 :=
  ⟨4, by norm_num, ![5, 5, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1781 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1781 :=
  ⟨5, by norm_num, ![5, 5, 5, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1782 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1782 :=
  ⟨6, by norm_num, ![3, 3, 3, 5, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1783 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1783 :=
  ⟨4, by norm_num, ![2, 7, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1784 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1784 :=
  ⟨5, by norm_num, ![2, 5, 5, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1785 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1785 :=
  ⟨6, by norm_num, ![2, 5, 5, 5, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1786 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1786 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 5, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1787 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1787 :=
  ⟨5, by norm_num, ![2, 2, 7, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1788 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1788 :=
  ⟨4, by norm_num, ![3, 7, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1789 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1789 :=
  ⟨5, by norm_num, ![3, 5, 5, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1790 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1790 :=
  ⟨6, by norm_num, ![3, 5, 5, 5, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1791 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1791 :=
  ⟨6, by norm_num, ![2, 2, 2, 7, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1792 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1792 :=
  ⟨5, by norm_num, ![2, 3, 7, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1793 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1793 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1794 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1794 :=
  ⟨7, by norm_num, ![2, 3, 5, 5, 5, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1795 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1795 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 7, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1796 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1796 :=
  ⟨6, by norm_num, ![2, 2, 3, 7, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1797 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1797 :=
  ⟨5, by norm_num, ![3, 3, 7, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1798 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1798 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1799 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1799 :=
  ⟨7, by norm_num, ![3, 3, 5, 5, 5, 5, 41], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1800 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1800 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 7, 7, 41], by decide, by simp [Fin.sum_univ_succ]⟩

private theorem block_1651_1675 (n : ℕ) (hlo : 1651 ≤ n) (hhi : n ≤ 1675) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
  · exact exists_1651
  · exact exists_1652
  · exact exists_1653
  · exact exists_1654
  · exact exists_1655
  · exact exists_1656
  · exact exists_1657
  · exact exists_1658
  · exact exists_1659
  · exact exists_1660
  · exact exists_1661
  · exact exists_1662
  · exact exists_1663
  · exact exists_1664
  · exact exists_1665
  · exact exists_1666
  · exact exists_1667
  · exact exists_1668
  · exact exists_1669
  · exact exists_1670
  · exact exists_1671
  · exact exists_1672
  · exact exists_1673
  · exact exists_1674
  · exact exists_1675
private theorem block_1676_1700 (n : ℕ) (hlo : 1676 ≤ n) (hhi : n ≤ 1700) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
  · exact exists_1676
  · exact exists_1677
  · exact exists_1678
  · exact exists_1679
  · exact exists_1680
  · exact exists_1681
  · exact exists_1682
  · exact exists_1683
  · exact exists_1684
  · exact exists_1685
  · exact exists_1686
  · exact exists_1687
  · exact exists_1688
  · exact exists_1689
  · exact exists_1690
  · exact exists_1691
  · exact exists_1692
  · exact exists_1693
  · exact exists_1694
  · exact exists_1695
  · exact exists_1696
  · exact exists_1697
  · exact exists_1698
  · exact exists_1699
  · exact exists_1700
private theorem block_1701_1725 (n : ℕ) (hlo : 1701 ≤ n) (hhi : n ≤ 1725) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
  · exact exists_1701
  · exact exists_1702
  · exact exists_1703
  · exact exists_1704
  · exact exists_1705
  · exact exists_1706
  · exact exists_1707
  · exact exists_1708
  · exact exists_1709
  · exact exists_1710
  · exact exists_1711
  · exact exists_1712
  · exact exists_1713
  · exact exists_1714
  · exact exists_1715
  · exact exists_1716
  · exact exists_1717
  · exact exists_1718
  · exact exists_1719
  · exact exists_1720
  · exact exists_1721
  · exact exists_1722
  · exact exists_1723
  · exact exists_1724
  · exact exists_1725
private theorem block_1726_1750 (n : ℕ) (hlo : 1726 ≤ n) (hhi : n ≤ 1750) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
  · exact exists_1726
  · exact exists_1727
  · exact exists_1728
  · exact exists_1729
  · exact exists_1730
  · exact exists_1731
  · exact exists_1732
  · exact exists_1733
  · exact exists_1734
  · exact exists_1735
  · exact exists_1736
  · exact exists_1737
  · exact exists_1738
  · exact exists_1739
  · exact exists_1740
  · exact exists_1741
  · exact exists_1742
  · exact exists_1743
  · exact exists_1744
  · exact exists_1745
  · exact exists_1746
  · exact exists_1747
  · exact exists_1748
  · exact exists_1749
  · exact exists_1750
private theorem block_1751_1775 (n : ℕ) (hlo : 1751 ≤ n) (hhi : n ≤ 1775) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
  · exact exists_1751
  · exact exists_1752
  · exact exists_1753
  · exact exists_1754
  · exact exists_1755
  · exact exists_1756
  · exact exists_1757
  · exact exists_1758
  · exact exists_1759
  · exact exists_1760
  · exact exists_1761
  · exact exists_1762
  · exact exists_1763
  · exact exists_1764
  · exact exists_1765
  · exact exists_1766
  · exact exists_1767
  · exact exists_1768
  · exact exists_1769
  · exact exists_1770
  · exact exists_1771
  · exact exists_1772
  · exact exists_1773
  · exact exists_1774
  · exact exists_1775
private theorem block_1776_1800 (n : ℕ) (hlo : 1776 ≤ n) (hhi : n ≤ 1800) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
  · exact exists_1776
  · exact exists_1777
  · exact exists_1778
  · exact exists_1779
  · exact exists_1780
  · exact exists_1781
  · exact exists_1782
  · exact exists_1783
  · exact exists_1784
  · exact exists_1785
  · exact exists_1786
  · exact exists_1787
  · exact exists_1788
  · exact exists_1789
  · exact exists_1790
  · exact exists_1791
  · exact exists_1792
  · exact exists_1793
  · exact exists_1794
  · exact exists_1795
  · exact exists_1796
  · exact exists_1797
  · exact exists_1798
  · exact exists_1799
  · exact exists_1800

private theorem of_range (n : ℕ) (hlo : 1651 ≤ n) (hN : n ≤ 1800) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  rcases Nat.lt_or_ge n 1676 with h1676 | h1676
  · exact block_1651_1675 n hlo (Nat.lt_succ_iff.mp h1676)
  rcases Nat.lt_or_ge n 1701 with h1701 | h1701
  · exact block_1676_1700 n h1676 (Nat.lt_succ_iff.mp h1701)
  rcases Nat.lt_or_ge n 1726 with h1726 | h1726
  · exact block_1701_1725 n h1701 (Nat.lt_succ_iff.mp h1726)
  rcases Nat.lt_or_ge n 1751 with h1751 | h1751
  · exact block_1726_1750 n h1726 (Nat.lt_succ_iff.mp h1751)
  rcases Nat.lt_or_ge n 1776 with h1776 | h1776
  · exact block_1751_1775 n h1751 (Nat.lt_succ_iff.mp h1776)
  exact block_1776_1800 n h1776 hN

def H1 : Prop := ∀ n : ℕ, 1650 < n → n ≤ 1800 → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 1800 < n → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1651 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1800
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
