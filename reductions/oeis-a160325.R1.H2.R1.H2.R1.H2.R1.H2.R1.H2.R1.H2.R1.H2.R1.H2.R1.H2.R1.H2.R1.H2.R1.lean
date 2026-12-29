import OMAReductions.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a160325.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1850 (cases in [1701, 1850]). -/

namespace OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1701 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1701 :=
  ⟨4, 19, 13, by norm_num⟩
private theorem exists_1702 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1702 :=
  ⟨4, 20, 8, by norm_num⟩
private theorem exists_1703 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1703 :=
  ⟨5, 17, 19, by norm_num⟩
private theorem exists_1704 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1704 :=
  ⟨9, 9, 30, by norm_num⟩
private theorem exists_1705 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1705 :=
  ⟨7, 13, 26, by norm_num⟩
private theorem exists_1706 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1706 :=
  ⟨5, 19, 13, by norm_num⟩
private theorem exists_1707 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1707 :=
  ⟨5, 20, 8, by norm_num⟩
private theorem exists_1708 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1708 :=
  ⟨8, 18, 16, by norm_num⟩
private theorem exists_1709 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1709 :=
  ⟨0, 14, 25, by norm_num⟩
private theorem exists_1710 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1710 :=
  ⟨1, 14, 25, by norm_num⟩
private theorem exists_1711 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1711 :=
  ⟨8, 16, 21, by norm_num⟩
private theorem exists_1712 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1712 :=
  ⟨2, 14, 25, by norm_num⟩
private theorem exists_1713 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1713 :=
  ⟨6, 20, 8, by norm_num⟩
private theorem exists_1714 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1714 :=
  ⟨10, 9, 30, by norm_num⟩
private theorem exists_1715 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1715 :=
  ⟨3, 14, 25, by norm_num⟩
private theorem exists_1716 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1716 :=
  ⟨0, 7, 32, by norm_num⟩
private theorem exists_1717 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1717 :=
  ⟨0, 0, 34, by norm_num⟩
private theorem exists_1718 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1718 :=
  ⟨1, 0, 34, by norm_num⟩
private theorem exists_1719 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1719 :=
  ⟨2, 7, 32, by norm_num⟩
private theorem exists_1720 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1720 :=
  ⟨2, 0, 34, by norm_num⟩
private theorem exists_1721 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1721 :=
  ⟨0, 1, 34, by norm_num⟩
private theorem exists_1722 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1722 :=
  ⟨1, 1, 34, by norm_num⟩
private theorem exists_1723 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1723 :=
  ⟨3, 0, 34, by norm_num⟩
private theorem exists_1724 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1724 :=
  ⟨2, 1, 34, by norm_num⟩
private theorem exists_1725 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1725 :=
  ⟨10, 20, 7, by norm_num⟩
private theorem exists_1726 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1726 :=
  ⟨4, 7, 32, by norm_num⟩
private theorem exists_1727 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1727 :=
  ⟨3, 1, 34, by norm_num⟩
private theorem exists_1728 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1728 :=
  ⟨8, 20, 8, by norm_num⟩
private theorem exists_1729 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1729 :=
  ⟨12, 20, 6, by norm_num⟩
private theorem exists_1730 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1730 :=
  ⟨6, 14, 25, by norm_num⟩
private theorem exists_1731 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1731 :=
  ⟨0, 11, 29, by norm_num⟩
private theorem exists_1732 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1732 :=
  ⟨1, 11, 29, by norm_num⟩
private theorem exists_1733 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1733 :=
  ⟨0, 2, 34, by norm_num⟩
private theorem exists_1734 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1734 :=
  ⟨1, 2, 34, by norm_num⟩
private theorem exists_1735 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1735 :=
  ⟨0, 10, 30, by norm_num⟩
private theorem exists_1736 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1736 :=
  ⟨1, 10, 30, by norm_num⟩
private theorem exists_1737 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1737 :=
  ⟨3, 11, 29, by norm_num⟩
private theorem exists_1738 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1738 :=
  ⟨0, 12, 28, by norm_num⟩
private theorem exists_1739 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1739 :=
  ⟨0, 16, 22, by norm_num⟩
private theorem exists_1740 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1740 :=
  ⟨1, 16, 22, by norm_num⟩
private theorem exists_1741 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1741 :=
  ⟨2, 12, 28, by norm_num⟩
private theorem exists_1742 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1742 :=
  ⟨2, 16, 22, by norm_num⟩
private theorem exists_1743 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1743 :=
  ⟨4, 2, 34, by norm_num⟩
private theorem exists_1744 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1744 :=
  ⟨3, 12, 28, by norm_num⟩
private theorem exists_1745 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1745 :=
  ⟨0, 20, 10, by norm_num⟩
private theorem exists_1746 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1746 :=
  ⟨0, 17, 20, by norm_num⟩
private theorem exists_1747 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1747 :=
  ⟨1, 17, 20, by norm_num⟩
private theorem exists_1748 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1748 :=
  ⟨2, 20, 10, by norm_num⟩
private theorem exists_1749 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1749 :=
  ⟨2, 17, 20, by norm_num⟩
private theorem exists_1750 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1750 :=
  ⟨0, 9, 31, by norm_num⟩
private theorem exists_1751 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1751 :=
  ⟨1, 9, 31, by norm_num⟩
private theorem exists_1752 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1752 :=
  ⟨0, 15, 24, by norm_num⟩
private theorem exists_1753 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1753 :=
  ⟨0, 3, 34, by norm_num⟩
private theorem exists_1754 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1754 :=
  ⟨1, 3, 34, by norm_num⟩
private theorem exists_1755 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1755 :=
  ⟨2, 15, 24, by norm_num⟩
private theorem exists_1756 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1756 :=
  ⟨0, 13, 27, by norm_num⟩
private theorem exists_1757 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1757 :=
  ⟨1, 13, 27, by norm_num⟩
private theorem exists_1758 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1758 :=
  ⟨3, 15, 24, by norm_num⟩
private theorem exists_1759 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1759 :=
  ⟨2, 13, 27, by norm_num⟩
private theorem exists_1760 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1760 :=
  ⟨4, 9, 31, by norm_num⟩
private theorem exists_1761 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1761 :=
  ⟨0, 6, 33, by norm_num⟩
private theorem exists_1762 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1762 :=
  ⟨1, 6, 33, by norm_num⟩
private theorem exists_1763 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1763 :=
  ⟨4, 3, 34, by norm_num⟩
private theorem exists_1764 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1764 :=
  ⟨0, 21, 0, by norm_num⟩
private theorem exists_1765 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1765 :=
  ⟨0, 21, 1, by norm_num⟩
private theorem exists_1766 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1766 :=
  ⟨1, 21, 1, by norm_num⟩
private theorem exists_1767 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1767 :=
  ⟨2, 21, 0, by norm_num⟩
private theorem exists_1768 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1768 :=
  ⟨2, 21, 1, by norm_num⟩
private theorem exists_1769 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1769 :=
  ⟨0, 21, 2, by norm_num⟩
private theorem exists_1770 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1770 :=
  ⟨1, 21, 2, by norm_num⟩
private theorem exists_1771 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1771 :=
  ⟨3, 21, 1, by norm_num⟩
private theorem exists_1772 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1772 :=
  ⟨2, 21, 2, by norm_num⟩
private theorem exists_1773 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1773 :=
  ⟨0, 18, 18, by norm_num⟩
private theorem exists_1774 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1774 :=
  ⟨0, 19, 15, by norm_num⟩
private theorem exists_1775 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1775 :=
  ⟨1, 19, 15, by norm_num⟩
private theorem exists_1776 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1776 :=
  ⟨0, 8, 32, by norm_num⟩
private theorem exists_1777 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1777 :=
  ⟨1, 8, 32, by norm_num⟩
private theorem exists_1778 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1778 :=
  ⟨7, 9, 31, by norm_num⟩
private theorem exists_1779 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1779 :=
  ⟨2, 8, 32, by norm_num⟩
private theorem exists_1780 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1780 :=
  ⟨3, 19, 15, by norm_num⟩
private theorem exists_1781 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1781 :=
  ⟨0, 4, 34, by norm_num⟩
private theorem exists_1782 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1782 :=
  ⟨1, 4, 34, by norm_num⟩
private theorem exists_1783 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1783 :=
  ⟨4, 18, 18, by norm_num⟩
private theorem exists_1784 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1784 :=
  ⟨2, 4, 34, by norm_num⟩
private theorem exists_1785 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1785 :=
  ⟨0, 14, 26, by norm_num⟩
private theorem exists_1786 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1786 :=
  ⟨0, 21, 4, by norm_num⟩
private theorem exists_1787 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1787 :=
  ⟨1, 21, 4, by norm_num⟩
private theorem exists_1788 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1788 :=
  ⟨2, 14, 26, by norm_num⟩
private theorem exists_1789 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1789 :=
  ⟨2, 21, 4, by norm_num⟩
private theorem exists_1790 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1790 :=
  ⟨6, 21, 2, by norm_num⟩
private theorem exists_1791 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1791 :=
  ⟨3, 14, 26, by norm_num⟩
private theorem exists_1792 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1792 :=
  ⟨3, 21, 4, by norm_num⟩
private theorem exists_1793 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1793 :=
  ⟨7, 21, 1, by norm_num⟩
private theorem exists_1794 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1794 :=
  ⟨6, 18, 18, by norm_num⟩
private theorem exists_1795 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1795 :=
  ⟨4, 14, 26, by norm_num⟩
private theorem exists_1796 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1796 :=
  ⟨4, 21, 4, by norm_num⟩
private theorem exists_1797 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1797 :=
  ⟨6, 8, 32, by norm_num⟩
private theorem exists_1798 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1798 :=
  ⟨9, 3, 34, by norm_num⟩
private theorem exists_1799 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1799 :=
  ⟨0, 21, 5, by norm_num⟩
private theorem exists_1800 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1800 :=
  ⟨1, 21, 5, by norm_num⟩
private theorem exists_1801 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1801 :=
  ⟨5, 21, 4, by norm_num⟩
private theorem exists_1802 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1802 :=
  ⟨2, 21, 5, by norm_num⟩
private theorem exists_1803 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1803 :=
  ⟨24, 8, 29, by norm_num⟩
private theorem exists_1804 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1804 :=
  ⟨7, 8, 32, by norm_num⟩
private theorem exists_1805 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1805 :=
  ⟨3, 21, 5, by norm_num⟩
private theorem exists_1806 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1806 :=
  ⟨0, 16, 23, by norm_num⟩
private theorem exists_1807 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1807 :=
  ⟨0, 17, 21, by norm_num⟩
private theorem exists_1808 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1808 :=
  ⟨1, 17, 21, by norm_num⟩
private theorem exists_1809 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1809 :=
  ⟨2, 16, 23, by norm_num⟩
private theorem exists_1810 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1810 :=
  ⟨0, 20, 12, by norm_num⟩
private theorem exists_1811 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1811 :=
  ⟨1, 20, 12, by norm_num⟩
private theorem exists_1812 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1812 :=
  ⟨3, 16, 23, by norm_num⟩
private theorem exists_1813 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1813 :=
  ⟨0, 7, 33, by norm_num⟩
private theorem exists_1814 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1814 :=
  ⟨1, 7, 33, by norm_num⟩
private theorem exists_1815 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1815 :=
  ⟨0, 21, 6, by norm_num⟩
private theorem exists_1816 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1816 :=
  ⟨1, 21, 6, by norm_num⟩
private theorem exists_1817 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1817 :=
  ⟨0, 5, 34, by norm_num⟩
private theorem exists_1818 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1818 :=
  ⟨1, 5, 34, by norm_num⟩
private theorem exists_1819 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1819 :=
  ⟨0, 11, 30, by norm_num⟩
private theorem exists_1820 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1820 :=
  ⟨0, 0, 35, by norm_num⟩
private theorem exists_1821 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1821 :=
  ⟨1, 0, 35, by norm_num⟩
private theorem exists_1822 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1822 :=
  ⟨2, 11, 30, by norm_num⟩
private theorem exists_1823 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1823 :=
  ⟨0, 12, 29, by norm_num⟩
private theorem exists_1824 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1824 :=
  ⟨0, 1, 35, by norm_num⟩
private theorem exists_1825 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1825 :=
  ⟨0, 15, 25, by norm_num⟩
private theorem exists_1826 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1826 :=
  ⟨0, 10, 31, by norm_num⟩
private theorem exists_1827 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1827 :=
  ⟨1, 10, 31, by norm_num⟩
private theorem exists_1828 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1828 :=
  ⟨0, 18, 19, by norm_num⟩
private theorem exists_1829 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1829 :=
  ⟨1, 18, 19, by norm_num⟩
private theorem exists_1830 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1830 :=
  ⟨3, 1, 35, by norm_num⟩
private theorem exists_1831 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1831 :=
  ⟨2, 18, 19, by norm_num⟩
private theorem exists_1832 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1832 :=
  ⟨3, 10, 31, by norm_num⟩
private theorem exists_1833 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1833 :=
  ⟨4, 12, 29, by norm_num⟩
private theorem exists_1834 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1834 :=
  ⟨0, 21, 7, by norm_num⟩
private theorem exists_1835 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1835 :=
  ⟨1, 21, 7, by norm_num⟩
private theorem exists_1836 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1836 :=
  ⟨0, 2, 35, by norm_num⟩
private theorem exists_1837 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1837 :=
  ⟨1, 2, 35, by norm_num⟩
private theorem exists_1838 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1838 :=
  ⟨0, 13, 28, by norm_num⟩
private theorem exists_1839 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1839 :=
  ⟨1, 13, 28, by norm_num⟩
private theorem exists_1840 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1840 :=
  ⟨3, 21, 7, by norm_num⟩
private theorem exists_1841 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1841 :=
  ⟨2, 13, 28, by norm_num⟩
private theorem exists_1842 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1842 :=
  ⟨3, 2, 35, by norm_num⟩
private theorem exists_1843 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1843 :=
  ⟨5, 18, 19, by norm_num⟩
private theorem exists_1844 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1844 :=
  ⟨0, 9, 32, by norm_num⟩
private theorem exists_1845 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1845 :=
  ⟨1, 9, 32, by norm_num⟩
private theorem exists_1846 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1846 :=
  ⟨4, 2, 35, by norm_num⟩
private theorem exists_1847 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1847 :=
  ⟨0, 20, 13, by norm_num⟩
private theorem exists_1848 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1848 :=
  ⟨1, 20, 13, by norm_num⟩
private theorem exists_1849 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1849 :=
  ⟨5, 21, 7, by norm_num⟩
private theorem exists_1850 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1850 :=
  ⟨2, 20, 13, by norm_num⟩

private theorem block_1701_1725 (n : ℕ) (hlo : 1701 ≤ n) (hhi : n ≤ 1725) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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
private theorem block_1801_1825 (n : ℕ) (hlo : 1801 ≤ n) (hhi : n ≤ 1825) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_1801
  · exact exists_1802
  · exact exists_1803
  · exact exists_1804
  · exact exists_1805
  · exact exists_1806
  · exact exists_1807
  · exact exists_1808
  · exact exists_1809
  · exact exists_1810
  · exact exists_1811
  · exact exists_1812
  · exact exists_1813
  · exact exists_1814
  · exact exists_1815
  · exact exists_1816
  · exact exists_1817
  · exact exists_1818
  · exact exists_1819
  · exact exists_1820
  · exact exists_1821
  · exact exists_1822
  · exact exists_1823
  · exact exists_1824
  · exact exists_1825
private theorem block_1826_1850 (n : ℕ) (hlo : 1826 ≤ n) (hhi : n ≤ 1850) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_1826
  · exact exists_1827
  · exact exists_1828
  · exact exists_1829
  · exact exists_1830
  · exact exists_1831
  · exact exists_1832
  · exact exists_1833
  · exact exists_1834
  · exact exists_1835
  · exact exists_1836
  · exact exists_1837
  · exact exists_1838
  · exact exists_1839
  · exact exists_1840
  · exact exists_1841
  · exact exists_1842
  · exact exists_1843
  · exact exists_1844
  · exact exists_1845
  · exact exists_1846
  · exact exists_1847
  · exact exists_1848
  · exact exists_1849
  · exact exists_1850

private theorem of_range (n : ℕ) (hlo : 1701 ≤ n) (hN : n ≤ 1850) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  rcases Nat.lt_or_ge n 1726 with h1726 | h1726
  · exact block_1701_1725 n hlo (Nat.lt_succ_iff.mp h1726)
  rcases Nat.lt_or_ge n 1751 with h1751 | h1751
  · exact block_1726_1750 n h1726 (Nat.lt_succ_iff.mp h1751)
  rcases Nat.lt_or_ge n 1776 with h1776 | h1776
  · exact block_1751_1775 n h1751 (Nat.lt_succ_iff.mp h1776)
  rcases Nat.lt_or_ge n 1801 with h1801 | h1801
  · exact block_1776_1800 n h1776 (Nat.lt_succ_iff.mp h1801)
  rcases Nat.lt_or_ge n 1826 with h1826 | h1826
  · exact block_1801_1825 n h1801 (Nat.lt_succ_iff.mp h1826)
  exact block_1826_1850 n h1826 hN

def H1 : Prop := ∀ n : ℕ, 1700 < n → n ≤ 1850 → ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n

def H2 : Prop := ∀ n : ℕ, 1850 < n → ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1701 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1850
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
