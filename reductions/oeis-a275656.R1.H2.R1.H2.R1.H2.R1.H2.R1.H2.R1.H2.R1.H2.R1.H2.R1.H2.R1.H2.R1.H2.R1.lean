import OMAReductions.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275656.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1850 (cases in [1701, 1850]). -/

namespace OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1701 (h0 : 0 < 1701) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1701 :=
  ⟨0, 0, 10, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1702 (h0 : 0 < 1702) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1702 :=
  ⟨0, 1, 10, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1703 (h0 : 0 < 1703) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1703 :=
  ⟨0, 3, 18, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1704 (h0 : 0 < 1704) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1704 :=
  ⟨1, 0, 5, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1705 (h0 : 0 < 1705) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1705 :=
  ⟨0, 2, 10, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1706 (h0 : 0 < 1706) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1706 :=
  ⟨0, 3, 20, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1707 (h0 : 0 < 1707) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1707 :=
  ⟨0, 0, 5, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1708 (h0 : 0 < 1708) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1708 :=
  ⟨0, 1, 5, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1709 (h0 : 0 < 1709) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1709 :=
  ⟨0, 18, 22, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1710 (h0 : 0 < 1710) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1710 :=
  ⟨0, 0, 22, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1711 (h0 : 0 < 1711) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1711 :=
  ⟨0, 1, 22, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1712 (h0 : 0 < 1712) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1712 :=
  ⟨1, 9, 11, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1713 (h0 : 0 < 1713) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1713 :=
  ⟨0, 4, 20, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1714 (h0 : 0 < 1714) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1714 :=
  ⟨0, 2, 22, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1715 (h0 : 0 < 1715) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1715 :=
  ⟨0, 0, 25, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1716 (h0 : 0 < 1716) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1716 :=
  ⟨0, 1, 25, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1717 (h0 : 0 < 1717) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1717 :=
  ⟨0, 4, 10, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1718 (h0 : 0 < 1718) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1718 :=
  ⟨0, 0, 6, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1719 (h0 : 0 < 1719) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1719 :=
  ⟨0, 1, 6, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1720 (h0 : 0 < 1720) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1720 :=
  ⟨1, 2, 5, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1721 (h0 : 0 < 1721) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1721 :=
  ⟨0, 6, 28, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1722 (h0 : 0 < 1722) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1722 :=
  ⟨0, 0, 11, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1723 (h0 : 0 < 1723) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1723 :=
  ⟨0, 1, 11, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1724 (h0 : 0 < 1724) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1724 :=
  ⟨0, 3, 25, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1725 (h0 : 0 < 1725) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1725 :=
  ⟨1, 1, 3, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1726 (h0 : 0 < 1726) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1726 :=
  ⟨0, 2, 11, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1727 (h0 : 0 < 1727) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1727 :=
  ⟨0, 3, 6, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1728 (h0 : 0 < 1728) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1728 :=
  ⟨2, 1, 5, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1729 (h0 : 0 < 1729) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1729 :=
  ⟨0, 8, 8, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1730 (h0 : 0 < 1730) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1730 :=
  ⟨0, 6, 18, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1731 (h0 : 0 < 1731) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1731 :=
  ⟨0, 0, 7, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1732 (h0 : 0 < 1732) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1732 :=
  ⟨0, 1, 7, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1733 (h0 : 0 < 1733) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1733 :=
  ⟨0, 0, 24, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1734 (h0 : 0 < 1734) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1734 :=
  ⟨0, 0, 17, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1735 (h0 : 0 < 1735) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1735 :=
  ⟨0, 1, 17, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1736 (h0 : 0 < 1736) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1736 :=
  ⟨1, 0, 12, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1737 (h0 : 0 < 1737) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1737 :=
  ⟨0, 2, 24, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1738 (h0 : 0 < 1738) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1738 :=
  ⟨0, 0, 21, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1739 (h0 : 0 < 1739) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1739 :=
  ⟨0, 1, 21, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1740 (h0 : 0 < 1740) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1740 :=
  ⟨0, 3, 7, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1741 (h0 : 0 < 1741) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1741 :=
  ⟨0, 10, 14, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1742 (h0 : 0 < 1742) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1742 :=
  ⟨0, 0, 29, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1743 (h0 : 0 < 1743) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1743 :=
  ⟨0, 1, 29, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1744 (h0 : 0 < 1744) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1744 :=
  ⟨1, 5, 7, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1745 (h0 : 0 < 1745) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1745 :=
  ⟨0, 0, 12, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1746 (h0 : 0 < 1746) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1746 :=
  ⟨0, 0, 8, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1747 (h0 : 0 < 1747) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1747 :=
  ⟨0, 0, 15, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1748 (h0 : 0 < 1748) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1748 :=
  ⟨0, 1, 15, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1749 (h0 : 0 < 1749) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1749 :=
  ⟨0, 2, 12, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1750 (h0 : 0 < 1750) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1750 :=
  ⟨0, 2, 8, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1751 (h0 : 0 < 1751) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1751 :=
  ⟨0, 2, 15, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1752 (h0 : 0 < 1752) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1752 :=
  ⟨1, 1, 6, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1753 (h0 : 0 < 1753) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1753 :=
  ⟨0, 14, 20, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1754 (h0 : 0 < 1754) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1754 :=
  ⟨0, 0, 27, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1755 (h0 : 0 < 1755) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1755 :=
  ⟨0, 0, 23, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1756 (h0 : 0 < 1756) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1756 :=
  ⟨0, 1, 23, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1757 (h0 : 0 < 1757) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1757 :=
  ⟨1, 0, 16, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1758 (h0 : 0 < 1758) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1758 :=
  ⟨0, 2, 27, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1759 (h0 : 0 < 1759) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1759 :=
  ⟨0, 2, 23, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1760 (h0 : 0 < 1760) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1760 :=
  ⟨2, 0, 3, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1761 (h0 : 0 < 1761) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1761 :=
  ⟨0, 4, 12, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1762 (h0 : 0 < 1762) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1762 :=
  ⟨0, 4, 8, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1763 (h0 : 0 < 1763) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1763 :=
  ⟨0, 0, 9, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1764 (h0 : 0 < 1764) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1764 :=
  ⟨0, 1, 9, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1765 (h0 : 0 < 1765) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1765 :=
  ⟨0, 0, 0, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1766 (h0 : 0 < 1766) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1766 :=
  ⟨0, 0, 1, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1767 (h0 : 0 < 1767) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1767 :=
  ⟨0, 1, 1, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1768 (h0 : 0 < 1768) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1768 :=
  ⟨1, 0, 0, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1769 (h0 : 0 < 1769) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1769 :=
  ⟨0, 0, 2, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1770 (h0 : 0 < 1770) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1770 :=
  ⟨0, 0, 13, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1771 (h0 : 0 < 1771) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1771 :=
  ⟨0, 1, 13, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1772 (h0 : 0 < 1772) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1772 :=
  ⟨0, 3, 9, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1773 (h0 : 0 < 1773) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1773 :=
  ⟨0, 2, 2, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1774 (h0 : 0 < 1774) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1774 :=
  ⟨0, 0, 3, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1775 (h0 : 0 < 1775) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1775 :=
  ⟨0, 1, 3, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1776 (h0 : 0 < 1776) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1776 :=
  ⟨1, 1, 1, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1777 (h0 : 0 < 1777) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1777 :=
  ⟨1, 1, 10, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1778 (h0 : 0 < 1778) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1778 :=
  ⟨0, 0, 16, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1779 (h0 : 0 < 1779) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1779 :=
  ⟨0, 1, 16, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1780 (h0 : 0 < 1780) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1780 :=
  ⟨0, 5, 23, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1781 (h0 : 0 < 1781) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1781 :=
  ⟨0, 0, 4, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1782 (h0 : 0 < 1782) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1782 :=
  ⟨0, 0, 10, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1783 (h0 : 0 < 1783) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1783 :=
  ⟨0, 1, 10, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1784 (h0 : 0 < 1784) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1784 :=
  ⟨1, 0, 2, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1785 (h0 : 0 < 1785) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1785 :=
  ⟨0, 2, 4, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1786 (h0 : 0 < 1786) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1786 :=
  ⟨0, 2, 10, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1787 (h0 : 0 < 1787) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1787 :=
  ⟨0, 3, 16, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1788 (h0 : 0 < 1788) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1788 :=
  ⟨0, 5, 9, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1789 (h0 : 0 < 1789) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1789 :=
  ⟨1, 1, 5, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1790 (h0 : 0 < 1790) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1790 :=
  ⟨0, 0, 5, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1791 (h0 : 0 < 1791) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1791 :=
  ⟨0, 1, 5, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1792 (h0 : 0 < 1792) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1792 :=
  ⟨3, 1, 1, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1793 (h0 : 0 < 1793) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1793 :=
  ⟨1, 3, 16, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1794 (h0 : 0 < 1794) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1794 :=
  ⟨0, 2, 5, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1795 (h0 : 0 < 1795) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1795 :=
  ⟨0, 5, 13, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1796 (h0 : 0 < 1796) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1796 :=
  ⟨0, 7, 15, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1797 (h0 : 0 < 1797) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1797 :=
  ⟨0, 0, 14, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1798 (h0 : 0 < 1798) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1798 :=
  ⟨0, 1, 14, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1799 (h0 : 0 < 1799) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1799 :=
  ⟨0, 3, 5, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1800 (h0 : 0 < 1800) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1800 :=
  ⟨1, 0, 7, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1801 (h0 : 0 < 1801) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1801 :=
  ⟨0, 0, 6, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1802 (h0 : 0 < 1802) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1802 :=
  ⟨0, 0, 24, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1803 (h0 : 0 < 1803) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1803 :=
  ⟨0, 0, 11, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1804 (h0 : 0 < 1804) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1804 :=
  ⟨0, 1, 11, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1805 (h0 : 0 < 1805) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1805 :=
  ⟨0, 2, 6, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1806 (h0 : 0 < 1806) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1806 :=
  ⟨0, 0, 19, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1807 (h0 : 0 < 1807) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1807 :=
  ⟨0, 1, 19, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1808 (h0 : 0 < 1808) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1808 :=
  ⟨1, 1, 3, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1809 (h0 : 0 < 1809) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1809 :=
  ⟨0, 0, 28, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1810 (h0 : 0 < 1810) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1810 :=
  ⟨0, 1, 28, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1811 (h0 : 0 < 1811) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1811 :=
  ⟨0, 0, 17, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1812 (h0 : 0 < 1812) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1812 :=
  ⟨0, 1, 17, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1813 (h0 : 0 < 1813) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1813 :=
  ⟨0, 2, 28, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1814 (h0 : 0 < 1814) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1814 :=
  ⟨0, 0, 7, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1815 (h0 : 0 < 1815) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1815 :=
  ⟨0, 1, 7, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1816 (h0 : 0 < 1816) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1816 :=
  ⟨1, 1, 14, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1817 (h0 : 0 < 1817) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1817 :=
  ⟨0, 4, 6, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1818 (h0 : 0 < 1818) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1818 :=
  ⟨0, 2, 7, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1819 (h0 : 0 < 1819) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1819 :=
  ⟨0, 0, 27, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1820 (h0 : 0 < 1820) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1820 :=
  ⟨0, 1, 27, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1821 (h0 : 0 < 1821) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1821 :=
  ⟨1, 2, 12, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1822 (h0 : 0 < 1822) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1822 :=
  ⟨0, 4, 19, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1823 (h0 : 0 < 1823) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1823 :=
  ⟨0, 2, 27, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1824 (h0 : 0 < 1824) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1824 :=
  ⟨2, 0, 7, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1825 (h0 : 0 < 1825) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1825 :=
  ⟨0, 4, 28, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1826 (h0 : 0 < 1826) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1826 :=
  ⟨0, 0, 12, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1827 (h0 : 0 < 1827) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1827 :=
  ⟨0, 1, 12, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1828 (h0 : 0 < 1828) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1828 :=
  ⟨0, 3, 27, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1829 (h0 : 0 < 1829) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1829 :=
  ⟨0, 0, 8, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1830 (h0 : 0 < 1830) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1830 :=
  ⟨0, 1, 8, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1831 (h0 : 0 < 1831) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1831 :=
  ⟨0, 5, 19, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1832 (h0 : 0 < 1832) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1832 :=
  ⟨1, 0, 4, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1833 (h0 : 0 < 1833) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1833 :=
  ⟨0, 0, 26, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1834 (h0 : 0 < 1834) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1834 :=
  ⟨0, 1, 26, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1835 (h0 : 0 < 1835) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1835 :=
  ⟨0, 3, 12, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1836 (h0 : 0 < 1836) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1836 :=
  ⟨0, 5, 17, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1837 (h0 : 0 < 1837) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1837 :=
  ⟨0, 2, 26, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1838 (h0 : 0 < 1838) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1838 :=
  ⟨0, 3, 8, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1839 (h0 : 0 < 1839) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1839 :=
  ⟨0, 5, 7, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1840 (h0 : 0 < 1840) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1840 :=
  ⟨1, 1, 13, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1841 (h0 : 0 < 1841) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1841 :=
  ⟨0, 12, 20, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1842 (h0 : 0 < 1842) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1842 :=
  ⟨0, 3, 26, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1843 (h0 : 0 < 1843) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1843 :=
  ⟨0, 11, 11, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1844 (h0 : 0 < 1844) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1844 :=
  ⟨0, 5, 27, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1845 (h0 : 0 < 1845) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1845 :=
  ⟨0, 0, 20, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1846 (h0 : 0 < 1846) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1846 :=
  ⟨0, 0, 9, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1847 (h0 : 0 < 1847) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1847 :=
  ⟨0, 1, 9, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1848 (h0 : 0 < 1848) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1848 :=
  ⟨1, 0, 10, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1849 (h0 : 0 < 1849) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1849 :=
  ⟨0, 2, 20, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1850 (h0 : 0 < 1850) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1850 :=
  ⟨0, 0, 0, 43, by norm_num, by norm_num, by norm_num⟩

private theorem block_1701_1725 (n : ℕ) (hlo : 1701 ≤ n) (hhi : n ≤ 1725) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
  · exact exists_1701 h0
  · exact exists_1702 h0
  · exact exists_1703 h0
  · exact exists_1704 h0
  · exact exists_1705 h0
  · exact exists_1706 h0
  · exact exists_1707 h0
  · exact exists_1708 h0
  · exact exists_1709 h0
  · exact exists_1710 h0
  · exact exists_1711 h0
  · exact exists_1712 h0
  · exact exists_1713 h0
  · exact exists_1714 h0
  · exact exists_1715 h0
  · exact exists_1716 h0
  · exact exists_1717 h0
  · exact exists_1718 h0
  · exact exists_1719 h0
  · exact exists_1720 h0
  · exact exists_1721 h0
  · exact exists_1722 h0
  · exact exists_1723 h0
  · exact exists_1724 h0
  · exact exists_1725 h0
private theorem block_1726_1750 (n : ℕ) (hlo : 1726 ≤ n) (hhi : n ≤ 1750) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
  · exact exists_1726 h0
  · exact exists_1727 h0
  · exact exists_1728 h0
  · exact exists_1729 h0
  · exact exists_1730 h0
  · exact exists_1731 h0
  · exact exists_1732 h0
  · exact exists_1733 h0
  · exact exists_1734 h0
  · exact exists_1735 h0
  · exact exists_1736 h0
  · exact exists_1737 h0
  · exact exists_1738 h0
  · exact exists_1739 h0
  · exact exists_1740 h0
  · exact exists_1741 h0
  · exact exists_1742 h0
  · exact exists_1743 h0
  · exact exists_1744 h0
  · exact exists_1745 h0
  · exact exists_1746 h0
  · exact exists_1747 h0
  · exact exists_1748 h0
  · exact exists_1749 h0
  · exact exists_1750 h0
private theorem block_1751_1775 (n : ℕ) (hlo : 1751 ≤ n) (hhi : n ≤ 1775) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
  · exact exists_1751 h0
  · exact exists_1752 h0
  · exact exists_1753 h0
  · exact exists_1754 h0
  · exact exists_1755 h0
  · exact exists_1756 h0
  · exact exists_1757 h0
  · exact exists_1758 h0
  · exact exists_1759 h0
  · exact exists_1760 h0
  · exact exists_1761 h0
  · exact exists_1762 h0
  · exact exists_1763 h0
  · exact exists_1764 h0
  · exact exists_1765 h0
  · exact exists_1766 h0
  · exact exists_1767 h0
  · exact exists_1768 h0
  · exact exists_1769 h0
  · exact exists_1770 h0
  · exact exists_1771 h0
  · exact exists_1772 h0
  · exact exists_1773 h0
  · exact exists_1774 h0
  · exact exists_1775 h0
private theorem block_1776_1800 (n : ℕ) (hlo : 1776 ≤ n) (hhi : n ≤ 1800) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
  · exact exists_1776 h0
  · exact exists_1777 h0
  · exact exists_1778 h0
  · exact exists_1779 h0
  · exact exists_1780 h0
  · exact exists_1781 h0
  · exact exists_1782 h0
  · exact exists_1783 h0
  · exact exists_1784 h0
  · exact exists_1785 h0
  · exact exists_1786 h0
  · exact exists_1787 h0
  · exact exists_1788 h0
  · exact exists_1789 h0
  · exact exists_1790 h0
  · exact exists_1791 h0
  · exact exists_1792 h0
  · exact exists_1793 h0
  · exact exists_1794 h0
  · exact exists_1795 h0
  · exact exists_1796 h0
  · exact exists_1797 h0
  · exact exists_1798 h0
  · exact exists_1799 h0
  · exact exists_1800 h0
private theorem block_1801_1825 (n : ℕ) (hlo : 1801 ≤ n) (hhi : n ≤ 1825) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
  · exact exists_1801 h0
  · exact exists_1802 h0
  · exact exists_1803 h0
  · exact exists_1804 h0
  · exact exists_1805 h0
  · exact exists_1806 h0
  · exact exists_1807 h0
  · exact exists_1808 h0
  · exact exists_1809 h0
  · exact exists_1810 h0
  · exact exists_1811 h0
  · exact exists_1812 h0
  · exact exists_1813 h0
  · exact exists_1814 h0
  · exact exists_1815 h0
  · exact exists_1816 h0
  · exact exists_1817 h0
  · exact exists_1818 h0
  · exact exists_1819 h0
  · exact exists_1820 h0
  · exact exists_1821 h0
  · exact exists_1822 h0
  · exact exists_1823 h0
  · exact exists_1824 h0
  · exact exists_1825 h0
private theorem block_1826_1850 (n : ℕ) (hlo : 1826 ≤ n) (hhi : n ≤ 1850) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
  · exact exists_1826 h0
  · exact exists_1827 h0
  · exact exists_1828 h0
  · exact exists_1829 h0
  · exact exists_1830 h0
  · exact exists_1831 h0
  · exact exists_1832 h0
  · exact exists_1833 h0
  · exact exists_1834 h0
  · exact exists_1835 h0
  · exact exists_1836 h0
  · exact exists_1837 h0
  · exact exists_1838 h0
  · exact exists_1839 h0
  · exact exists_1840 h0
  · exact exists_1841 h0
  · exact exists_1842 h0
  · exact exists_1843 h0
  · exact exists_1844 h0
  · exact exists_1845 h0
  · exact exists_1846 h0
  · exact exists_1847 h0
  · exact exists_1848 h0
  · exact exists_1849 h0
  · exact exists_1850 h0

private theorem of_range (n : ℕ) (hlo : 1701 ≤ n) (hN : n ≤ 1850) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  rcases Nat.lt_or_ge n 1726 with h1726 | h1726
  · exact block_1701_1725 n hlo (Nat.lt_succ_iff.mp h1726) h0
  rcases Nat.lt_or_ge n 1751 with h1751 | h1751
  · exact block_1726_1750 n h1726 (Nat.lt_succ_iff.mp h1751) h0
  rcases Nat.lt_or_ge n 1776 with h1776 | h1776
  · exact block_1751_1775 n h1751 (Nat.lt_succ_iff.mp h1776) h0
  rcases Nat.lt_or_ge n 1801 with h1801 | h1801
  · exact block_1776_1800 n h1776 (Nat.lt_succ_iff.mp h1801) h0
  rcases Nat.lt_or_ge n 1826 with h1826 | h1826
  · exact block_1801_1825 n h1801 (Nat.lt_succ_iff.mp h1826) h0
  exact block_1826_1850 n h1826 hN h0

def H1 : Prop := ∀ n : ℕ, 1700 < n → n ≤ 1850 → 0 < n → ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 1850 < n → 0 < n → ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1701 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1850
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
