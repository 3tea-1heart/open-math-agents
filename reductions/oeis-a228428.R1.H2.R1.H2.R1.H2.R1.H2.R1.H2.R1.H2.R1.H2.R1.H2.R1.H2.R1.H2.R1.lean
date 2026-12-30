import OMAReductions.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a228428.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1800 (cases in [1651, 1800]). -/

namespace OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a228428

private theorem exists_1651 (h1 : 1 < 1651) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1651 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 1643, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 1643 = 132196861 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1652 (h1 : 1 < 1652) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1652 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1646, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1646 = 132678937 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1653 (h1 : 1 < 1653) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1653 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 1645, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 1645 = 132518989 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1654 (h1 : 1 < 1654) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1654 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨26, 1628, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 26 + polygonal 100 1628 = 129822223 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1655 (h1 : 1 < 1655) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1655 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨72, 1583, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 72 + polygonal 100 1583 = 122960581 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1656 (h1 : 1 < 1656) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1656 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1649, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1649 = 133163741 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1657 (h1 : 1 < 1657) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1657 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1653, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1653 = 133809283 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1658 (h1 : 1 < 1658) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1658 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1648, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1648 = 133004567 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1659 (h1 : 1 < 1659) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1659 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1655, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1655 = 134133371 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1660 (h1 : 1 < 1660) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1660 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1653, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1653 = 133810741 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1661 (h1 : 1 < 1661) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1661 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨21, 1640, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 21 + polygonal 100 1640 = 131732071 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1662 (h1 : 1 < 1662) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1662 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1660, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1660 = 134944819 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1663 (h1 : 1 < 1663) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1663 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1659, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1659 = 134782723 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1664 (h1 : 1 < 1664) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1664 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1654, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1654 = 133975067 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1665 (h1 : 1 < 1665) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1665 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1649, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1649 = 133173353 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1666 (h1 : 1 < 1666) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1666 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨26, 1640, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 26 + polygonal 100 1640 = 131743231 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1667 (h1 : 1 < 1667) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1667 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨73, 1594, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 73 + polygonal 100 1594 = 124679441 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1668 (h1 : 1 < 1668) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1668 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 1657, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 1657 = 134462611 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1669 (h1 : 1 < 1669) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1669 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1668, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1668 = 136248913 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1670 (h1 : 1 < 1670) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1670 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1667, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1667 = 136085839 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1671 (h1 : 1 < 1671) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1671 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨20, 1651, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 20 + polygonal 100 1651 = 133503451 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1672 (h1 : 1 < 1672) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1672 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1669, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1669 = 136412671 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1673 (h1 : 1 < 1673) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1673 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨73, 1600, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 73 + polygonal 100 1600 = 125618189 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1674 (h1 : 1 < 1674) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1674 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨70, 1604, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 70 + polygonal 100 1604 = 126225317 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1675 (h1 : 1 < 1675) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1675 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1671, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1671 = 136740187 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1676 (h1 : 1 < 1676) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1676 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨15, 1661, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 15 + polygonal 100 1661 = 135117601 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1677 (h1 : 1 < 1677) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1677 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1661, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1661 = 135119057 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1678 (h1 : 1 < 1678) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1678 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1672, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1672 = 136904821 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1679 (h1 : 1 < 1679) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1679 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 1670, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 1670 = 136579441 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1680 (h1 : 1 < 1680) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1680 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨47, 1633, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 47 + polygonal 100 1633 = 130694281 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1681 (h1 : 1 < 1681) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1681 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1669, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1669 = 136418791 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1682 (h1 : 1 < 1682) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1682 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1676, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1676 = 137560837 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1683 (h1 : 1 < 1683) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1683 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨20, 1663, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 20 + polygonal 100 1663 = 135451507 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1684 (h1 : 1 < 1684) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1684 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 1665, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 1665 = 135775711 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1685 (h1 : 1 < 1685) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1685 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 1676, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 1676 = 137562877 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1686 (h1 : 1 < 1686) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1686 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨26, 1660, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 26 + polygonal 100 1660 = 134976271 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1687 (h1 : 1 < 1687) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1687 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 1678, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 1678 = 137891473 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1688 (h1 : 1 < 1688) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1688 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 1669, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 1669 = 136428983 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1689 (h1 : 1 < 1689) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1689 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1685, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1685 = 139041731 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1690 (h1 : 1 < 1690) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1690 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1683, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1683 = 138713221 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1691 (h1 : 1 < 1691) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1691 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1687, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1687 = 139372091 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1692 (h1 : 1 < 1692) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1692 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨34, 1658, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 34 + polygonal 100 1658 = 134674103 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1693 (h1 : 1 < 1693) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1693 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 1688, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 1688 = 139537807 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1694 (h1 : 1 < 1694) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1694 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨51, 1643, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 51 + polygonal 100 1643 = 132317863 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1695 (h1 : 1 < 1695) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1695 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨53, 1642, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 53 + polygonal 100 1642 = 132166939 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1696 (h1 : 1 < 1696) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1696 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 1677, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 1677 = 137740231 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1697 (h1 : 1 < 1697) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1697 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨64, 1633, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 64 + polygonal 100 1633 = 130784993 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1698 (h1 : 1 < 1698) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1698 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 1687, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 1687 = 139376851 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1699 (h1 : 1 < 1699) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1699 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1683, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1683 = 138722833 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1700 (h1 : 1 < 1700) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1700 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1697, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1697 = 141029479 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1701 (h1 : 1 < 1701) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1701 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1697, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1697 = 141029771 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1702 (h1 : 1 < 1702) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1702 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 1684, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 1684 = 138890971 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1703 (h1 : 1 < 1703) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1703 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1702, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1702 = 141861701 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1704 (h1 : 1 < 1704) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1704 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1690, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1690 = 139876621 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1705 (h1 : 1 < 1705) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1705 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1704, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1704 = 142195393 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1706 (h1 : 1 < 1706) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1706 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1703, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1703 = 142028791 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1707 (h1 : 1 < 1707) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1707 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨17, 1690, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 17 + polygonal 100 1690 = 139880989 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1708 (h1 : 1 < 1708) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1708 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1698, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1698 = 141199867 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1709 (h1 : 1 < 1709) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1709 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1708, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1708 = 142863953 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1710 (h1 : 1 < 1710) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1710 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 1699, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 1699 = 141367243 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1711 (h1 : 1 < 1711) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1711 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1707, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1707 = 142697251 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1712 (h1 : 1 < 1712) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1712 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 1694, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 1694 = 140545711 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1713 (h1 : 1 < 1713) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1713 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 1705, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 1705 = 142365109 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1714 (h1 : 1 < 1714) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1714 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1708, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1708 = 142865413 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1715 (h1 : 1 < 1715) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1715 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1703, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1703 = 142034911 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1716 (h1 : 1 < 1716) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1716 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1706, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1706 = 142533851 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1717 (h1 : 1 < 1717) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1717 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 1708, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 1708 = 142867453 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1718 (h1 : 1 < 1718) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1718 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨15, 1703, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 15 + polygonal 100 1703 = 142038697 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1719 (h1 : 1 < 1719) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1719 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 1714, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 1714 = 143870707 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1720 (h1 : 1 < 1720) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1720 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1718, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1718 = 144542311 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1721 (h1 : 1 < 1721) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1721 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨45, 1676, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 45 + polygonal 100 1676 = 137655451 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1722 (h1 : 1 < 1722) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1722 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 1711, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 1711 = 143371747 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1723 (h1 : 1 < 1723) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1723 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨25, 1698, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 25 + polygonal 100 1698 = 141224617 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1724 (h1 : 1 < 1724) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1724 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1717, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1717 = 144375989 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1725 (h1 : 1 < 1725) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1725 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 1717, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 1717 = 144376669 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1726 (h1 : 1 < 1726) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1726 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1723, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1723 = 145385311 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1727 (h1 : 1 < 1727) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1727 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨36, 1691, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 36 + polygonal 100 1691 = 140094547 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1728 (h1 : 1 < 1728) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1728 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1714, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1714 = 143878573 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1729 (h1 : 1 < 1729) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1729 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1725, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1725 = 145723411 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1730 (h1 : 1 < 1730) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1730 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1723, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1723 = 145387061 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1731 (h1 : 1 < 1731) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1731 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1730, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1730 = 146569061 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1732 (h1 : 1 < 1732) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1732 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1725, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1725 = 145724869 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1733 (h1 : 1 < 1733) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1733 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨13, 1720, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 13 + polygonal 100 1720 = 144886619 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1734 (h1 : 1 < 1734) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1734 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 1723, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 1723 = 145390363 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1735 (h1 : 1 < 1735) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1735 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1723, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1723 = 145391431 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1736 (h1 : 1 < 1736) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1736 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1726, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1726 = 145896251 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1737 (h1 : 1 < 1737) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1737 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨28, 1709, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 28 + polygonal 100 1709 = 143068031 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1738 (h1 : 1 < 1738) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1738 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 1720, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 1720 = 144893899 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1739 (h1 : 1 < 1739) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1739 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨49, 1690, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 49 + polygonal 100 1690 = 139981901 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1740 (h1 : 1 < 1740) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1740 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1726, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1726 = 145900717 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1741 (h1 : 1 < 1741) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1741 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1740, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1740 = 148268881 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1742 (h1 : 1 < 1742) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1742 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1736, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1736 = 147589237 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1743 (h1 : 1 < 1743) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1743 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨61, 1682, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 61 + polygonal 100 1682 = 138723911 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1744 (h1 : 1 < 1744) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1744 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1737, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1737 = 147759949 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1745 (h1 : 1 < 1745) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1745 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1744, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1744 = 148951553 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1746 (h1 : 1 < 1746) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1746 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1744, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1744 = 148951651 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1747 (h1 : 1 < 1747) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1747 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1743, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1743 = 148781323 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1748 (h1 : 1 < 1748) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1748 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 1730, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 1730 = 146583919 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1749 (h1 : 1 < 1749) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1749 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 1744, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 1744 = 148952527 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1750 (h1 : 1 < 1750) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1750 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 1731, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 1731 = 146755207 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1751 (h1 : 1 < 1751) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1751 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨25, 1726, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 25 + polygonal 100 1726 = 145921001 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1752 (h1 : 1 < 1752) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1752 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1750, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1750 = 149978599 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1753 (h1 : 1 < 1753) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1753 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1752, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1752 = 150321601 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1754 (h1 : 1 < 1754) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1754 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1744, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1744 = 148955927 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1755 (h1 : 1 < 1755) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1755 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨41, 1714, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 41 + polygonal 100 1714 = 143949313 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1756 (h1 : 1 < 1756) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1756 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1742, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1742 = 148618861 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1757 (h1 : 1 < 1757) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1757 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨24, 1733, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 24 + polygonal 100 1733 = 147104773 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1758 (h1 : 1 < 1758) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1758 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1744, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1744 = 148960393 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1759 (h1 : 1 < 1759) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1759 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨17, 1742, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 17 + polygonal 100 1742 = 148623229 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1760 (h1 : 1 < 1760) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1760 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨46, 1714, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 46 + polygonal 100 1714 = 143970173 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1761 (h1 : 1 < 1761) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1761 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨13, 1748, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 13 + polygonal 100 1748 = 149643371 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1762 (h1 : 1 < 1762) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1762 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1759, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1759 = 151525831 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1763 (h1 : 1 < 1763) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1763 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1762, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1762 = 152042981 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1764 (h1 : 1 < 1764) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1764 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1762, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1762 = 152043079 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1765 (h1 : 1 < 1765) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1765 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1764, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1764 = 152388433 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1766 (h1 : 1 < 1766) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1766 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 1747, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 1747 = 149481191 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1767 (h1 : 1 < 1767) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1767 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1763, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1763 = 152216243 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1768 (h1 : 1 < 1768) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1768 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨30, 1738, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 30 + polygonal 100 1738 = 147970357 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1769 (h1 : 1 < 1769) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1769 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1757, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1757 = 151187479 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1770 (h1 : 1 < 1770) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1770 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1763, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1763 = 152217701 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1771 (h1 : 1 < 1771) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1771 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨17, 1754, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 17 + polygonal 100 1754 = 150678301 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1772 (h1 : 1 < 1772) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1772 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1765, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1765 = 152563349 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1773 (h1 : 1 < 1773) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1773 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨53, 1720, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 53 + polygonal 100 1720 = 145012759 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1774 (h1 : 1 < 1774) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1774 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1767, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1767 = 152909389 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1775 (h1 : 1 < 1775) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1775 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1763, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1763 = 152222071 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1776 (h1 : 1 < 1776) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1776 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1769, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1769 = 153255821 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1777 (h1 : 1 < 1777) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1777 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1776, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1776 = 154469377 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1778 (h1 : 1 < 1778) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1778 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 1760, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 1760 = 151712779 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1779 (h1 : 1 < 1779) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1779 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1775, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1775 = 154296011 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1780 (h1 : 1 < 1780) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1780 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 1762, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 1762 = 152057839 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1781 (h1 : 1 < 1781) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1781 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1780, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1780 = 155166161 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1782 (h1 : 1 < 1782) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1782 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1768, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1768 = 153089353 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1783 (h1 : 1 < 1783) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1783 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1782, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1782 = 155515141 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1784 (h1 : 1 < 1784) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1784 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1774, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1774 = 154125947 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1785 (h1 : 1 < 1785) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1785 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨13, 1772, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 13 + polygonal 100 1772 = 153781739 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1786 (h1 : 1 < 1786) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1786 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1772, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1772 = 153783001 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1787 (h1 : 1 < 1787) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1787 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1786, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1786 = 156214277 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1788 (h1 : 1 < 1788) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1788 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨23, 1765, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 23 + polygonal 100 1765 = 152585869 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1789 (h1 : 1 < 1789) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1789 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 1784, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 1784 = 155865487 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1790 (h1 : 1 < 1790) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1790 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 1768, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 1768 = 153102941 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1791 (h1 : 1 < 1791) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1791 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 1786, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 1786 = 156215251 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1792 (h1 : 1 < 1792) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1792 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨26, 1766, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 26 + polygonal 100 1766 = 152765827 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1793 (h1 : 1 < 1793) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1793 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨28, 1765, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 28 + polygonal 100 1765 = 152597999 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1794 (h1 : 1 < 1794) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1794 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1787, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1787 = 156391349 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1795 (h1 : 1 < 1795) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1795 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1794, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1794 = 157617253 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1796 (h1 : 1 < 1796) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1796 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨27, 1769, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 27 + polygonal 100 1769 = 153287851 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1797 (h1 : 1 < 1797) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1797 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1796, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1796 = 157968977 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1798 (h1 : 1 < 1798) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1798 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1792, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1792 = 157267381 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1799 (h1 : 1 < 1799) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1799 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1783, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1783 = 155701433 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1800 (h1 : 1 < 1800) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1800 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 1778, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 1778 = 154840001 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num

private theorem block_1651_1675 (n : ℕ) (hlo : 1651 ≤ n) (hhi : n ≤ 1675) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_1651 h0
  · exact exists_1652 h0
  · exact exists_1653 h0
  · exact exists_1654 h0
  · exact exists_1655 h0
  · exact exists_1656 h0
  · exact exists_1657 h0
  · exact exists_1658 h0
  · exact exists_1659 h0
  · exact exists_1660 h0
  · exact exists_1661 h0
  · exact exists_1662 h0
  · exact exists_1663 h0
  · exact exists_1664 h0
  · exact exists_1665 h0
  · exact exists_1666 h0
  · exact exists_1667 h0
  · exact exists_1668 h0
  · exact exists_1669 h0
  · exact exists_1670 h0
  · exact exists_1671 h0
  · exact exists_1672 h0
  · exact exists_1673 h0
  · exact exists_1674 h0
  · exact exists_1675 h0
private theorem block_1676_1700 (n : ℕ) (hlo : 1676 ≤ n) (hhi : n ≤ 1700) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_1676 h0
  · exact exists_1677 h0
  · exact exists_1678 h0
  · exact exists_1679 h0
  · exact exists_1680 h0
  · exact exists_1681 h0
  · exact exists_1682 h0
  · exact exists_1683 h0
  · exact exists_1684 h0
  · exact exists_1685 h0
  · exact exists_1686 h0
  · exact exists_1687 h0
  · exact exists_1688 h0
  · exact exists_1689 h0
  · exact exists_1690 h0
  · exact exists_1691 h0
  · exact exists_1692 h0
  · exact exists_1693 h0
  · exact exists_1694 h0
  · exact exists_1695 h0
  · exact exists_1696 h0
  · exact exists_1697 h0
  · exact exists_1698 h0
  · exact exists_1699 h0
  · exact exists_1700 h0
private theorem block_1701_1725 (n : ℕ) (hlo : 1701 ≤ n) (hhi : n ≤ 1725) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
private theorem block_1726_1750 (n : ℕ) (hlo : 1726 ≤ n) (hhi : n ≤ 1750) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
private theorem block_1751_1775 (n : ℕ) (hlo : 1751 ≤ n) (hhi : n ≤ 1775) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
private theorem block_1776_1800 (n : ℕ) (hlo : 1776 ≤ n) (hhi : n ≤ 1800) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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

private theorem of_range (n : ℕ) (hlo : 1651 ≤ n) (hN : n ≤ 1800) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  rcases Nat.lt_or_ge n 1676 with h1676 | h1676
  · exact block_1651_1675 n hlo (Nat.lt_succ_iff.mp h1676) h0
  rcases Nat.lt_or_ge n 1701 with h1701 | h1701
  · exact block_1676_1700 n h1676 (Nat.lt_succ_iff.mp h1701) h0
  rcases Nat.lt_or_ge n 1726 with h1726 | h1726
  · exact block_1701_1725 n h1701 (Nat.lt_succ_iff.mp h1726) h0
  rcases Nat.lt_or_ge n 1751 with h1751 | h1751
  · exact block_1726_1750 n h1726 (Nat.lt_succ_iff.mp h1751) h0
  rcases Nat.lt_or_ge n 1776 with h1776 | h1776
  · exact block_1751_1775 n h1751 (Nat.lt_succ_iff.mp h1776) h0
  exact block_1776_1800 n h1776 hN h0

def H1 : Prop := ∀ n : ℕ, 1650 < n → n ≤ 1800 → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime

def H2 : Prop := ∀ n : ℕ, 1800 < n → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1651 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1800
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
