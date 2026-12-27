import OMAReductions.R_oeis_a254041_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a254041.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1800 (cases in [1651, 1800]). -/

namespace OMA.R_oeis_a254041_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a254041

private theorem exists_1651 (h4 : 4 < 1651) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1651 :=
  ⟨43, 3259, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1652 (h4 : 4 < 1652) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1652 :=
  ⟨47, 3257, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1653 (h4 : 4 < 1653) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1653 :=
  ⟨5, 3301, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1654 (h4 : 4 < 1654) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1654 :=
  ⟨7, 3301, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1655 (h4 : 4 < 1655) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1655 :=
  ⟨53, 3257, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1656 (h4 : 4 < 1656) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1656 :=
  ⟨5, 3307, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1657 (h4 : 4 < 1657) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1657 :=
  ⟨7, 3307, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1658 (h4 : 4 < 1658) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1658 :=
  ⟨59, 3257, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1659 (h4 : 4 < 1659) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1659 :=
  ⟨5, 3313, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1660 (h4 : 4 < 1660) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1660 :=
  ⟨7, 3313, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1661 (h4 : 4 < 1661) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1661 :=
  ⟨113, 3209, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1662 (h4 : 4 < 1662) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1662 :=
  ⟨5, 3319, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1663 (h4 : 4 < 1663) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1663 :=
  ⟨7, 3319, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1664 (h4 : 4 < 1664) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1664 :=
  ⟨5, 3323, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1665 (h4 : 4 < 1665) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1665 :=
  ⟨7, 3323, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1666 (h4 : 4 < 1666) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1666 :=
  ⟨13, 3319, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1667 (h4 : 4 < 1667) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1667 :=
  ⟨5, 3329, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1668 (h4 : 4 < 1668) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1668 :=
  ⟨7, 3329, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1669 (h4 : 4 < 1669) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1669 :=
  ⟨19, 3319, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1670 (h4 : 4 < 1670) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1670 :=
  ⟨11, 3329, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1671 (h4 : 4 < 1671) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1671 :=
  ⟨13, 3329, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1672 (h4 : 4 < 1672) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1672 :=
  ⟨31, 3313, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1673 (h4 : 4 < 1673) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1673 :=
  ⟨17, 3329, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1674 (h4 : 4 < 1674) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1674 :=
  ⟨19, 3329, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1675 (h4 : 4 < 1675) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1675 :=
  ⟨31, 3319, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1676 (h4 : 4 < 1676) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1676 :=
  ⟨23, 3329, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1677 (h4 : 4 < 1677) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1677 :=
  ⟨31, 3323, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1678 (h4 : 4 < 1678) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1678 :=
  ⟨37, 3319, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1679 (h4 : 4 < 1679) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1679 :=
  ⟨29, 3329, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1680 (h4 : 4 < 1680) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1680 :=
  ⟨31, 3329, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1681 (h4 : 4 < 1681) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1681 :=
  ⟨43, 3319, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1682 (h4 : 4 < 1682) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1682 :=
  ⟨41, 3323, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1683 (h4 : 4 < 1683) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1683 :=
  ⟨37, 3329, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1684 (h4 : 4 < 1684) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1684 :=
  ⟨61, 3307, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1685 (h4 : 4 < 1685) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1685 :=
  ⟨41, 3329, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1686 (h4 : 4 < 1686) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1686 :=
  ⟨43, 3329, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1687 (h4 : 4 < 1687) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1687 :=
  ⟨61, 3313, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1688 (h4 : 4 < 1688) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1688 :=
  ⟨47, 3329, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1689 (h4 : 4 < 1689) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1689 :=
  ⟨59, 3319, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1690 (h4 : 4 < 1690) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1690 :=
  ⟨61, 3319, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1691 (h4 : 4 < 1691) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1691 :=
  ⟨53, 3329, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1692 (h4 : 4 < 1692) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1692 :=
  ⟨61, 3323, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1693 (h4 : 4 < 1693) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1693 :=
  ⟨67, 3319, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1694 (h4 : 4 < 1694) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1694 :=
  ⟨59, 3329, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1695 (h4 : 4 < 1695) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1695 :=
  ⟨61, 3329, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1696 (h4 : 4 < 1696) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1696 :=
  ⟨73, 3319, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1697 (h4 : 4 < 1697) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1697 :=
  ⟨137, 3257, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1698 (h4 : 4 < 1698) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1698 :=
  ⟨67, 3329, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1699 (h4 : 4 < 1699) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1699 :=
  ⟨79, 3319, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1700 (h4 : 4 < 1700) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1700 :=
  ⟨191, 3209, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1701 (h4 : 4 < 1701) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1701 :=
  ⟨73, 3329, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1702 (h4 : 4 < 1702) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1702 :=
  ⟨97, 3307, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1703 (h4 : 4 < 1703) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1703 :=
  ⟨83, 3323, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1704 (h4 : 4 < 1704) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1704 :=
  ⟨79, 3329, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1705 (h4 : 4 < 1705) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1705 :=
  ⟨97, 3313, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1706 (h4 : 4 < 1706) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1706 :=
  ⟨5, 3407, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1707 (h4 : 4 < 1707) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1707 :=
  ⟨7, 3407, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1708 (h4 : 4 < 1708) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1708 :=
  ⟨97, 3319, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1709 (h4 : 4 < 1709) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1709 :=
  ⟨5, 3413, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1710 (h4 : 4 < 1710) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1710 :=
  ⟨7, 3413, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1711 (h4 : 4 < 1711) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1711 :=
  ⟨103, 3319, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1712 (h4 : 4 < 1712) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1712 :=
  ⟨11, 3413, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1713 (h4 : 4 < 1713) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1713 :=
  ⟨13, 3413, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1714 (h4 : 4 < 1714) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1714 :=
  ⟨109, 3319, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1715 (h4 : 4 < 1715) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1715 :=
  ⟨17, 3413, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1716 (h4 : 4 < 1716) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1716 :=
  ⟨19, 3413, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1717 (h4 : 4 < 1717) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1717 :=
  ⟨271, 3163, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1718 (h4 : 4 < 1718) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1718 :=
  ⟨23, 3413, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1719 (h4 : 4 < 1719) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1719 :=
  ⟨31, 3407, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1720 (h4 : 4 < 1720) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1720 :=
  ⟨271, 3169, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1721 (h4 : 4 < 1721) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1721 :=
  ⟨29, 3413, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1722 (h4 : 4 < 1722) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1722 :=
  ⟨31, 3413, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1723 (h4 : 4 < 1723) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1723 :=
  ⟨193, 3253, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1724 (h4 : 4 < 1724) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1724 :=
  ⟨41, 3407, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1725 (h4 : 4 < 1725) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1725 :=
  ⟨37, 3413, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1726 (h4 : 4 < 1726) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1726 :=
  ⟨151, 3301, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1727 (h4 : 4 < 1727) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1727 :=
  ⟨41, 3413, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1728 (h4 : 4 < 1728) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1728 :=
  ⟨43, 3413, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1729 (h4 : 4 < 1729) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1729 :=
  ⟨151, 3307, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1730 (h4 : 4 < 1730) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1730 :=
  ⟨47, 3413, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1731 (h4 : 4 < 1731) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1731 :=
  ⟨5, 3457, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1732 (h4 : 4 < 1732) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1732 :=
  ⟨7, 3457, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1733 (h4 : 4 < 1733) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1733 :=
  ⟨5, 3461, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1734 (h4 : 4 < 1734) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1734 :=
  ⟨5, 3463, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1735 (h4 : 4 < 1735) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1735 :=
  ⟨7, 3463, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1736 (h4 : 4 < 1736) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1736 :=
  ⟨5, 3467, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1737 (h4 : 4 < 1737) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1737 :=
  ⟨5, 3469, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1738 (h4 : 4 < 1738) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1738 :=
  ⟨7, 3469, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1739 (h4 : 4 < 1739) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1739 :=
  ⟨11, 3467, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1740 (h4 : 4 < 1740) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1740 :=
  ⟨11, 3469, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1741 (h4 : 4 < 1741) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1741 :=
  ⟨13, 3469, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1742 (h4 : 4 < 1742) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1742 :=
  ⟨17, 3467, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1743 (h4 : 4 < 1743) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1743 :=
  ⟨17, 3469, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1744 (h4 : 4 < 1744) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1744 :=
  ⟨19, 3469, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1745 (h4 : 4 < 1745) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1745 :=
  ⟨23, 3467, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1746 (h4 : 4 < 1746) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1746 :=
  ⟨23, 3469, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1747 (h4 : 4 < 1747) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1747 :=
  ⟨31, 3463, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1748 (h4 : 4 < 1748) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1748 :=
  ⟨29, 3467, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1749 (h4 : 4 < 1749) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1749 :=
  ⟨29, 3469, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1750 (h4 : 4 < 1750) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1750 :=
  ⟨31, 3469, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1751 (h4 : 4 < 1751) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1751 :=
  ⟨41, 3461, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1752 (h4 : 4 < 1752) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1752 :=
  ⟨37, 3467, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1753 (h4 : 4 < 1753) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1753 :=
  ⟨37, 3469, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1754 (h4 : 4 < 1754) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1754 :=
  ⟨41, 3467, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1755 (h4 : 4 < 1755) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1755 :=
  ⟨41, 3469, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1756 (h4 : 4 < 1756) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1756 :=
  ⟨43, 3469, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1757 (h4 : 4 < 1757) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1757 :=
  ⟨47, 3467, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1758 (h4 : 4 < 1758) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1758 :=
  ⟨5, 3511, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1759 (h4 : 4 < 1759) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1759 :=
  ⟨7, 3511, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1760 (h4 : 4 < 1760) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1760 :=
  ⟨53, 3467, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1761 (h4 : 4 < 1761) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1761 :=
  ⟨5, 3517, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1762 (h4 : 4 < 1762) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1762 :=
  ⟨7, 3517, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1763 (h4 : 4 < 1763) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1763 :=
  ⟨59, 3467, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1764 (h4 : 4 < 1764) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1764 :=
  ⟨11, 3517, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1765 (h4 : 4 < 1765) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1765 :=
  ⟨13, 3517, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1766 (h4 : 4 < 1766) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1766 :=
  ⟨5, 3527, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1767 (h4 : 4 < 1767) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1767 :=
  ⟨7, 3527, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1768 (h4 : 4 < 1768) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1768 :=
  ⟨19, 3517, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1769 (h4 : 4 < 1769) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1769 :=
  ⟨5, 3533, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1770 (h4 : 4 < 1770) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1770 :=
  ⟨7, 3533, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1771 (h4 : 4 < 1771) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1771 :=
  ⟨31, 3511, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1772 (h4 : 4 < 1772) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1772 :=
  ⟨5, 3539, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1773 (h4 : 4 < 1773) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1773 :=
  ⟨5, 3541, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1774 (h4 : 4 < 1774) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1774 :=
  ⟨7, 3541, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1775 (h4 : 4 < 1775) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1775 :=
  ⟨11, 3539, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1776 (h4 : 4 < 1776) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1776 :=
  ⟨5, 3547, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1777 (h4 : 4 < 1777) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1777 :=
  ⟨7, 3547, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1778 (h4 : 4 < 1778) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1778 :=
  ⟨17, 3539, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1779 (h4 : 4 < 1779) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1779 :=
  ⟨11, 3547, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1780 (h4 : 4 < 1780) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1780 :=
  ⟨13, 3547, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1781 (h4 : 4 < 1781) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1781 :=
  ⟨23, 3539, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1782 (h4 : 4 < 1782) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1782 :=
  ⟨17, 3547, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1783 (h4 : 4 < 1783) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1783 :=
  ⟨19, 3547, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1784 (h4 : 4 < 1784) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1784 :=
  ⟨29, 3539, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1785 (h4 : 4 < 1785) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1785 :=
  ⟨23, 3547, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1786 (h4 : 4 < 1786) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1786 :=
  ⟨31, 3541, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1787 (h4 : 4 < 1787) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1787 :=
  ⟨41, 3533, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1788 (h4 : 4 < 1788) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1788 :=
  ⟨29, 3547, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1789 (h4 : 4 < 1789) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1789 :=
  ⟨31, 3547, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1790 (h4 : 4 < 1790) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1790 :=
  ⟨41, 3539, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1791 (h4 : 4 < 1791) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1791 :=
  ⟨41, 3541, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1792 (h4 : 4 < 1792) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1792 :=
  ⟨37, 3547, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1793 (h4 : 4 < 1793) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1793 :=
  ⟨47, 3539, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1794 (h4 : 4 < 1794) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1794 :=
  ⟨41, 3547, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1795 (h4 : 4 < 1795) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1795 :=
  ⟨43, 3547, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1796 (h4 : 4 < 1796) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1796 :=
  ⟨53, 3539, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1797 (h4 : 4 < 1797) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1797 :=
  ⟨47, 3547, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1798 (h4 : 4 < 1798) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1798 :=
  ⟨79, 3517, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1799 (h4 : 4 < 1799) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1799 :=
  ⟨59, 3539, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1800 (h4 : 4 < 1800) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1800 :=
  ⟨53, 3547, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩

private theorem block_1651_1675 (n : ℕ) (hlo : 1651 ≤ n) (hhi : n ≤ 1675) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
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
private theorem block_1676_1700 (n : ℕ) (hlo : 1676 ≤ n) (hhi : n ≤ 1700) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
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
private theorem block_1701_1725 (n : ℕ) (hlo : 1701 ≤ n) (hhi : n ≤ 1725) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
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
private theorem block_1726_1750 (n : ℕ) (hlo : 1726 ≤ n) (hhi : n ≤ 1750) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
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
private theorem block_1751_1775 (n : ℕ) (hlo : 1751 ≤ n) (hhi : n ≤ 1775) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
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
private theorem block_1776_1800 (n : ℕ) (hlo : 1776 ≤ n) (hhi : n ≤ 1800) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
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

private theorem of_range (n : ℕ) (hlo : 1651 ≤ n) (hN : n ≤ 1800) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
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

def H1 : Prop := ∀ n : ℕ, 1650 < n → n ≤ 1800 → 4 < n → ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n

def H2 : Prop := ∀ n : ℕ, 1800 < n → 4 < n → ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1651 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a254041_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1800
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a254041_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
