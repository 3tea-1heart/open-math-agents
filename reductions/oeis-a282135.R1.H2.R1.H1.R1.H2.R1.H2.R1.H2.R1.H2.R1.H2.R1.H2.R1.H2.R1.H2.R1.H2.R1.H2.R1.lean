import OMAReductions.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282135.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1801 (cases in [1652, 1801]). -/

namespace OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1652 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1652 :=
  ⟨10, 1641, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1653 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1653 :=
  ⟨5, 1647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1654 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1654 :=
  ⟨6, 1647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1655 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1655 :=
  ⟨1, 1653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1656 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1656 :=
  ⟨1, 1654, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1657 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1657 :=
  ⟨2, 1654, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1658 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1658 :=
  ⟨1, 1656, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1659 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1659 :=
  ⟨2, 1656, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1660 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1660 :=
  ⟨3, 1656, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1661 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1661 :=
  ⟨6, 1654, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1662 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1662 :=
  ⟨5, 1656, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1663 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1663 :=
  ⟨6, 1656, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1664 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1664 :=
  ⟨7, 1656, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1665 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1665 :=
  ⟨10, 1654, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1666 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1666 :=
  ⟨11, 1654, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1667 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1667 :=
  ⟨10, 1656, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1668 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1668 :=
  ⟨11, 1656, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1669 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1669 :=
  ⟨1, 1667, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1670 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1670 :=
  ⟨2, 1667, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1671 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1671 :=
  ⟨3, 1667, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1672 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1672 :=
  ⟨17, 1654, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1673 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1673 :=
  ⟨5, 1667, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1674 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1674 :=
  ⟨1, 1672, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1675 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1675 :=
  ⟨2, 1672, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1676 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1676 :=
  ⟨3, 1672, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1677 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1677 :=
  ⟨23, 1653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1678 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1678 :=
  ⟨1, 1676, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1679 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1679 :=
  ⟨1, 1677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1680 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1680 :=
  ⟨2, 1677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1681 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1681 :=
  ⟨1, 1679, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1682 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1682 :=
  ⟨2, 1679, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1683 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1683 :=
  ⟨1, 1681, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1684 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1684 :=
  ⟨2, 1681, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1685 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1685 :=
  ⟨1, 1683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1686 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1686 :=
  ⟨2, 1683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1687 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1687 :=
  ⟨3, 1683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1688 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1688 :=
  ⟨6, 1681, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1689 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1689 :=
  ⟨5, 1683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1690 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1690 :=
  ⟨1, 1688, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1691 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1691 :=
  ⟨1, 1689, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1692 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1692 :=
  ⟨2, 1689, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1693 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1693 :=
  ⟨1, 1691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1694 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1694 :=
  ⟨2, 1691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1695 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1695 :=
  ⟨1, 1693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1696 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1696 :=
  ⟨1, 1694, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1697 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1697 :=
  ⟨2, 1694, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1698 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1698 :=
  ⟨1, 1696, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1699 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1699 :=
  ⟨2, 1696, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1700 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1700 :=
  ⟨1, 1698, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1701 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1701 :=
  ⟨2, 1698, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1702 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1702 :=
  ⟨3, 1698, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1703 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1703 :=
  ⟨1, 1701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1704 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1704 :=
  ⟨2, 1701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1705 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1705 :=
  ⟨1, 1703, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1706 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1706 :=
  ⟨2, 1703, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1707 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1707 :=
  ⟨3, 1703, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1708 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1708 :=
  ⟨6, 1701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1709 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1709 :=
  ⟨1, 1707, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1710 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1710 :=
  ⟨1, 1708, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1711 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1711 :=
  ⟨1, 1709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1712 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1712 :=
  ⟨2, 1709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1713 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1713 :=
  ⟨1, 1711, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1714 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1714 :=
  ⟨2, 1711, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1715 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1715 :=
  ⟨3, 1711, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1716 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1716 :=
  ⟨1, 1714, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1717 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1717 :=
  ⟨2, 1714, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1718 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1718 :=
  ⟨1, 1716, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1719 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1719 :=
  ⟨2, 1716, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1720 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1720 :=
  ⟨1, 1718, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1721 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1721 :=
  ⟨2, 1718, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1722 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1722 :=
  ⟨3, 1718, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1723 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1723 :=
  ⟨1, 1721, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1724 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1724 :=
  ⟨1, 1722, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1725 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1725 :=
  ⟨1, 1723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1726 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1726 :=
  ⟨2, 1723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1727 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1727 :=
  ⟨3, 1723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1728 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1728 :=
  ⟨5, 1722, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1729 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1729 :=
  ⟨5, 1723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1730 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1730 :=
  ⟨6, 1723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1731 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1731 :=
  ⟨7, 1723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1732 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1732 :=
  ⟨10, 1721, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1733 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1733 :=
  ⟨1, 1731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1734 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1734 :=
  ⟨2, 1731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1735 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1735 :=
  ⟨3, 1731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1736 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1736 :=
  ⟨12, 1723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1737 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1737 :=
  ⟨5, 1731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1738 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1738 :=
  ⟨6, 1731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1739 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1739 :=
  ⟨1, 1737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1740 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1740 :=
  ⟨1, 1738, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1741 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1741 :=
  ⟨2, 1738, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1742 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1742 :=
  ⟨3, 1738, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1743 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1743 :=
  ⟨5, 1737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1744 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1744 :=
  ⟨1, 1742, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1745 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1745 :=
  ⟨1, 1743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1746 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1746 :=
  ⟨2, 1743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1747 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1747 :=
  ⟨3, 1743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1748 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1748 :=
  ⟨5, 1742, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1749 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1749 :=
  ⟨1, 1747, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1750 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1750 :=
  ⟨2, 1747, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1751 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1751 :=
  ⟨1, 1749, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1752 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1752 :=
  ⟨2, 1749, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1753 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1753 :=
  ⟨3, 1749, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1754 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1754 :=
  ⟨6, 1747, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1755 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1755 :=
  ⟨5, 1749, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1756 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1756 :=
  ⟨1, 1754, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1757 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1757 :=
  ⟨2, 1754, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1758 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1758 :=
  ⟨3, 1754, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1759 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1759 :=
  ⟨11, 1747, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1760 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1760 :=
  ⟨5, 1754, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1761 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1761 :=
  ⟨1, 1759, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1762 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1762 :=
  ⟨2, 1759, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1763 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1763 :=
  ⟨3, 1759, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1764 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1764 :=
  ⟨16, 1747, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1765 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1765 :=
  ⟨5, 1759, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1766 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1766 :=
  ⟨1, 1764, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1767 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1767 :=
  ⟨2, 1764, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1768 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1768 :=
  ⟨1, 1766, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1769 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1769 :=
  ⟨1, 1767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1770 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1770 :=
  ⟨1, 1768, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1771 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1771 :=
  ⟨2, 1768, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1772 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1772 :=
  ⟨3, 1768, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1773 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1773 :=
  ⟨1, 1771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1774 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1774 :=
  ⟨2, 1771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1775 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1775 :=
  ⟨3, 1771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1776 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1776 :=
  ⟨7, 1768, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1777 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1777 :=
  ⟨5, 1771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1778 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1778 :=
  ⟨6, 1771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1779 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1779 :=
  ⟨1, 1777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1780 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1780 :=
  ⟨2, 1777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1781 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1781 :=
  ⟨3, 1777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1782 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1782 :=
  ⟨10, 1771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1783 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1783 :=
  ⟨1, 1781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1784 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1784 :=
  ⟨2, 1781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1785 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1785 :=
  ⟨3, 1781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1786 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1786 :=
  ⟨1, 1784, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1787 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1787 :=
  ⟨2, 1784, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1788 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1788 :=
  ⟨3, 1784, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1789 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1789 :=
  ⟨7, 1781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1790 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1790 :=
  ⟨1, 1788, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1791 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1791 :=
  ⟨1, 1789, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1792 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1792 :=
  ⟨2, 1789, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1793 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1793 :=
  ⟨3, 1789, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1794 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1794 :=
  ⟨5, 1788, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1795 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1795 :=
  ⟨5, 1789, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1796 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1796 :=
  ⟨6, 1789, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1797 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1797 :=
  ⟨7, 1789, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1798 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1798 :=
  ⟨1, 1796, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1799 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1799 :=
  ⟨2, 1796, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1800 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1800 :=
  ⟨3, 1796, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1801 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1801 :=
  ⟨1, 1799, by norm_num, by norm_num, by norm_num⟩

private theorem block_1652_1676 (k : ℕ) (hlo : 1652 ≤ k) (hhi : k ≤ 1676) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_1676
private theorem block_1677_1701 (k : ℕ) (hlo : 1677 ≤ k) (hhi : k ≤ 1701) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_1701
private theorem block_1702_1726 (k : ℕ) (hlo : 1702 ≤ k) (hhi : k ≤ 1726) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_1726
private theorem block_1727_1751 (k : ℕ) (hlo : 1727 ≤ k) (hhi : k ≤ 1751) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_1751
private theorem block_1752_1776 (k : ℕ) (hlo : 1752 ≤ k) (hhi : k ≤ 1776) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_1776
private theorem block_1777_1801 (k : ℕ) (hlo : 1777 ≤ k) (hhi : k ≤ 1801) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_1801

private theorem of_range (k : ℕ) (hlo : 1652 ≤ k) (hN : k ≤ 1801) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  rcases Nat.lt_or_ge k 1677 with h1677 | h1677
  · exact block_1652_1676 k hlo (Nat.lt_succ_iff.mp h1677)
  rcases Nat.lt_or_ge k 1702 with h1702 | h1702
  · exact block_1677_1701 k h1677 (Nat.lt_succ_iff.mp h1702)
  rcases Nat.lt_or_ge k 1727 with h1727 | h1727
  · exact block_1702_1726 k h1702 (Nat.lt_succ_iff.mp h1727)
  rcases Nat.lt_or_ge k 1752 with h1752 | h1752
  · exact block_1727_1751 k h1727 (Nat.lt_succ_iff.mp h1752)
  rcases Nat.lt_or_ge k 1777 with h1777 | h1777
  · exact block_1752_1776 k h1752 (Nat.lt_succ_iff.mp h1777)
  exact block_1777_1801 k h1777 hN

def H1 : Prop := ∀ k : ℕ, 1651 < k → k ≤ 1801 → ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k

def H2 : Prop := ∀ k : ℕ, 1801 < k → ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1652 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1801
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
