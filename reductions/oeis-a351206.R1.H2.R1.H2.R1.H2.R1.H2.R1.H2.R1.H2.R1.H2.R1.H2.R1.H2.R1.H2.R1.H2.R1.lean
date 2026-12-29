import OMAReductions.R_oeis_a351206_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a351206.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1770 (cases in [1621, 1770]). -/

namespace OMA.R_oeis_a351206_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1621 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1621 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 3, 12, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1622 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1622 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 16, 17, 195, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1623 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1623 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 2, 2, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1624 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1624 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 0, 7, 243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1625 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1625 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 3, 6, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1626 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1626 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 1, 12, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1627 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1627 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨6, 0, 22, 37, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1628 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1628 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 4, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1629 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1629 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 4, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1630 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1630 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 4, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1631 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1631 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 4, 6, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1632 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1632 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 10, 11, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1633 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1633 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 5, 12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1634 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1634 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 5, 12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1635 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1635 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 5, 12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1636 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1636 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 7, 8, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1637 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1637 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨6, 3, 1, 20, 515, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1638 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1638 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 2, 16, 17, 195, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1639 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1639 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 6, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1640 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1640 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 6, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1641 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1641 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 6, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1642 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1642 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨6, 1, 20, 37, 115, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1643 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1643 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 5, 6, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1644 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1644 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 4, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1645 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1645 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 2, 4, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1646 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1646 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 6, 7, 7, 58, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1647 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1647 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨5, 1, 1, 13, 378, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1648 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1648 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨5, 2, 7, 26, 283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1649 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1649 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 5, 12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1650 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1650 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 2, 5, 12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1651 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1651 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 7, 8, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1652 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1652 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 9, 10, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1653 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1653 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 3, 1, 22, 155, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1654 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1654 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 5, 12, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1655 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1655 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 6, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1656 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1656 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 3, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1657 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1657 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 3, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1658 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1658 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 3, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1659 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1659 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 5, 6, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1660 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1660 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 2, 4, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1661 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1661 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 3, 4, 6, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1662 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1662 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 3, 4, 5, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1663 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1663 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 6, 3, 6, 115, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1664 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1664 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 4, 6, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1665 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1665 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 4, 6, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1666 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1666 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 1, 8, 19, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1667 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1667 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 5, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1668 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1668 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 2, 5, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1669 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1669 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 3, 12, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1670 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1670 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 3, 12, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1671 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1671 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 2, 6, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1672 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1672 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 3, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1673 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1673 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 2, 3, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1674 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1674 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 3, 5, 5, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1675 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1675 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 2, 7, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1676 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1676 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 6, 11, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1677 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1677 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 7, 10, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1678 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1678 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 0, 5, 17, 86, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1679 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1679 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 1, 5, 17, 86, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1680 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1680 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 4, 6, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1681 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1681 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 4, 5, 5, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1682 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1682 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 1, 5, 16, 100, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1683 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1683 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 4, 5, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1684 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1684 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 4, 5, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1685 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1685 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 3, 12, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1686 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1686 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 1, 4, 23, 147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1687 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1687 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨6, 6, 16, 25, 85, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1688 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1688 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 2, 3, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1689 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1689 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 4, 7, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1690 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1690 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 4, 7, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1691 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1691 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 2, 21, 22, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1692 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1692 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 5, 1, 18, 155, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1693 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1693 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 6, 2, 11, 50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1694 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1694 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 2, 5, 17, 86, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1695 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1695 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 4, 4, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1696 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1696 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 4, 4, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1697 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1697 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 0, 1, 4, 140, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1698 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1698 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 5, 5, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1699 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1699 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 5, 5, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1700 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1700 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 8, 23, 147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1701 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1701 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 3, 12, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1702 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1702 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨10, 2, 37, 62, 173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1703 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1703 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 5, 12, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1704 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1704 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 4, 4, 5, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1705 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1705 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 4, 7, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1706 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1706 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 7, 12, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1707 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1707 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 8, 11, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1708 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1708 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 8, 11, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1709 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1709 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 3, 4, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1710 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1710 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 3, 4, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1711 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1711 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 4, 4, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1712 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1712 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨5, 0, 18, 31, 77, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1713 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1713 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 7, 12, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1714 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1714 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 3, 5, 12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1715 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1715 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 3, 5, 12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1716 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1716 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 7, 8, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1717 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1717 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 9, 12, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1718 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1718 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 9, 12, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1719 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1719 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 5, 12, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1720 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1720 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 3, 6, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1721 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1721 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 3, 6, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1722 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1722 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 2, 9, 10, 245, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1723 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1723 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 8, 11, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1724 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1724 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 11, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1725 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1725 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 3, 4, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1726 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1726 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 2, 11, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1727 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1727 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 4, 6, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1728 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1728 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 4, 5, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1729 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1729 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 4, 5, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1730 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1730 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 3, 5, 12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1731 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1731 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 8, 9, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1732 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1732 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨8, 1, 1, 20, 995, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1733 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1733 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 10, 11, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1734 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1734 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 10, 11, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1735 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1735 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 5, 12, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1736 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1736 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 3, 6, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1737 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1737 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 3, 3, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1738 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1738 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 3, 3, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1739 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1739 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 3, 8, 251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1740 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1740 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 4, 11, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1741 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1741 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 4, 11, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1742 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1742 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 7, 10, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1743 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1743 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 4, 6, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1744 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1744 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 6, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1745 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1745 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 6, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1746 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1746 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 6, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1747 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1747 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 5, 7, 22, 85, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1748 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1748 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 5, 6, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1749 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1749 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 5, 6, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1750 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1750 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 3, 12, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1751 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1751 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 4, 8, 8, 127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1752 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1752 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 4, 5, 24, 85, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1753 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1753 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 3, 3, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1754 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1754 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 6, 7, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1755 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1755 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 6, 7, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1756 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1756 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 4, 11, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1757 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1757 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 2, 10, 19, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1758 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1758 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 4, 5, 5, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1759 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1759 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 9, 12, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1760 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1760 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 6, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1761 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1761 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 2, 6, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1762 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1762 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 3, 5, 16, 100, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1763 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1763 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 1, 10, 51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1764 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1764 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 1, 10, 51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1765 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1765 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 7, 12, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1766 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1766 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 7, 12, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1767 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1767 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 1, 10, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1768 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1768 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 3, 10, 51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1769 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1769 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 3, 10, 51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1770 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1770 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 8, 11, 37, by norm_num, by norm_num, by norm_num⟩

private theorem block_1621_1645 (n : ℕ) (hlo : 1621 ≤ n) (hhi : n ≤ 1645) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
  · exact exists_1621
  · exact exists_1622
  · exact exists_1623
  · exact exists_1624
  · exact exists_1625
  · exact exists_1626
  · exact exists_1627
  · exact exists_1628
  · exact exists_1629
  · exact exists_1630
  · exact exists_1631
  · exact exists_1632
  · exact exists_1633
  · exact exists_1634
  · exact exists_1635
  · exact exists_1636
  · exact exists_1637
  · exact exists_1638
  · exact exists_1639
  · exact exists_1640
  · exact exists_1641
  · exact exists_1642
  · exact exists_1643
  · exact exists_1644
  · exact exists_1645
private theorem block_1646_1670 (n : ℕ) (hlo : 1646 ≤ n) (hhi : n ≤ 1670) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
  · exact exists_1646
  · exact exists_1647
  · exact exists_1648
  · exact exists_1649
  · exact exists_1650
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
private theorem block_1671_1695 (n : ℕ) (hlo : 1671 ≤ n) (hhi : n ≤ 1695) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
  · exact exists_1671
  · exact exists_1672
  · exact exists_1673
  · exact exists_1674
  · exact exists_1675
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
private theorem block_1696_1720 (n : ℕ) (hlo : 1696 ≤ n) (hhi : n ≤ 1720) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
  · exact exists_1696
  · exact exists_1697
  · exact exists_1698
  · exact exists_1699
  · exact exists_1700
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
private theorem block_1721_1745 (n : ℕ) (hlo : 1721 ≤ n) (hhi : n ≤ 1745) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
  · exact exists_1721
  · exact exists_1722
  · exact exists_1723
  · exact exists_1724
  · exact exists_1725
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
private theorem block_1746_1770 (n : ℕ) (hlo : 1746 ≤ n) (hhi : n ≤ 1770) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
  · exact exists_1746
  · exact exists_1747
  · exact exists_1748
  · exact exists_1749
  · exact exists_1750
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

private theorem of_range (n : ℕ) (hlo : 1621 ≤ n) (hN : n ≤ 1770) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  rcases Nat.lt_or_ge n 1646 with h1646 | h1646
  · exact block_1621_1645 n hlo (Nat.lt_succ_iff.mp h1646)
  rcases Nat.lt_or_ge n 1671 with h1671 | h1671
  · exact block_1646_1670 n h1646 (Nat.lt_succ_iff.mp h1671)
  rcases Nat.lt_or_ge n 1696 with h1696 | h1696
  · exact block_1671_1695 n h1671 (Nat.lt_succ_iff.mp h1696)
  rcases Nat.lt_or_ge n 1721 with h1721 | h1721
  · exact block_1696_1720 n h1696 (Nat.lt_succ_iff.mp h1721)
  rcases Nat.lt_or_ge n 1746 with h1746 | h1746
  · exact block_1721_1745 n h1721 (Nat.lt_succ_iff.mp h1746)
  exact block_1746_1770 n h1746 hN

def H1 : Prop := ∀ n : ℕ, 1620 < n → n ≤ 1770 → ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2

def H2 : Prop := ∀ n : ℕ, 1770 < n → ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1621 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a351206_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1770
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a351206_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
