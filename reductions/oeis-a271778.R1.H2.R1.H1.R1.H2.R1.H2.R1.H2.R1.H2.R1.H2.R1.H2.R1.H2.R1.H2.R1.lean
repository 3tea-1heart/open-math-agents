import OMAReductions.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a271778.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1800 (cases in [1651, 1800]). -/

namespace OMA.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1651 (ho : 1651 % 2 = 1) :
    ∃ x y z w : ℕ, 1651 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 35, 20, 5, by norm_num, ⟨74, by norm_num⟩⟩
private theorem exists_1652 (ho : 1652 % 2 = 1) :
    ∃ x y z w : ℕ, 1652 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1653 (ho : 1653 % 2 = 1) :
    ∃ x y z w : ℕ, 1653 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 12, 32, 22, by norm_num, ⟨41, by norm_num⟩⟩
private theorem exists_1654 (ho : 1654 % 2 = 1) :
    ∃ x y z w : ℕ, 1654 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1655 (ho : 1655 % 2 = 1) :
    ∃ x y z w : ℕ, 1655 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 33, 23, 6, by norm_num, ⟨75, by norm_num⟩⟩
private theorem exists_1656 (ho : 1656 % 2 = 1) :
    ∃ x y z w : ℕ, 1656 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1657 (ho : 1657 % 2 = 1) :
    ∃ x y z w : ℕ, 1657 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨10, 28, 17, 22, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_1658 (ho : 1658 % 2 = 1) :
    ∃ x y z w : ℕ, 1658 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1659 (ho : 1659 % 2 = 1) :
    ∃ x y z w : ℕ, 1659 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 35, 17, 12, by norm_num, ⟨63, by norm_num⟩⟩
private theorem exists_1660 (ho : 1660 % 2 = 1) :
    ∃ x y z w : ℕ, 1660 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1661 (ho : 1661 % 2 = 1) :
    ∃ x y z w : ℕ, 1661 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨8, 34, 0, 21, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_1662 (ho : 1662 % 2 = 1) :
    ∃ x y z w : ℕ, 1662 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1663 (ho : 1663 % 2 = 1) :
    ∃ x y z w : ℕ, 1663 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 37, 11, 13, by norm_num, ⟨58, by norm_num⟩⟩
private theorem exists_1664 (ho : 1664 % 2 = 1) :
    ∃ x y z w : ℕ, 1664 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1665 (ho : 1665 % 2 = 1) :
    ∃ x y z w : ℕ, 1665 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 36, 2, 19, by norm_num, ⟨32, by norm_num⟩⟩
private theorem exists_1666 (ho : 1666 % 2 = 1) :
    ∃ x y z w : ℕ, 1666 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1667 (ho : 1667 % 2 = 1) :
    ∃ x y z w : ℕ, 1667 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 1, 33, 24, by norm_num, ⟨29, by norm_num⟩⟩
private theorem exists_1668 (ho : 1668 % 2 = 1) :
    ∃ x y z w : ℕ, 1668 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1669 (ho : 1669 % 2 = 1) :
    ∃ x y z w : ℕ, 1669 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 0, 33, 24, by norm_num, ⟨29, by norm_num⟩⟩
private theorem exists_1670 (ho : 1670 % 2 = 1) :
    ∃ x y z w : ℕ, 1670 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1671 (ho : 1671 % 2 = 1) :
    ∃ x y z w : ℕ, 1671 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨7, 33, 23, 2, by norm_num, ⟨77, by norm_num⟩⟩
private theorem exists_1672 (ho : 1672 % 2 = 1) :
    ∃ x y z w : ℕ, 1672 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1673 (ho : 1673 % 2 = 1) :
    ∃ x y z w : ℕ, 1673 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 4, 39, 10, by norm_num, ⟨83, by norm_num⟩⟩
private theorem exists_1674 (ho : 1674 % 2 = 1) :
    ∃ x y z w : ℕ, 1674 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1675 (ho : 1675 % 2 = 1) :
    ∃ x y z w : ℕ, 1675 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 5, 32, 25, by norm_num, ⟨14, by norm_num⟩⟩
private theorem exists_1676 (ho : 1676 % 2 = 1) :
    ∃ x y z w : ℕ, 1676 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1677 (ho : 1677 % 2 = 1) :
    ∃ x y z w : ℕ, 1677 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨15, 22, 22, 22, by norm_num, ⟨15, by norm_num⟩⟩
private theorem exists_1678 (ho : 1678 % 2 = 1) :
    ∃ x y z w : ℕ, 1678 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1679 (ho : 1679 % 2 = 1) :
    ∃ x y z w : ℕ, 1679 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 35, 3, 21, by norm_num, ⟨14, by norm_num⟩⟩
private theorem exists_1680 (ho : 1680 % 2 = 1) :
    ∃ x y z w : ℕ, 1680 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1681 (ho : 1681 % 2 = 1) :
    ∃ x y z w : ℕ, 1681 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 32, 20, 16, by norm_num, ⟨55, by norm_num⟩⟩
private theorem exists_1682 (ho : 1682 % 2 = 1) :
    ∃ x y z w : ℕ, 1682 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1683 (ho : 1683 % 2 = 1) :
    ∃ x y z w : ℕ, 1683 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 21, 33, 12, by norm_num, ⟨75, by norm_num⟩⟩
private theorem exists_1684 (ho : 1684 % 2 = 1) :
    ∃ x y z w : ℕ, 1684 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1685 (ho : 1685 % 2 = 1) :
    ∃ x y z w : ℕ, 1685 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 38, 15, 4, by norm_num, ⟨73, by norm_num⟩⟩
private theorem exists_1686 (ho : 1686 % 2 = 1) :
    ∃ x y z w : ℕ, 1686 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1687 (ho : 1687 % 2 = 1) :
    ∃ x y z w : ℕ, 1687 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 23, 25, 23, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_1688 (ho : 1688 % 2 = 1) :
    ∃ x y z w : ℕ, 1688 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1689 (ho : 1689 % 2 = 1) :
    ∃ x y z w : ℕ, 1689 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 40, 7, 6, by norm_num, ⟨69, by norm_num⟩⟩
private theorem exists_1690 (ho : 1690 % 2 = 1) :
    ∃ x y z w : ℕ, 1690 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1691 (ho : 1691 % 2 = 1) :
    ∃ x y z w : ℕ, 1691 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 17, 36, 9, by norm_num, ⟨82, by norm_num⟩⟩
private theorem exists_1692 (ho : 1692 % 2 = 1) :
    ∃ x y z w : ℕ, 1692 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1693 (ho : 1693 % 2 = 1) :
    ∃ x y z w : ℕ, 1693 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨7, 26, 22, 22, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_1694 (ho : 1694 % 2 = 1) :
    ∃ x y z w : ℕ, 1694 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1695 (ho : 1695 % 2 = 1) :
    ∃ x y z w : ℕ, 1695 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 33, 11, 22, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_1696 (ho : 1696 % 2 = 1) :
    ∃ x y z w : ℕ, 1696 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1697 (ho : 1697 % 2 = 1) :
    ∃ x y z w : ℕ, 1697 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 22, 27, 22, by norm_num, ⟨35, by norm_num⟩⟩
private theorem exists_1698 (ho : 1698 % 2 = 1) :
    ∃ x y z w : ℕ, 1698 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1699 (ho : 1699 % 2 = 1) :
    ∃ x y z w : ℕ, 1699 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 1, 41, 4, by norm_num, ⟨91, by norm_num⟩⟩
private theorem exists_1700 (ho : 1700 % 2 = 1) :
    ∃ x y z w : ℕ, 1700 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1701 (ho : 1701 % 2 = 1) :
    ∃ x y z w : ℕ, 1701 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 6, 39, 12, by norm_num, ⟨81, by norm_num⟩⟩
private theorem exists_1702 (ho : 1702 % 2 = 1) :
    ∃ x y z w : ℕ, 1702 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1703 (ho : 1703 % 2 = 1) :
    ∃ x y z w : ℕ, 1703 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 17, 33, 18, by norm_num, ⟨61, by norm_num⟩⟩
private theorem exists_1704 (ho : 1704 % 2 = 1) :
    ∃ x y z w : ℕ, 1704 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1705 (ho : 1705 % 2 = 1) :
    ∃ x y z w : ℕ, 1705 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 4, 34, 23, by norm_num, ⟨40, by norm_num⟩⟩
private theorem exists_1706 (ho : 1706 % 2 = 1) :
    ∃ x y z w : ℕ, 1706 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1707 (ho : 1707 % 2 = 1) :
    ∃ x y z w : ℕ, 1707 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 11, 35, 19, by norm_num, ⟨60, by norm_num⟩⟩
private theorem exists_1708 (ho : 1708 % 2 = 1) :
    ∃ x y z w : ℕ, 1708 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1709 (ho : 1709 % 2 = 1) :
    ∃ x y z w : ℕ, 1709 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨8, 6, 40, 3, by norm_num, ⟨90, by norm_num⟩⟩
private theorem exists_1710 (ho : 1710 % 2 = 1) :
    ∃ x y z w : ℕ, 1710 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1711 (ho : 1711 % 2 = 1) :
    ∃ x y z w : ℕ, 1711 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 41, 1, 2, by norm_num, ⟨71, by norm_num⟩⟩
private theorem exists_1712 (ho : 1712 % 2 = 1) :
    ∃ x y z w : ℕ, 1712 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1713 (ho : 1713 % 2 = 1) :
    ∃ x y z w : ℕ, 1713 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 32, 13, 22, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_1714 (ho : 1714 % 2 = 1) :
    ∃ x y z w : ℕ, 1714 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1715 (ho : 1715 % 2 = 1) :
    ∃ x y z w : ℕ, 1715 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 21, 35, 7, by norm_num, ⟨84, by norm_num⟩⟩
private theorem exists_1716 (ho : 1716 % 2 = 1) :
    ∃ x y z w : ℕ, 1716 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1717 (ho : 1717 % 2 = 1) :
    ∃ x y z w : ℕ, 1717 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 6, 33, 24, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_1718 (ho : 1718 % 2 = 1) :
    ∃ x y z w : ℕ, 1718 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1719 (ho : 1719 % 2 = 1) :
    ∃ x y z w : ℕ, 1719 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 41, 1, 6, by norm_num, ⟨69, by norm_num⟩⟩
private theorem exists_1720 (ho : 1720 % 2 = 1) :
    ∃ x y z w : ℕ, 1720 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1721 (ho : 1721 % 2 = 1) :
    ∃ x y z w : ℕ, 1721 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 34, 9, 22, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_1722 (ho : 1722 % 2 = 1) :
    ∃ x y z w : ℕ, 1722 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1723 (ho : 1723 % 2 = 1) :
    ∃ x y z w : ℕ, 1723 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 37, 8, 17, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_1724 (ho : 1724 % 2 = 1) :
    ∃ x y z w : ℕ, 1724 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1725 (ho : 1725 % 2 = 1) :
    ∃ x y z w : ℕ, 1725 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 10, 40, 5, by norm_num, ⟨90, by norm_num⟩⟩
private theorem exists_1726 (ho : 1726 % 2 = 1) :
    ∃ x y z w : ℕ, 1726 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1727 (ho : 1727 % 2 = 1) :
    ∃ x y z w : ℕ, 1727 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 31, 27, 6, by norm_num, ⟨79, by norm_num⟩⟩
private theorem exists_1728 (ho : 1728 % 2 = 1) :
    ∃ x y z w : ℕ, 1728 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1729 (ho : 1729 % 2 = 1) :
    ∃ x y z w : ℕ, 1729 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 24, 24, 24, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_1730 (ho : 1730 % 2 = 1) :
    ∃ x y z w : ℕ, 1730 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1731 (ho : 1731 % 2 = 1) :
    ∃ x y z w : ℕ, 1731 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 33, 25, 1, by norm_num, ⟨80, by norm_num⟩⟩
private theorem exists_1732 (ho : 1732 % 2 = 1) :
    ∃ x y z w : ℕ, 1732 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1733 (ho : 1733 % 2 = 1) :
    ∃ x y z w : ℕ, 1733 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 36, 1, 20, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_1734 (ho : 1734 % 2 = 1) :
    ∃ x y z w : ℕ, 1734 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1735 (ho : 1735 % 2 = 1) :
    ∃ x y z w : ℕ, 1735 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 29, 19, 23, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_1736 (ho : 1736 % 2 = 1) :
    ∃ x y z w : ℕ, 1736 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1737 (ho : 1737 % 2 = 1) :
    ∃ x y z w : ℕ, 1737 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 22, 26, 24, by norm_num, ⟨15, by norm_num⟩⟩
private theorem exists_1738 (ho : 1738 % 2 = 1) :
    ∃ x y z w : ℕ, 1738 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1739 (ho : 1739 % 2 = 1) :
    ∃ x y z w : ℕ, 1739 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 7, 39, 13, by norm_num, ⟨80, by norm_num⟩⟩
private theorem exists_1740 (ho : 1740 % 2 = 1) :
    ∃ x y z w : ℕ, 1740 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1741 (ho : 1741 % 2 = 1) :
    ∃ x y z w : ℕ, 1741 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 10, 34, 22, by norm_num, ⟨47, by norm_num⟩⟩
private theorem exists_1742 (ho : 1742 % 2 = 1) :
    ∃ x y z w : ℕ, 1742 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1743 (ho : 1743 % 2 = 1) :
    ∃ x y z w : ℕ, 1743 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 27, 23, 22, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_1744 (ho : 1744 % 2 = 1) :
    ∃ x y z w : ℕ, 1744 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1745 (ho : 1745 % 2 = 1) :
    ∃ x y z w : ℕ, 1745 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨9, 0, 40, 8, by norm_num, ⟨87, by norm_num⟩⟩
private theorem exists_1746 (ho : 1746 % 2 = 1) :
    ∃ x y z w : ℕ, 1746 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1747 (ho : 1747 % 2 = 1) :
    ∃ x y z w : ℕ, 1747 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 15, 39, 0, by norm_num, ⟨91, by norm_num⟩⟩
private theorem exists_1748 (ho : 1748 % 2 = 1) :
    ∃ x y z w : ℕ, 1748 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1749 (ho : 1749 % 2 = 1) :
    ∃ x y z w : ℕ, 1749 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨13, 30, 22, 14, by norm_num, ⟨61, by norm_num⟩⟩
private theorem exists_1750 (ho : 1750 % 2 = 1) :
    ∃ x y z w : ℕ, 1750 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1751 (ho : 1751 % 2 = 1) :
    ∃ x y z w : ℕ, 1751 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 23, 27, 22, by norm_num, ⟨37, by norm_num⟩⟩
private theorem exists_1752 (ho : 1752 % 2 = 1) :
    ∃ x y z w : ℕ, 1752 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1753 (ho : 1753 % 2 = 1) :
    ∃ x y z w : ℕ, 1753 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 26, 26, 20, by norm_num, ⟨47, by norm_num⟩⟩
private theorem exists_1754 (ho : 1754 % 2 = 1) :
    ∃ x y z w : ℕ, 1754 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1755 (ho : 1755 % 2 = 1) :
    ∃ x y z w : ℕ, 1755 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 3, 41, 8, by norm_num, ⟨89, by norm_num⟩⟩
private theorem exists_1756 (ho : 1756 % 2 = 1) :
    ∃ x y z w : ℕ, 1756 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1757 (ho : 1757 % 2 = 1) :
    ∃ x y z w : ℕ, 1757 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 34, 12, 21, by norm_num, ⟨26, by norm_num⟩⟩
private theorem exists_1758 (ho : 1758 % 2 = 1) :
    ∃ x y z w : ℕ, 1758 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1759 (ho : 1759 % 2 = 1) :
    ∃ x y z w : ℕ, 1759 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 7, 35, 22, by norm_num, ⟨49, by norm_num⟩⟩
private theorem exists_1760 (ho : 1760 % 2 = 1) :
    ∃ x y z w : ℕ, 1760 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1761 (ho : 1761 % 2 = 1) :
    ∃ x y z w : ℕ, 1761 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 30, 29, 2, by norm_num, ⟨83, by norm_num⟩⟩
private theorem exists_1762 (ho : 1762 % 2 = 1) :
    ∃ x y z w : ℕ, 1762 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1763 (ho : 1763 % 2 = 1) :
    ∃ x y z w : ℕ, 1763 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 9, 41, 0, by norm_num, ⟨93, by norm_num⟩⟩
private theorem exists_1764 (ho : 1764 % 2 = 1) :
    ∃ x y z w : ℕ, 1764 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1765 (ho : 1765 % 2 = 1) :
    ∃ x y z w : ℕ, 1765 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 20, 31, 20, by norm_num, ⟨53, by norm_num⟩⟩
private theorem exists_1766 (ho : 1766 % 2 = 1) :
    ∃ x y z w : ℕ, 1766 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1767 (ho : 1767 % 2 = 1) :
    ∃ x y z w : ℕ, 1767 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 37, 19, 6, by norm_num, ⟨75, by norm_num⟩⟩
private theorem exists_1768 (ho : 1768 % 2 = 1) :
    ∃ x y z w : ℕ, 1768 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1769 (ho : 1769 % 2 = 1) :
    ∃ x y z w : ℕ, 1769 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 2, 33, 26, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_1770 (ho : 1770 % 2 = 1) :
    ∃ x y z w : ℕ, 1770 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1771 (ho : 1771 % 2 = 1) :
    ∃ x y z w : ℕ, 1771 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 11, 32, 25, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_1772 (ho : 1772 % 2 = 1) :
    ∃ x y z w : ℕ, 1772 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1773 (ho : 1773 % 2 = 1) :
    ∃ x y z w : ℕ, 1773 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 16, 32, 22, by norm_num, ⟨45, by norm_num⟩⟩
private theorem exists_1774 (ho : 1774 % 2 = 1) :
    ∃ x y z w : ℕ, 1774 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1775 (ho : 1775 % 2 = 1) :
    ∃ x y z w : ℕ, 1775 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 35, 15, 18, by norm_num, ⟨47, by norm_num⟩⟩
private theorem exists_1776 (ho : 1776 % 2 = 1) :
    ∃ x y z w : ℕ, 1776 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1777 (ho : 1777 % 2 = 1) :
    ∃ x y z w : ℕ, 1777 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨7, 24, 24, 24, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_1778 (ho : 1778 % 2 = 1) :
    ∃ x y z w : ℕ, 1778 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1779 (ho : 1779 % 2 = 1) :
    ∃ x y z w : ℕ, 1779 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 23, 29, 20, by norm_num, ⟨51, by norm_num⟩⟩
private theorem exists_1780 (ho : 1780 % 2 = 1) :
    ∃ x y z w : ℕ, 1780 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1781 (ho : 1781 % 2 = 1) :
    ∃ x y z w : ℕ, 1781 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 26, 24, 23, by norm_num, ⟨26, by norm_num⟩⟩
private theorem exists_1782 (ho : 1782 % 2 = 1) :
    ∃ x y z w : ℕ, 1782 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1783 (ho : 1783 % 2 = 1) :
    ∃ x y z w : ℕ, 1783 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 1, 34, 25, by norm_num, ⟨28, by norm_num⟩⟩
private theorem exists_1784 (ho : 1784 % 2 = 1) :
    ∃ x y z w : ℕ, 1784 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1785 (ho : 1785 % 2 = 1) :
    ∃ x y z w : ℕ, 1785 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 34, 25, 2, by norm_num, ⟨81, by norm_num⟩⟩
private theorem exists_1786 (ho : 1786 % 2 = 1) :
    ∃ x y z w : ℕ, 1786 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1787 (ho : 1787 % 2 = 1) :
    ∃ x y z w : ℕ, 1787 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 33, 17, 20, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_1788 (ho : 1788 % 2 = 1) :
    ∃ x y z w : ℕ, 1788 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1789 (ho : 1789 % 2 = 1) :
    ∃ x y z w : ℕ, 1789 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 20, 37, 4, by norm_num, ⟨89, by norm_num⟩⟩
private theorem exists_1790 (ho : 1790 % 2 = 1) :
    ∃ x y z w : ℕ, 1790 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1791 (ho : 1791 % 2 = 1) :
    ∃ x y z w : ℕ, 1791 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 21, 30, 21, by norm_num, ⟨48, by norm_num⟩⟩
private theorem exists_1792 (ho : 1792 % 2 = 1) :
    ∃ x y z w : ℕ, 1792 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1793 (ho : 1793 % 2 = 1) :
    ∃ x y z w : ℕ, 1793 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨14, 16, 30, 21, by norm_num, ⟨44, by norm_num⟩⟩
private theorem exists_1794 (ho : 1794 % 2 = 1) :
    ∃ x y z w : ℕ, 1794 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1795 (ho : 1795 % 2 = 1) :
    ∃ x y z w : ℕ, 1795 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 5, 37, 20, by norm_num, ⟨61, by norm_num⟩⟩
private theorem exists_1796 (ho : 1796 % 2 = 1) :
    ∃ x y z w : ℕ, 1796 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1797 (ho : 1797 % 2 = 1) :
    ∃ x y z w : ℕ, 1797 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 24, 31, 16, by norm_num, ⟨67, by norm_num⟩⟩
private theorem exists_1798 (ho : 1798 % 2 = 1) :
    ∃ x y z w : ℕ, 1798 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1799 (ho : 1799 % 2 = 1) :
    ∃ x y z w : ℕ, 1799 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 5, 33, 26, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_1800 (ho : 1800 % 2 = 1) :
    ∃ x y z w : ℕ, 1800 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)

private theorem block_1651_1675 (n : ℕ) (hlo : 1651 ≤ n) (hhi : n ≤ 1675) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_1676_1700 (n : ℕ) (hlo : 1676 ≤ n) (hhi : n ≤ 1700) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_1701_1725 (n : ℕ) (hlo : 1701 ≤ n) (hhi : n ≤ 1725) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_1726_1750 (n : ℕ) (hlo : 1726 ≤ n) (hhi : n ≤ 1750) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_1751_1775 (n : ℕ) (hlo : 1751 ≤ n) (hhi : n ≤ 1775) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_1776_1800 (n : ℕ) (hlo : 1776 ≤ n) (hhi : n ≤ 1800) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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

private theorem of_range (n : ℕ) (hlo : 1651 ≤ n) (hN : n ≤ 1800) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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

def H1 : Prop := ∀ n : ℕ, 1650 < n → n ≤ 1800 → n % 2 = 1 → ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ)

def H2 : Prop := ∀ n : ℕ, 1800 < n → n % 2 = 1 → ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1651 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1800
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
