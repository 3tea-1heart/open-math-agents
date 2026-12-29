import OMAReductions.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a064915.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 1730 (cases in [1581, 1730]). -/

namespace OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1581 (hd : (¬ 5 ∣ 1581)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1581 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1582 (hd : (¬ 5 ∣ 1582)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1582 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1583 (hd : (¬ 5 ∣ 1583)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1583 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1584 (hd : (¬ 5 ∣ 1584)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1584 - q * 25).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1585 (hd : (¬ 5 ∣ 1585)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1585 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1586 (hd : (¬ 5 ∣ 1586)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1586 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1587 (hd : (¬ 5 ∣ 1587)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1587 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1588 (hd : (¬ 5 ∣ 1588)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1588 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1589 (hd : (¬ 5 ∣ 1589)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1589 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1590 (hd : (¬ 5 ∣ 1590)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1590 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1591 (hd : (¬ 5 ∣ 1591)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1591 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1592 (hd : (¬ 5 ∣ 1592)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1592 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1593 (hd : (¬ 5 ∣ 1593)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1593 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1594 (hd : (¬ 5 ∣ 1594)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1594 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1595 (hd : (¬ 5 ∣ 1595)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1595 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1596 (hd : (¬ 5 ∣ 1596)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1596 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1597 (hd : (¬ 5 ∣ 1597)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1597 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1598 (hd : (¬ 5 ∣ 1598)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1598 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1599 (hd : (¬ 5 ∣ 1599)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1599 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1600 (hd : (¬ 5 ∣ 1600)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1600 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1601 (hd : (¬ 5 ∣ 1601)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1601 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1602 (hd : (¬ 5 ∣ 1602)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1602 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1603 (hd : (¬ 5 ∣ 1603)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1603 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1604 (hd : (¬ 5 ∣ 1604)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1604 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1605 (hd : (¬ 5 ∣ 1605)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1605 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1606 (hd : (¬ 5 ∣ 1606)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1606 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1607 (hd : (¬ 5 ∣ 1607)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1607 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1608 (hd : (¬ 5 ∣ 1608)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1608 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1609 (hd : (¬ 5 ∣ 1609)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1609 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1610 (hd : (¬ 5 ∣ 1610)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1610 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1611 (hd : (¬ 5 ∣ 1611)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1611 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1612 (hd : (¬ 5 ∣ 1612)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1612 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1613 (hd : (¬ 5 ∣ 1613)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1613 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1614 (hd : (¬ 5 ∣ 1614)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1614 - q * 25).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1615 (hd : (¬ 5 ∣ 1615)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1615 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1616 (hd : (¬ 5 ∣ 1616)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1616 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1617 (hd : (¬ 5 ∣ 1617)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1617 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1618 (hd : (¬ 5 ∣ 1618)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1618 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1619 (hd : (¬ 5 ∣ 1619)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1619 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1620 (hd : (¬ 5 ∣ 1620)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1620 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1621 (hd : (¬ 5 ∣ 1621)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1621 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1622 (hd : (¬ 5 ∣ 1622)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1622 - q * 25).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1623 (hd : (¬ 5 ∣ 1623)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1623 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1624 (hd : (¬ 5 ∣ 1624)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1624 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1625 (hd : (¬ 5 ∣ 1625)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1625 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1626 (hd : (¬ 5 ∣ 1626)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1626 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1627 (hd : (¬ 5 ∣ 1627)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1627 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1628 (hd : (¬ 5 ∣ 1628)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1628 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1629 (hd : (¬ 5 ∣ 1629)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1629 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1630 (hd : (¬ 5 ∣ 1630)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1630 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1631 (hd : (¬ 5 ∣ 1631)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1631 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1632 (hd : (¬ 5 ∣ 1632)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1632 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1633 (hd : (¬ 5 ∣ 1633)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1633 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1634 (hd : (¬ 5 ∣ 1634)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1634 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1635 (hd : (¬ 5 ∣ 1635)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1635 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1636 (hd : (¬ 5 ∣ 1636)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1636 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1637 (hd : (¬ 5 ∣ 1637)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1637 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1638 (hd : (¬ 5 ∣ 1638)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1638 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1639 (hd : (¬ 5 ∣ 1639)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1639 - q * 25).Prime :=
  ⟨29, by norm_num, by norm_num⟩
private theorem exists_1640 (hd : (¬ 5 ∣ 1640)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1640 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1641 (hd : (¬ 5 ∣ 1641)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1641 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1642 (hd : (¬ 5 ∣ 1642)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1642 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1643 (hd : (¬ 5 ∣ 1643)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1643 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1644 (hd : (¬ 5 ∣ 1644)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1644 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1645 (hd : (¬ 5 ∣ 1645)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1645 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1646 (hd : (¬ 5 ∣ 1646)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1646 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1647 (hd : (¬ 5 ∣ 1647)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1647 - q * 25).Prime :=
  ⟨29, by norm_num, by norm_num⟩
private theorem exists_1648 (hd : (¬ 5 ∣ 1648)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1648 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1649 (hd : (¬ 5 ∣ 1649)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1649 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1650 (hd : (¬ 5 ∣ 1650)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1650 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1651 (hd : (¬ 5 ∣ 1651)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1651 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1652 (hd : (¬ 5 ∣ 1652)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1652 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1653 (hd : (¬ 5 ∣ 1653)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1653 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1654 (hd : (¬ 5 ∣ 1654)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1654 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1655 (hd : (¬ 5 ∣ 1655)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1655 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1656 (hd : (¬ 5 ∣ 1656)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1656 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1657 (hd : (¬ 5 ∣ 1657)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1657 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1658 (hd : (¬ 5 ∣ 1658)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1658 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1659 (hd : (¬ 5 ∣ 1659)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1659 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1660 (hd : (¬ 5 ∣ 1660)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1660 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1661 (hd : (¬ 5 ∣ 1661)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1661 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1662 (hd : (¬ 5 ∣ 1662)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1662 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1663 (hd : (¬ 5 ∣ 1663)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1663 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1664 (hd : (¬ 5 ∣ 1664)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1664 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1665 (hd : (¬ 5 ∣ 1665)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1665 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1666 (hd : (¬ 5 ∣ 1666)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1666 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1667 (hd : (¬ 5 ∣ 1667)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1667 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1668 (hd : (¬ 5 ∣ 1668)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1668 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1669 (hd : (¬ 5 ∣ 1669)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1669 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1670 (hd : (¬ 5 ∣ 1670)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1670 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1671 (hd : (¬ 5 ∣ 1671)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1671 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1672 (hd : (¬ 5 ∣ 1672)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1672 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1673 (hd : (¬ 5 ∣ 1673)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1673 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1674 (hd : (¬ 5 ∣ 1674)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1674 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1675 (hd : (¬ 5 ∣ 1675)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1675 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1676 (hd : (¬ 5 ∣ 1676)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1676 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1677 (hd : (¬ 5 ∣ 1677)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1677 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1678 (hd : (¬ 5 ∣ 1678)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1678 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1679 (hd : (¬ 5 ∣ 1679)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1679 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1680 (hd : (¬ 5 ∣ 1680)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1680 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1681 (hd : (¬ 5 ∣ 1681)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1681 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1682 (hd : (¬ 5 ∣ 1682)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1682 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1683 (hd : (¬ 5 ∣ 1683)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1683 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1684 (hd : (¬ 5 ∣ 1684)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1684 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1685 (hd : (¬ 5 ∣ 1685)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1685 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1686 (hd : (¬ 5 ∣ 1686)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1686 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1687 (hd : (¬ 5 ∣ 1687)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1687 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1688 (hd : (¬ 5 ∣ 1688)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1688 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1689 (hd : (¬ 5 ∣ 1689)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1689 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1690 (hd : (¬ 5 ∣ 1690)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1690 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1691 (hd : (¬ 5 ∣ 1691)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1691 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1692 (hd : (¬ 5 ∣ 1692)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1692 - q * 25).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1693 (hd : (¬ 5 ∣ 1693)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1693 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1694 (hd : (¬ 5 ∣ 1694)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1694 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1695 (hd : (¬ 5 ∣ 1695)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1695 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1696 (hd : (¬ 5 ∣ 1696)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1696 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1697 (hd : (¬ 5 ∣ 1697)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1697 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1698 (hd : (¬ 5 ∣ 1698)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1698 - q * 25).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_1699 (hd : (¬ 5 ∣ 1699)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1699 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1700 (hd : (¬ 5 ∣ 1700)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1700 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1701 (hd : (¬ 5 ∣ 1701)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1701 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1702 (hd : (¬ 5 ∣ 1702)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1702 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1703 (hd : (¬ 5 ∣ 1703)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1703 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1704 (hd : (¬ 5 ∣ 1704)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1704 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1705 (hd : (¬ 5 ∣ 1705)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1705 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1706 (hd : (¬ 5 ∣ 1706)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1706 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1707 (hd : (¬ 5 ∣ 1707)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1707 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1708 (hd : (¬ 5 ∣ 1708)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1708 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1709 (hd : (¬ 5 ∣ 1709)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1709 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1710 (hd : (¬ 5 ∣ 1710)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1710 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1711 (hd : (¬ 5 ∣ 1711)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1711 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1712 (hd : (¬ 5 ∣ 1712)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1712 - q * 25).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_1713 (hd : (¬ 5 ∣ 1713)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1713 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1714 (hd : (¬ 5 ∣ 1714)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1714 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1715 (hd : (¬ 5 ∣ 1715)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1715 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1716 (hd : (¬ 5 ∣ 1716)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1716 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1717 (hd : (¬ 5 ∣ 1717)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1717 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1718 (hd : (¬ 5 ∣ 1718)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1718 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1719 (hd : (¬ 5 ∣ 1719)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1719 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1720 (hd : (¬ 5 ∣ 1720)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1720 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1721 (hd : (¬ 5 ∣ 1721)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1721 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1722 (hd : (¬ 5 ∣ 1722)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1722 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1723 (hd : (¬ 5 ∣ 1723)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1723 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1724 (hd : (¬ 5 ∣ 1724)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1724 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1725 (hd : (¬ 5 ∣ 1725)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1725 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1726 (hd : (¬ 5 ∣ 1726)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1726 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1727 (hd : (¬ 5 ∣ 1727)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1727 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1728 (hd : (¬ 5 ∣ 1728)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1728 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1729 (hd : (¬ 5 ∣ 1729)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1729 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1730 (hd : (¬ 5 ∣ 1730)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1730 - q * 25).Prime :=
  absurd hd (by norm_num)

private theorem block_1581_1605 (m : ℕ) (hlo : 1581 ≤ m) (hhi : m ≤ 1605) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_1581 h0
  · exact exists_1582 h0
  · exact exists_1583 h0
  · exact exists_1584 h0
  · exact exists_1585 h0
  · exact exists_1586 h0
  · exact exists_1587 h0
  · exact exists_1588 h0
  · exact exists_1589 h0
  · exact exists_1590 h0
  · exact exists_1591 h0
  · exact exists_1592 h0
  · exact exists_1593 h0
  · exact exists_1594 h0
  · exact exists_1595 h0
  · exact exists_1596 h0
  · exact exists_1597 h0
  · exact exists_1598 h0
  · exact exists_1599 h0
  · exact exists_1600 h0
  · exact exists_1601 h0
  · exact exists_1602 h0
  · exact exists_1603 h0
  · exact exists_1604 h0
  · exact exists_1605 h0
private theorem block_1606_1630 (m : ℕ) (hlo : 1606 ≤ m) (hhi : m ≤ 1630) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_1606 h0
  · exact exists_1607 h0
  · exact exists_1608 h0
  · exact exists_1609 h0
  · exact exists_1610 h0
  · exact exists_1611 h0
  · exact exists_1612 h0
  · exact exists_1613 h0
  · exact exists_1614 h0
  · exact exists_1615 h0
  · exact exists_1616 h0
  · exact exists_1617 h0
  · exact exists_1618 h0
  · exact exists_1619 h0
  · exact exists_1620 h0
  · exact exists_1621 h0
  · exact exists_1622 h0
  · exact exists_1623 h0
  · exact exists_1624 h0
  · exact exists_1625 h0
  · exact exists_1626 h0
  · exact exists_1627 h0
  · exact exists_1628 h0
  · exact exists_1629 h0
  · exact exists_1630 h0
private theorem block_1631_1655 (m : ℕ) (hlo : 1631 ≤ m) (hhi : m ≤ 1655) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_1631 h0
  · exact exists_1632 h0
  · exact exists_1633 h0
  · exact exists_1634 h0
  · exact exists_1635 h0
  · exact exists_1636 h0
  · exact exists_1637 h0
  · exact exists_1638 h0
  · exact exists_1639 h0
  · exact exists_1640 h0
  · exact exists_1641 h0
  · exact exists_1642 h0
  · exact exists_1643 h0
  · exact exists_1644 h0
  · exact exists_1645 h0
  · exact exists_1646 h0
  · exact exists_1647 h0
  · exact exists_1648 h0
  · exact exists_1649 h0
  · exact exists_1650 h0
  · exact exists_1651 h0
  · exact exists_1652 h0
  · exact exists_1653 h0
  · exact exists_1654 h0
  · exact exists_1655 h0
private theorem block_1656_1680 (m : ℕ) (hlo : 1656 ≤ m) (hhi : m ≤ 1680) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_1676 h0
  · exact exists_1677 h0
  · exact exists_1678 h0
  · exact exists_1679 h0
  · exact exists_1680 h0
private theorem block_1681_1705 (m : ℕ) (hlo : 1681 ≤ m) (hhi : m ≤ 1705) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_1701 h0
  · exact exists_1702 h0
  · exact exists_1703 h0
  · exact exists_1704 h0
  · exact exists_1705 h0
private theorem block_1706_1730 (m : ℕ) (hlo : 1706 ≤ m) (hhi : m ≤ 1730) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_1726 h0
  · exact exists_1727 h0
  · exact exists_1728 h0
  · exact exists_1729 h0
  · exact exists_1730 h0

private theorem of_range (m : ℕ) (hlo : 1581 ≤ m) (hN : m ≤ 1730) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  rcases Nat.lt_or_ge m 1606 with h1606 | h1606
  · exact block_1581_1605 m hlo (Nat.lt_succ_iff.mp h1606) h0
  rcases Nat.lt_or_ge m 1631 with h1631 | h1631
  · exact block_1606_1630 m h1606 (Nat.lt_succ_iff.mp h1631) h0
  rcases Nat.lt_or_ge m 1656 with h1656 | h1656
  · exact block_1631_1655 m h1631 (Nat.lt_succ_iff.mp h1656) h0
  rcases Nat.lt_or_ge m 1681 with h1681 | h1681
  · exact block_1656_1680 m h1656 (Nat.lt_succ_iff.mp h1681) h0
  rcases Nat.lt_or_ge m 1706 with h1706 | h1706
  · exact block_1681_1705 m h1681 (Nat.lt_succ_iff.mp h1706) h0
  exact block_1706_1730 m h1706 hN h0

def H1 : Prop := ∀ m : ℕ, 1580 < m → m ≤ 1730 → (¬ 5 ∣ m) → ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

def H2 : Prop := ∀ m : ℕ, 1730 < m → (¬ 5 ∣ m) → ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 1581 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 1730
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
