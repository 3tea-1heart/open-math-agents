import OMAReductions.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306513.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1700 (cases in [1551, 1700]). -/

namespace OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1551 (ho : Odd 1551) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1551 + 2 :=
  ⟨37, 3067, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1552 (ho : Odd 1552) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1552 + 2 :=
  absurd ho (by decide)
private theorem exists_1553 (ho : Odd 1553) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1553 + 2 :=
  ⟨19, 3089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 (ho : Odd 1554) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1554 + 2 :=
  absurd ho (by decide)
private theorem exists_1555 (ho : Odd 1555) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1555 + 2 :=
  ⟨3, 3109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1556 (ho : Odd 1556) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1556 + 2 :=
  absurd ho (by decide)
private theorem exists_1557 (ho : Odd 1557) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1557 + 2 :=
  ⟨7, 3109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1558 (ho : Odd 1558) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1558 + 2 :=
  absurd ho (by decide)
private theorem exists_1559 (ho : Odd 1559) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1559 + 2 :=
  ⟨11, 3109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 (ho : Odd 1560) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1560 + 2 :=
  absurd ho (by decide)
private theorem exists_1561 (ho : Odd 1561) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1561 + 2 :=
  ⟨3, 3121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1562 (ho : Odd 1562) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1562 + 2 :=
  absurd ho (by decide)
private theorem exists_1563 (ho : Odd 1563) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1563 + 2 :=
  ⟨7, 3121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1564 (ho : Odd 1564) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1564 + 2 :=
  absurd ho (by decide)
private theorem exists_1565 (ho : Odd 1565) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1565 + 2 :=
  ⟨11, 3121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1566 (ho : Odd 1566) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1566 + 2 :=
  absurd ho (by decide)
private theorem exists_1567 (ho : Odd 1567) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1567 + 2 :=
  ⟨17, 3119, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1568 (ho : Odd 1568) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1568 + 2 :=
  absurd ho (by decide)
private theorem exists_1569 (ho : Odd 1569) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1569 + 2 :=
  ⟨3, 3137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1570 (ho : Odd 1570) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1570 + 2 :=
  absurd ho (by decide)
private theorem exists_1571 (ho : Odd 1571) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1571 + 2 :=
  ⟨7, 3137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 (ho : Odd 1572) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1572 + 2 :=
  absurd ho (by decide)
private theorem exists_1573 (ho : Odd 1573) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1573 + 2 :=
  ⟨11, 3137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1574 (ho : Odd 1574) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1574 + 2 :=
  absurd ho (by decide)
private theorem exists_1575 (ho : Odd 1575) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1575 + 2 :=
  ⟨31, 3121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1576 (ho : Odd 1576) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1576 + 2 :=
  absurd ho (by decide)
private theorem exists_1577 (ho : Odd 1577) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1577 + 2 :=
  ⟨19, 3137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1578 (ho : Odd 1578) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1578 + 2 :=
  absurd ho (by decide)
private theorem exists_1579 (ho : Odd 1579) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1579 + 2 :=
  ⟨23, 3137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1580 (ho : Odd 1580) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1580 + 2 :=
  absurd ho (by decide)
private theorem exists_1581 (ho : Odd 1581) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1581 + 2 :=
  ⟨43, 3121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1582 (ho : Odd 1582) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1582 + 2 :=
  absurd ho (by decide)
private theorem exists_1583 (ho : Odd 1583) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1583 + 2 :=
  ⟨5, 3163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 (ho : Odd 1584) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1584 + 2 :=
  absurd ho (by decide)
private theorem exists_1585 (ho : Odd 1585) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1585 + 2 :=
  ⟨3, 3169, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1586 (ho : Odd 1586) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1586 + 2 :=
  absurd ho (by decide)
private theorem exists_1587 (ho : Odd 1587) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1587 + 2 :=
  ⟨7, 3169, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1588 (ho : Odd 1588) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1588 + 2 :=
  absurd ho (by decide)
private theorem exists_1589 (ho : Odd 1589) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1589 + 2 :=
  ⟨11, 3169, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1590 (ho : Odd 1590) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1590 + 2 :=
  absurd ho (by decide)
private theorem exists_1591 (ho : Odd 1591) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1591 + 2 :=
  ⟨3, 3181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1592 (ho : Odd 1592) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1592 + 2 :=
  absurd ho (by decide)
private theorem exists_1593 (ho : Odd 1593) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1593 + 2 :=
  ⟨7, 3181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1594 (ho : Odd 1594) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1594 + 2 :=
  absurd ho (by decide)
private theorem exists_1595 (ho : Odd 1595) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1595 + 2 :=
  ⟨5, 3187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1596 (ho : Odd 1596) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1596 + 2 :=
  absurd ho (by decide)
private theorem exists_1597 (ho : Odd 1597) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1597 + 2 :=
  ⟨5, 3191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1598 (ho : Odd 1598) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1598 + 2 :=
  absurd ho (by decide)
private theorem exists_1599 (ho : Odd 1599) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1599 + 2 :=
  ⟨13, 3187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1600 (ho : Odd 1600) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1600 + 2 :=
  absurd ho (by decide)
private theorem exists_1601 (ho : Odd 1601) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1601 + 2 :=
  ⟨13, 3191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1602 (ho : Odd 1602) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1602 + 2 :=
  absurd ho (by decide)
private theorem exists_1603 (ho : Odd 1603) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1603 + 2 :=
  ⟨5, 3203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1604 (ho : Odd 1604) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1604 + 2 :=
  absurd ho (by decide)
private theorem exists_1605 (ho : Odd 1605) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1605 + 2 :=
  ⟨3, 3209, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1606 (ho : Odd 1606) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1606 + 2 :=
  absurd ho (by decide)
private theorem exists_1607 (ho : Odd 1607) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1607 + 2 :=
  ⟨7, 3209, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1608 (ho : Odd 1608) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1608 + 2 :=
  absurd ho (by decide)
private theorem exists_1609 (ho : Odd 1609) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1609 + 2 :=
  ⟨3, 3217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1610 (ho : Odd 1610) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1610 + 2 :=
  absurd ho (by decide)
private theorem exists_1611 (ho : Odd 1611) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1611 + 2 :=
  ⟨3, 3221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1612 (ho : Odd 1612) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1612 + 2 :=
  absurd ho (by decide)
private theorem exists_1613 (ho : Odd 1613) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1613 + 2 :=
  ⟨7, 3221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1614 (ho : Odd 1614) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1614 + 2 :=
  absurd ho (by decide)
private theorem exists_1615 (ho : Odd 1615) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1615 + 2 :=
  ⟨3, 3229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1616 (ho : Odd 1616) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1616 + 2 :=
  absurd ho (by decide)
private theorem exists_1617 (ho : Odd 1617) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1617 + 2 :=
  ⟨7, 3229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1618 (ho : Odd 1618) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1618 + 2 :=
  absurd ho (by decide)
private theorem exists_1619 (ho : Odd 1619) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1619 + 2 :=
  ⟨11, 3229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1620 (ho : Odd 1620) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1620 + 2 :=
  absurd ho (by decide)
private theorem exists_1621 (ho : Odd 1621) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1621 + 2 :=
  ⟨23, 3221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1622 (ho : Odd 1622) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1622 + 2 :=
  absurd ho (by decide)
private theorem exists_1623 (ho : Odd 1623) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1623 + 2 :=
  ⟨19, 3229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1624 (ho : Odd 1624) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1624 + 2 :=
  absurd ho (by decide)
private theorem exists_1625 (ho : Odd 1625) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1625 + 2 :=
  ⟨23, 3229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1626 (ho : Odd 1626) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1626 + 2 :=
  absurd ho (by decide)
private theorem exists_1627 (ho : Odd 1627) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1627 + 2 :=
  ⟨3, 3253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1628 (ho : Odd 1628) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1628 + 2 :=
  absurd ho (by decide)
private theorem exists_1629 (ho : Odd 1629) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1629 + 2 :=
  ⟨3, 3257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1630 (ho : Odd 1630) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1630 + 2 :=
  absurd ho (by decide)
private theorem exists_1631 (ho : Odd 1631) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1631 + 2 :=
  ⟨5, 3259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1632 (ho : Odd 1632) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1632 + 2 :=
  absurd ho (by decide)
private theorem exists_1633 (ho : Odd 1633) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1633 + 2 :=
  ⟨11, 3257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1634 (ho : Odd 1634) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1634 + 2 :=
  absurd ho (by decide)
private theorem exists_1635 (ho : Odd 1635) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1635 + 2 :=
  ⟨13, 3259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1636 (ho : Odd 1636) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1636 + 2 :=
  absurd ho (by decide)
private theorem exists_1637 (ho : Odd 1637) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1637 + 2 :=
  ⟨5, 3271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1638 (ho : Odd 1638) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1638 + 2 :=
  absurd ho (by decide)
private theorem exists_1639 (ho : Odd 1639) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1639 + 2 :=
  ⟨23, 3257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1640 (ho : Odd 1640) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1640 + 2 :=
  absurd ho (by decide)
private theorem exists_1641 (ho : Odd 1641) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1641 + 2 :=
  ⟨13, 3271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1642 (ho : Odd 1642) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1642 + 2 :=
  absurd ho (by decide)
private theorem exists_1643 (ho : Odd 1643) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1643 + 2 :=
  ⟨17, 3271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1644 (ho : Odd 1644) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1644 + 2 :=
  absurd ho (by decide)
private theorem exists_1645 (ho : Odd 1645) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1645 + 2 :=
  ⟨41, 3251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1646 (ho : Odd 1646) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1646 + 2 :=
  absurd ho (by decide)
private theorem exists_1647 (ho : Odd 1647) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1647 + 2 :=
  ⟨37, 3259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1648 (ho : Odd 1648) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1648 + 2 :=
  absurd ho (by decide)
private theorem exists_1649 (ho : Odd 1649) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1649 + 2 :=
  ⟨29, 3271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1650 (ho : Odd 1650) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1650 + 2 :=
  absurd ho (by decide)
private theorem exists_1651 (ho : Odd 1651) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1651 + 2 :=
  ⟨3, 3301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1652 (ho : Odd 1652) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1652 + 2 :=
  absurd ho (by decide)
private theorem exists_1653 (ho : Odd 1653) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1653 + 2 :=
  ⟨7, 3301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1654 (ho : Odd 1654) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1654 + 2 :=
  absurd ho (by decide)
private theorem exists_1655 (ho : Odd 1655) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1655 + 2 :=
  ⟨5, 3307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1656 (ho : Odd 1656) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1656 + 2 :=
  absurd ho (by decide)
private theorem exists_1657 (ho : Odd 1657) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1657 + 2 :=
  ⟨3, 3313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1658 (ho : Odd 1658) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1658 + 2 :=
  absurd ho (by decide)
private theorem exists_1659 (ho : Odd 1659) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1659 + 2 :=
  ⟨7, 3313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1660 (ho : Odd 1660) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1660 + 2 :=
  absurd ho (by decide)
private theorem exists_1661 (ho : Odd 1661) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1661 + 2 :=
  ⟨5, 3319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1662 (ho : Odd 1662) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1662 + 2 :=
  absurd ho (by decide)
private theorem exists_1663 (ho : Odd 1663) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1663 + 2 :=
  ⟨5, 3323, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1664 (ho : Odd 1664) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1664 + 2 :=
  absurd ho (by decide)
private theorem exists_1665 (ho : Odd 1665) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1665 + 2 :=
  ⟨3, 3329, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1666 (ho : Odd 1666) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1666 + 2 :=
  absurd ho (by decide)
private theorem exists_1667 (ho : Odd 1667) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1667 + 2 :=
  ⟨5, 3331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1668 (ho : Odd 1668) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1668 + 2 :=
  absurd ho (by decide)
private theorem exists_1669 (ho : Odd 1669) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1669 + 2 :=
  ⟨11, 3329, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1670 (ho : Odd 1670) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1670 + 2 :=
  absurd ho (by decide)
private theorem exists_1671 (ho : Odd 1671) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1671 + 2 :=
  ⟨13, 3331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1672 (ho : Odd 1672) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1672 + 2 :=
  absurd ho (by decide)
private theorem exists_1673 (ho : Odd 1673) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1673 + 2 :=
  ⟨5, 3343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1674 (ho : Odd 1674) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1674 + 2 :=
  absurd ho (by decide)
private theorem exists_1675 (ho : Odd 1675) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1675 + 2 :=
  ⟨5, 3347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1676 (ho : Odd 1676) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1676 + 2 :=
  absurd ho (by decide)
private theorem exists_1677 (ho : Odd 1677) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1677 + 2 :=
  ⟨13, 3343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1678 (ho : Odd 1678) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1678 + 2 :=
  absurd ho (by decide)
private theorem exists_1679 (ho : Odd 1679) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1679 + 2 :=
  ⟨13, 3347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1680 (ho : Odd 1680) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1680 + 2 :=
  absurd ho (by decide)
private theorem exists_1681 (ho : Odd 1681) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1681 + 2 :=
  ⟨3, 3361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1682 (ho : Odd 1682) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1682 + 2 :=
  absurd ho (by decide)
private theorem exists_1683 (ho : Odd 1683) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1683 + 2 :=
  ⟨7, 3361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1684 (ho : Odd 1684) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1684 + 2 :=
  absurd ho (by decide)
private theorem exists_1685 (ho : Odd 1685) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1685 + 2 :=
  ⟨11, 3361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1686 (ho : Odd 1686) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1686 + 2 :=
  absurd ho (by decide)
private theorem exists_1687 (ho : Odd 1687) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1687 + 2 :=
  ⟨3, 3373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1688 (ho : Odd 1688) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1688 + 2 :=
  absurd ho (by decide)
private theorem exists_1689 (ho : Odd 1689) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1689 + 2 :=
  ⟨7, 3373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1690 (ho : Odd 1690) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1690 + 2 :=
  absurd ho (by decide)
private theorem exists_1691 (ho : Odd 1691) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1691 + 2 :=
  ⟨11, 3373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1692 (ho : Odd 1692) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1692 + 2 :=
  absurd ho (by decide)
private theorem exists_1693 (ho : Odd 1693) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1693 + 2 :=
  ⟨17, 3371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1694 (ho : Odd 1694) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1694 + 2 :=
  absurd ho (by decide)
private theorem exists_1695 (ho : Odd 1695) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1695 + 2 :=
  ⟨3, 3389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1696 (ho : Odd 1696) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1696 + 2 :=
  absurd ho (by decide)
private theorem exists_1697 (ho : Odd 1697) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1697 + 2 :=
  ⟨5, 3391, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1698 (ho : Odd 1698) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1698 + 2 :=
  absurd ho (by decide)
private theorem exists_1699 (ho : Odd 1699) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1699 + 2 :=
  ⟨11, 3389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1700 (ho : Odd 1700) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1700 + 2 :=
  absurd ho (by decide)

private theorem block_1551_1575 (n : ℕ) (hlo : 1551 ≤ n) (hhi : n ≤ 1575) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_1551 h0
  · exact exists_1552 h0
  · exact exists_1553 h0
  · exact exists_1554 h0
  · exact exists_1555 h0
  · exact exists_1556 h0
  · exact exists_1557 h0
  · exact exists_1558 h0
  · exact exists_1559 h0
  · exact exists_1560 h0
  · exact exists_1561 h0
  · exact exists_1562 h0
  · exact exists_1563 h0
  · exact exists_1564 h0
  · exact exists_1565 h0
  · exact exists_1566 h0
  · exact exists_1567 h0
  · exact exists_1568 h0
  · exact exists_1569 h0
  · exact exists_1570 h0
  · exact exists_1571 h0
  · exact exists_1572 h0
  · exact exists_1573 h0
  · exact exists_1574 h0
  · exact exists_1575 h0
private theorem block_1576_1600 (n : ℕ) (hlo : 1576 ≤ n) (hhi : n ≤ 1600) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_1576 h0
  · exact exists_1577 h0
  · exact exists_1578 h0
  · exact exists_1579 h0
  · exact exists_1580 h0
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
private theorem block_1601_1625 (n : ℕ) (hlo : 1601 ≤ n) (hhi : n ≤ 1625) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_1601 h0
  · exact exists_1602 h0
  · exact exists_1603 h0
  · exact exists_1604 h0
  · exact exists_1605 h0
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
private theorem block_1626_1650 (n : ℕ) (hlo : 1626 ≤ n) (hhi : n ≤ 1650) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_1626 h0
  · exact exists_1627 h0
  · exact exists_1628 h0
  · exact exists_1629 h0
  · exact exists_1630 h0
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
private theorem block_1651_1675 (n : ℕ) (hlo : 1651 ≤ n) (hhi : n ≤ 1675) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_1676_1700 (n : ℕ) (hlo : 1676 ≤ n) (hhi : n ≤ 1700) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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

private theorem of_range (n : ℕ) (hlo : 1551 ≤ n) (hN : n ≤ 1700) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  rcases Nat.lt_or_ge n 1576 with h1576 | h1576
  · exact block_1551_1575 n hlo (Nat.lt_succ_iff.mp h1576) h0
  rcases Nat.lt_or_ge n 1601 with h1601 | h1601
  · exact block_1576_1600 n h1576 (Nat.lt_succ_iff.mp h1601) h0
  rcases Nat.lt_or_ge n 1626 with h1626 | h1626
  · exact block_1601_1625 n h1601 (Nat.lt_succ_iff.mp h1626) h0
  rcases Nat.lt_or_ge n 1651 with h1651 | h1651
  · exact block_1626_1650 n h1626 (Nat.lt_succ_iff.mp h1651) h0
  rcases Nat.lt_or_ge n 1676 with h1676 | h1676
  · exact block_1651_1675 n h1651 (Nat.lt_succ_iff.mp h1676) h0
  exact block_1676_1700 n h1676 hN h0

def H1 : Prop := ∀ n : ℕ, 1550 < n → n ≤ 1700 → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2

def H2 : Prop := ∀ n : ℕ, 1700 < n → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1551 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1700
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
