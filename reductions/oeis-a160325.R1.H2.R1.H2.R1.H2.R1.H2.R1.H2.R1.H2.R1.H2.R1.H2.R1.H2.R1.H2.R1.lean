import OMAReductions.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a160325.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1700 (cases in [1551, 1700]). -/

namespace OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1551 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1551 :=
  ⟨0, 15, 21, by norm_num⟩
private theorem exists_1552 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1552 :=
  ⟨1, 15, 21, by norm_num⟩
private theorem exists_1553 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1553 :=
  ⟨4, 18, 13, by norm_num⟩
private theorem exists_1554 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1554 :=
  ⟨2, 15, 21, by norm_num⟩
private theorem exists_1555 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1555 :=
  ⟨15, 5, 30, by norm_num⟩
private theorem exists_1556 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1556 :=
  ⟨0, 3, 32, by norm_num⟩
private theorem exists_1557 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1557 :=
  ⟨1, 3, 32, by norm_num⟩
private theorem exists_1558 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1558 :=
  ⟨5, 18, 13, by norm_num⟩
private theorem exists_1559 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1559 :=
  ⟨2, 3, 32, by norm_num⟩
private theorem exists_1560 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1560 :=
  ⟨7, 17, 16, by norm_num⟩
private theorem exists_1561 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1561 :=
  ⟨0, 19, 9, by norm_num⟩
private theorem exists_1562 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1562 :=
  ⟨0, 10, 28, by norm_num⟩
private theorem exists_1563 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1563 :=
  ⟨1, 10, 28, by norm_num⟩
private theorem exists_1564 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1564 :=
  ⟨0, 11, 27, by norm_num⟩
private theorem exists_1565 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1565 :=
  ⟨1, 11, 27, by norm_num⟩
private theorem exists_1566 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1566 :=
  ⟨0, 14, 23, by norm_num⟩
private theorem exists_1567 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1567 :=
  ⟨1, 14, 23, by norm_num⟩
private theorem exists_1568 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1568 :=
  ⟨3, 10, 28, by norm_num⟩
private theorem exists_1569 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1569 :=
  ⟨2, 14, 23, by norm_num⟩
private theorem exists_1570 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1570 :=
  ⟨0, 6, 31, by norm_num⟩
private theorem exists_1571 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1571 :=
  ⟨0, 9, 29, by norm_num⟩
private theorem exists_1572 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1572 :=
  ⟨1, 9, 29, by norm_num⟩
private theorem exists_1573 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1573 :=
  ⟨2, 6, 31, by norm_num⟩
private theorem exists_1574 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1574 :=
  ⟨2, 9, 29, by norm_num⟩
private theorem exists_1575 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1575 :=
  ⟨10, 0, 32, by norm_num⟩
private theorem exists_1576 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1576 :=
  ⟨3, 6, 31, by norm_num⟩
private theorem exists_1577 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1577 :=
  ⟨0, 12, 26, by norm_num⟩
private theorem exists_1578 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1578 :=
  ⟨1, 12, 26, by norm_num⟩
private theorem exists_1579 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1579 :=
  ⟨5, 11, 27, by norm_num⟩
private theorem exists_1580 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1580 :=
  ⟨2, 12, 26, by norm_num⟩
private theorem exists_1581 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1581 :=
  ⟨0, 17, 17, by norm_num⟩
private theorem exists_1582 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1582 :=
  ⟨1, 17, 17, by norm_num⟩
private theorem exists_1583 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1583 :=
  ⟨0, 18, 14, by norm_num⟩
private theorem exists_1584 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1584 :=
  ⟨0, 4, 32, by norm_num⟩
private theorem exists_1585 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1585 :=
  ⟨1, 4, 32, by norm_num⟩
private theorem exists_1586 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1586 :=
  ⟨2, 18, 14, by norm_num⟩
private theorem exists_1587 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1587 :=
  ⟨2, 4, 32, by norm_num⟩
private theorem exists_1588 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1588 :=
  ⟨9, 18, 13, by norm_num⟩
private theorem exists_1589 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1589 :=
  ⟨0, 19, 10, by norm_num⟩
private theorem exists_1590 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1590 :=
  ⟨1, 19, 10, by norm_num⟩
private theorem exists_1591 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1591 :=
  ⟨0, 8, 30, by norm_num⟩
private theorem exists_1592 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1592 :=
  ⟨1, 8, 30, by norm_num⟩
private theorem exists_1593 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1593 :=
  ⟨4, 18, 14, by norm_num⟩
private theorem exists_1594 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1594 :=
  ⟨2, 8, 30, by norm_num⟩
private theorem exists_1595 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1595 :=
  ⟨3, 19, 10, by norm_num⟩
private theorem exists_1596 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1596 :=
  ⟨5, 17, 17, by norm_num⟩
private theorem exists_1597 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1597 :=
  ⟨3, 8, 30, by norm_num⟩
private theorem exists_1598 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1598 :=
  ⟨5, 18, 14, by norm_num⟩
private theorem exists_1599 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1599 :=
  ⟨4, 19, 10, by norm_num⟩
private theorem exists_1600 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1600 :=
  ⟨0, 20, 0, by norm_num⟩
private theorem exists_1601 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1601 :=
  ⟨0, 13, 25, by norm_num⟩
private theorem exists_1602 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1602 :=
  ⟨1, 13, 25, by norm_num⟩
private theorem exists_1603 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1603 :=
  ⟨2, 20, 0, by norm_num⟩
private theorem exists_1604 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1604 :=
  ⟨2, 13, 25, by norm_num⟩
private theorem exists_1605 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1605 :=
  ⟨0, 20, 2, by norm_num⟩
private theorem exists_1606 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1606 :=
  ⟨1, 20, 2, by norm_num⟩
private theorem exists_1607 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1607 :=
  ⟨3, 13, 25, by norm_num⟩
private theorem exists_1608 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1608 :=
  ⟨2, 20, 2, by norm_num⟩
private theorem exists_1609 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1609 :=
  ⟨7, 17, 17, by norm_num⟩
private theorem exists_1610 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1610 :=
  ⟨4, 20, 0, by norm_num⟩
private theorem exists_1611 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1611 :=
  ⟨3, 20, 2, by norm_num⟩
private theorem exists_1612 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1612 :=
  ⟨0, 20, 3, by norm_num⟩
private theorem exists_1613 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1613 :=
  ⟨1, 20, 3, by norm_num⟩
private theorem exists_1614 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1614 :=
  ⟨0, 16, 20, by norm_num⟩
private theorem exists_1615 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1615 :=
  ⟨0, 15, 22, by norm_num⟩
private theorem exists_1616 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1616 :=
  ⟨1, 15, 22, by norm_num⟩
private theorem exists_1617 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1617 :=
  ⟨0, 0, 33, by norm_num⟩
private theorem exists_1618 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1618 :=
  ⟨1, 0, 33, by norm_num⟩
private theorem exists_1619 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1619 :=
  ⟨7, 8, 30, by norm_num⟩
private theorem exists_1620 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1620 :=
  ⟨0, 5, 32, by norm_num⟩
private theorem exists_1621 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1621 :=
  ⟨0, 1, 33, by norm_num⟩
private theorem exists_1622 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1622 :=
  ⟨0, 7, 31, by norm_num⟩
private theorem exists_1623 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1623 :=
  ⟨1, 7, 31, by norm_num⟩
private theorem exists_1624 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1624 :=
  ⟨2, 1, 33, by norm_num⟩
private theorem exists_1625 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1625 :=
  ⟨2, 7, 31, by norm_num⟩
private theorem exists_1626 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1626 :=
  ⟨0, 18, 15, by norm_num⟩
private theorem exists_1627 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1627 :=
  ⟨1, 18, 15, by norm_num⟩
private theorem exists_1628 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1628 :=
  ⟨3, 7, 31, by norm_num⟩
private theorem exists_1629 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1629 :=
  ⟨2, 18, 15, by norm_num⟩
private theorem exists_1630 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1630 :=
  ⟨4, 5, 32, by norm_num⟩
private theorem exists_1631 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1631 :=
  ⟨4, 1, 33, by norm_num⟩
private theorem exists_1632 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1632 :=
  ⟨3, 18, 15, by norm_num⟩
private theorem exists_1633 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1633 :=
  ⟨0, 2, 33, by norm_num⟩
private theorem exists_1634 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1634 :=
  ⟨1, 2, 33, by norm_num⟩
private theorem exists_1635 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1635 :=
  ⟨0, 20, 5, by norm_num⟩
private theorem exists_1636 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1636 :=
  ⟨0, 14, 24, by norm_num⟩
private theorem exists_1637 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1637 :=
  ⟨1, 14, 24, by norm_num⟩
private theorem exists_1638 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1638 :=
  ⟨2, 20, 5, by norm_num⟩
private theorem exists_1639 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1639 :=
  ⟨2, 14, 24, by norm_num⟩
private theorem exists_1640 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1640 :=
  ⟨7, 20, 3, by norm_num⟩
private theorem exists_1641 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1641 :=
  ⟨3, 20, 5, by norm_num⟩
private theorem exists_1642 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1642 :=
  ⟨3, 14, 24, by norm_num⟩
private theorem exists_1643 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1643 :=
  ⟨4, 2, 33, by norm_num⟩
private theorem exists_1644 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1644 :=
  ⟨10, 19, 10, by norm_num⟩
private theorem exists_1645 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1645 :=
  ⟨4, 20, 5, by norm_num⟩
private theorem exists_1646 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1646 :=
  ⟨0, 11, 28, by norm_num⟩
private theorem exists_1647 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1647 :=
  ⟨0, 10, 29, by norm_num⟩
private theorem exists_1648 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1648 :=
  ⟨1, 10, 29, by norm_num⟩
private theorem exists_1649 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1649 :=
  ⟨2, 11, 28, by norm_num⟩
private theorem exists_1650 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1650 :=
  ⟨2, 10, 29, by norm_num⟩
private theorem exists_1651 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1651 :=
  ⟨0, 20, 6, by norm_num⟩
private theorem exists_1652 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1652 :=
  ⟨1, 20, 6, by norm_num⟩
private theorem exists_1653 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1653 :=
  ⟨0, 3, 33, by norm_num⟩
private theorem exists_1654 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1654 :=
  ⟨0, 19, 12, by norm_num⟩
private theorem exists_1655 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1655 :=
  ⟨1, 19, 12, by norm_num⟩
private theorem exists_1656 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1656 :=
  ⟨0, 12, 27, by norm_num⟩
private theorem exists_1657 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1657 :=
  ⟨1, 12, 27, by norm_num⟩
private theorem exists_1658 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1658 :=
  ⟨8, 7, 31, by norm_num⟩
private theorem exists_1659 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1659 :=
  ⟨0, 9, 30, by norm_num⟩
private theorem exists_1660 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1660 :=
  ⟨1, 9, 30, by norm_num⟩
private theorem exists_1661 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1661 :=
  ⟨4, 20, 6, by norm_num⟩
private theorem exists_1662 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1662 :=
  ⟨2, 9, 30, by norm_num⟩
private theorem exists_1663 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1663 :=
  ⟨4, 3, 33, by norm_num⟩
private theorem exists_1664 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1664 :=
  ⟨0, 6, 32, by norm_num⟩
private theorem exists_1665 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1665 :=
  ⟨1, 6, 32, by norm_num⟩
private theorem exists_1666 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1666 :=
  ⟨4, 12, 27, by norm_num⟩
private theorem exists_1667 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1667 :=
  ⟨2, 6, 32, by norm_num⟩
private theorem exists_1668 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1668 :=
  ⟨5, 3, 33, by norm_num⟩
private theorem exists_1669 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1669 :=
  ⟨4, 9, 30, by norm_num⟩
private theorem exists_1670 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1670 :=
  ⟨0, 20, 7, by norm_num⟩
private theorem exists_1671 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1671 :=
  ⟨1, 20, 7, by norm_num⟩
private theorem exists_1672 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1672 :=
  ⟨0, 18, 16, by norm_num⟩
private theorem exists_1673 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1673 :=
  ⟨1, 18, 16, by norm_num⟩
private theorem exists_1674 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1674 :=
  ⟨4, 6, 32, by norm_num⟩
private theorem exists_1675 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1675 :=
  ⟨0, 16, 21, by norm_num⟩
private theorem exists_1676 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1676 :=
  ⟨1, 16, 21, by norm_num⟩
private theorem exists_1677 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1677 :=
  ⟨0, 13, 26, by norm_num⟩
private theorem exists_1678 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1678 :=
  ⟨1, 13, 26, by norm_num⟩
private theorem exists_1679 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1679 :=
  ⟨5, 6, 32, by norm_num⟩
private theorem exists_1680 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1680 :=
  ⟨2, 13, 26, by norm_num⟩
private theorem exists_1681 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1681 :=
  ⟨0, 4, 33, by norm_num⟩
private theorem exists_1682 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1682 :=
  ⟨0, 8, 31, by norm_num⟩
private theorem exists_1683 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1683 :=
  ⟨1, 8, 31, by norm_num⟩
private theorem exists_1684 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1684 :=
  ⟨2, 4, 33, by norm_num⟩
private theorem exists_1685 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1685 :=
  ⟨2, 8, 31, by norm_num⟩
private theorem exists_1686 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1686 :=
  ⟨11, 5, 32, by norm_num⟩
private theorem exists_1687 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1687 :=
  ⟨3, 4, 33, by norm_num⟩
private theorem exists_1688 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1688 :=
  ⟨0, 17, 19, by norm_num⟩
private theorem exists_1689 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1689 :=
  ⟨1, 17, 19, by norm_num⟩
private theorem exists_1690 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1690 :=
  ⟨5, 16, 21, by norm_num⟩
private theorem exists_1691 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1691 :=
  ⟨0, 19, 13, by norm_num⟩
private theorem exists_1692 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1692 :=
  ⟨0, 20, 8, by norm_num⟩
private theorem exists_1693 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1693 :=
  ⟨1, 20, 8, by norm_num⟩
private theorem exists_1694 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1694 :=
  ⟨2, 19, 13, by norm_num⟩
private theorem exists_1695 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1695 :=
  ⟨2, 20, 8, by norm_num⟩
private theorem exists_1696 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1696 :=
  ⟨5, 4, 33, by norm_num⟩
private theorem exists_1697 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1697 :=
  ⟨3, 19, 13, by norm_num⟩
private theorem exists_1698 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1698 :=
  ⟨3, 20, 8, by norm_num⟩
private theorem exists_1699 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1699 :=
  ⟨9, 19, 12, by norm_num⟩
private theorem exists_1700 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1700 :=
  ⟨7, 18, 16, by norm_num⟩

private theorem block_1551_1575 (n : ℕ) (hlo : 1551 ≤ n) (hhi : n ≤ 1575) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_1551
  · exact exists_1552
  · exact exists_1553
  · exact exists_1554
  · exact exists_1555
  · exact exists_1556
  · exact exists_1557
  · exact exists_1558
  · exact exists_1559
  · exact exists_1560
  · exact exists_1561
  · exact exists_1562
  · exact exists_1563
  · exact exists_1564
  · exact exists_1565
  · exact exists_1566
  · exact exists_1567
  · exact exists_1568
  · exact exists_1569
  · exact exists_1570
  · exact exists_1571
  · exact exists_1572
  · exact exists_1573
  · exact exists_1574
  · exact exists_1575
private theorem block_1576_1600 (n : ℕ) (hlo : 1576 ≤ n) (hhi : n ≤ 1600) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_1576
  · exact exists_1577
  · exact exists_1578
  · exact exists_1579
  · exact exists_1580
  · exact exists_1581
  · exact exists_1582
  · exact exists_1583
  · exact exists_1584
  · exact exists_1585
  · exact exists_1586
  · exact exists_1587
  · exact exists_1588
  · exact exists_1589
  · exact exists_1590
  · exact exists_1591
  · exact exists_1592
  · exact exists_1593
  · exact exists_1594
  · exact exists_1595
  · exact exists_1596
  · exact exists_1597
  · exact exists_1598
  · exact exists_1599
  · exact exists_1600
private theorem block_1601_1625 (n : ℕ) (hlo : 1601 ≤ n) (hhi : n ≤ 1625) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_1601
  · exact exists_1602
  · exact exists_1603
  · exact exists_1604
  · exact exists_1605
  · exact exists_1606
  · exact exists_1607
  · exact exists_1608
  · exact exists_1609
  · exact exists_1610
  · exact exists_1611
  · exact exists_1612
  · exact exists_1613
  · exact exists_1614
  · exact exists_1615
  · exact exists_1616
  · exact exists_1617
  · exact exists_1618
  · exact exists_1619
  · exact exists_1620
  · exact exists_1621
  · exact exists_1622
  · exact exists_1623
  · exact exists_1624
  · exact exists_1625
private theorem block_1626_1650 (n : ℕ) (hlo : 1626 ≤ n) (hhi : n ≤ 1650) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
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
  · exact exists_1646
  · exact exists_1647
  · exact exists_1648
  · exact exists_1649
  · exact exists_1650
private theorem block_1651_1675 (n : ℕ) (hlo : 1651 ≤ n) (hhi : n ≤ 1675) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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

private theorem of_range (n : ℕ) (hlo : 1551 ≤ n) (hN : n ≤ 1700) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  rcases Nat.lt_or_ge n 1576 with h1576 | h1576
  · exact block_1551_1575 n hlo (Nat.lt_succ_iff.mp h1576)
  rcases Nat.lt_or_ge n 1601 with h1601 | h1601
  · exact block_1576_1600 n h1576 (Nat.lt_succ_iff.mp h1601)
  rcases Nat.lt_or_ge n 1626 with h1626 | h1626
  · exact block_1601_1625 n h1601 (Nat.lt_succ_iff.mp h1626)
  rcases Nat.lt_or_ge n 1651 with h1651 | h1651
  · exact block_1626_1650 n h1626 (Nat.lt_succ_iff.mp h1651)
  rcases Nat.lt_or_ge n 1676 with h1676 | h1676
  · exact block_1651_1675 n h1651 (Nat.lt_succ_iff.mp h1676)
  exact block_1676_1700 n h1676 hN

def H1 : Prop := ∀ n : ℕ, 1550 < n → n ≤ 1700 → ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n

def H2 : Prop := ∀ n : ℕ, 1700 < n → ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1551 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1700
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
