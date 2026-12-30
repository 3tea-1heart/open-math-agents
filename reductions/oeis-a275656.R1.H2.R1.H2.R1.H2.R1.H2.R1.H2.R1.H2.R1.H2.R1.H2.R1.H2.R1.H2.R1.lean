import OMAReductions.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275656.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1700 (cases in [1551, 1700]). -/

namespace OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1551 (h0 : 0 < 1551) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1551 :=
  ⟨0, 1, 18, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1552 (h0 : 0 < 1552) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1552 :=
  ⟨1, 1, 5, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1553 (h0 : 0 < 1553) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1553 :=
  ⟨0, 0, 16, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 (h0 : 0 < 1554) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1554 :=
  ⟨0, 0, 23, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1555 (h0 : 0 < 1555) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1555 :=
  ⟨0, 1, 23, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1556 (h0 : 0 < 1556) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1556 :=
  ⟨0, 3, 5, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1557 (h0 : 0 < 1557) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1557 :=
  ⟨0, 0, 20, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1558 (h0 : 0 < 1558) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1558 :=
  ⟨0, 0, 6, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1559 (h0 : 0 < 1559) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1559 :=
  ⟨0, 1, 6, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 (h0 : 0 < 1560) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1560 :=
  ⟨1, 0, 10, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1561 (h0 : 0 < 1561) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1561 :=
  ⟨0, 2, 20, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1562 (h0 : 0 < 1562) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1562 :=
  ⟨0, 2, 6, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1563 (h0 : 0 < 1563) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1563 :=
  ⟨0, 3, 23, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1564 (h0 : 0 < 1564) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1564 :=
  ⟨0, 5, 13, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1565 (h0 : 0 < 1565) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1565 :=
  ⟨1, 1, 3, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1566 (h0 : 0 < 1566) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1566 :=
  ⟨0, 0, 11, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1567 (h0 : 0 < 1567) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1567 :=
  ⟨0, 1, 11, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1568 (h0 : 0 < 1568) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1568 :=
  ⟨2, 0, 4, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1569 (h0 : 0 < 1569) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1569 :=
  ⟨0, 0, 28, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1570 (h0 : 0 < 1570) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1570 :=
  ⟨0, 1, 28, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1571 (h0 : 0 < 1571) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1571 :=
  ⟨0, 0, 7, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 (h0 : 0 < 1572) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1572 :=
  ⟨0, 1, 7, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1573 (h0 : 0 < 1573) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1573 :=
  ⟨0, 2, 28, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1574 (h0 : 0 < 1574) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1574 :=
  ⟨0, 0, 22, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1575 (h0 : 0 < 1575) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1575 :=
  ⟨0, 1, 22, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1576 (h0 : 0 < 1576) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1576 :=
  ⟨1, 1, 14, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1577 (h0 : 0 < 1577) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1577 :=
  ⟨0, 0, 26, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1578 (h0 : 0 < 1578) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1578 :=
  ⟨0, 1, 26, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1579 (h0 : 0 < 1579) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1579 :=
  ⟨0, 5, 23, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1580 (h0 : 0 < 1580) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1580 :=
  ⟨0, 3, 7, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1581 (h0 : 0 < 1581) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1581 :=
  ⟨0, 2, 26, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1582 (h0 : 0 < 1582) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1582 :=
  ⟨0, 4, 11, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1583 (h0 : 0 < 1583) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1583 :=
  ⟨0, 3, 22, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 (h0 : 0 < 1584) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1584 :=
  ⟨1, 1, 13, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1585 (h0 : 0 < 1585) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1585 :=
  ⟨0, 4, 28, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1586 (h0 : 0 < 1586) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1586 :=
  ⟨0, 0, 8, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1587 (h0 : 0 < 1587) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1587 :=
  ⟨0, 0, 19, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1588 (h0 : 0 < 1588) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1588 :=
  ⟨0, 1, 19, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1589 (h0 : 0 < 1589) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1589 :=
  ⟨0, 0, 12, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1590 (h0 : 0 < 1590) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1590 :=
  ⟨0, 1, 12, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1591 (h0 : 0 < 1591) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1591 :=
  ⟨0, 2, 19, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1592 (h0 : 0 < 1592) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1592 :=
  ⟨1, 0, 6, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1593 (h0 : 0 < 1593) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1593 :=
  ⟨0, 2, 12, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1594 (h0 : 0 < 1594) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1594 :=
  ⟨0, 5, 28, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1595 (h0 : 0 < 1595) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1595 :=
  ⟨0, 0, 15, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1596 (h0 : 0 < 1596) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1596 :=
  ⟨0, 1, 15, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1597 (h0 : 0 < 1597) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1597 :=
  ⟨1, 3, 3, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1598 (h0 : 0 < 1598) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1598 :=
  ⟨0, 0, 21, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1599 (h0 : 0 < 1599) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1599 :=
  ⟨0, 1, 21, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1600 (h0 : 0 < 1600) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1600 :=
  ⟨2, 1, 7, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1601 (h0 : 0 < 1601) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1601 :=
  ⟨0, 0, 0, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1602 (h0 : 0 < 1602) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1602 :=
  ⟨0, 0, 1, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1603 (h0 : 0 < 1603) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1603 :=
  ⟨0, 0, 9, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1604 (h0 : 0 < 1604) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1604 :=
  ⟨0, 1, 9, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1605 (h0 : 0 < 1605) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1605 :=
  ⟨0, 0, 2, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1606 (h0 : 0 < 1606) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1606 :=
  ⟨0, 1, 2, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1607 (h0 : 0 < 1607) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1607 :=
  ⟨0, 2, 9, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1608 (h0 : 0 < 1608) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1608 :=
  ⟨1, 0, 1, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1609 (h0 : 0 < 1609) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1609 :=
  ⟨0, 2, 2, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1610 (h0 : 0 < 1610) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1610 :=
  ⟨0, 0, 3, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1611 (h0 : 0 < 1611) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1611 :=
  ⟨0, 1, 3, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1612 (h0 : 0 < 1612) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1612 :=
  ⟨0, 3, 9, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1613 (h0 : 0 < 1613) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1613 :=
  ⟨0, 6, 26, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1614 (h0 : 0 < 1614) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1614 :=
  ⟨0, 0, 13, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1615 (h0 : 0 < 1615) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1615 :=
  ⟨0, 1, 13, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1616 (h0 : 0 < 1616) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1616 :=
  ⟨1, 3, 13, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1617 (h0 : 0 < 1617) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1617 :=
  ⟨0, 0, 4, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1618 (h0 : 0 < 1618) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1618 :=
  ⟨0, 1, 4, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1619 (h0 : 0 < 1619) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1619 :=
  ⟨0, 0, 23, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1620 (h0 : 0 < 1620) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1620 :=
  ⟨0, 1, 23, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1621 (h0 : 0 < 1621) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1621 :=
  ⟨0, 0, 18, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1622 (h0 : 0 < 1622) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1622 :=
  ⟨0, 0, 10, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1623 (h0 : 0 < 1623) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1623 :=
  ⟨0, 1, 10, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1624 (h0 : 0 < 1624) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1624 :=
  ⟨1, 0, 9, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1625 (h0 : 0 < 1625) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1625 :=
  ⟨0, 2, 18, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1626 (h0 : 0 < 1626) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1626 :=
  ⟨0, 0, 5, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1627 (h0 : 0 < 1627) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1627 :=
  ⟨0, 1, 5, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1628 (h0 : 0 < 1628) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1628 :=
  ⟨0, 3, 23, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1629 (h0 : 0 < 1629) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1629 :=
  ⟨1, 0, 8, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1630 (h0 : 0 < 1630) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1630 :=
  ⟨0, 0, 27, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1631 (h0 : 0 < 1631) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1631 :=
  ⟨0, 1, 27, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1632 (h0 : 0 < 1632) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1632 :=
  ⟨2, 0, 1, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1633 (h0 : 0 < 1633) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1633 :=
  ⟨0, 4, 4, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1634 (h0 : 0 < 1634) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1634 :=
  ⟨0, 2, 27, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1635 (h0 : 0 < 1635) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1635 :=
  ⟨0, 3, 5, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1636 (h0 : 0 < 1636) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1636 :=
  ⟨0, 7, 19, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1637 (h0 : 0 < 1637) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1637 :=
  ⟨0, 0, 6, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1638 (h0 : 0 < 1638) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1638 :=
  ⟨0, 0, 26, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1639 (h0 : 0 < 1639) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1639 :=
  ⟨0, 1, 26, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1640 (h0 : 0 < 1640) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1640 :=
  ⟨1, 0, 3, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1641 (h0 : 0 < 1641) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1641 :=
  ⟨0, 0, 14, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1642 (h0 : 0 < 1642) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1642 :=
  ⟨0, 1, 14, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1643 (h0 : 0 < 1643) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1643 :=
  ⟨0, 0, 11, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1644 (h0 : 0 < 1644) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1644 :=
  ⟨0, 1, 11, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1645 (h0 : 0 < 1645) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1645 :=
  ⟨0, 2, 14, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1646 (h0 : 0 < 1646) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1646 :=
  ⟨0, 3, 6, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1647 (h0 : 0 < 1647) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1647 :=
  ⟨0, 2, 11, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1648 (h0 : 0 < 1648) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1648 :=
  ⟨1, 1, 7, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1649 (h0 : 0 < 1649) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1649 :=
  ⟨1, 2, 15, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1650 (h0 : 0 < 1650) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1650 :=
  ⟨0, 0, 7, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1651 (h0 : 0 < 1651) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1651 :=
  ⟨0, 1, 7, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1652 (h0 : 0 < 1652) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1652 :=
  ⟨0, 3, 11, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1653 (h0 : 0 < 1653) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1653 :=
  ⟨0, 4, 6, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1654 (h0 : 0 < 1654) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1654 :=
  ⟨0, 2, 7, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1655 (h0 : 0 < 1655) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1655 :=
  ⟨0, 5, 27, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1656 (h0 : 0 < 1656) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1656 :=
  ⟨1, 2, 3, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1657 (h0 : 0 < 1657) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1657 :=
  ⟨0, 4, 14, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1658 (h0 : 0 < 1658) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1658 :=
  ⟨0, 0, 19, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1659 (h0 : 0 < 1659) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1659 :=
  ⟨0, 0, 17, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1660 (h0 : 0 < 1660) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1660 :=
  ⟨0, 1, 17, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1661 (h0 : 0 < 1661) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1661 :=
  ⟨1, 0, 18, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1662 (h0 : 0 < 1662) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1662 :=
  ⟨0, 2, 19, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1663 (h0 : 0 < 1663) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1663 :=
  ⟨0, 2, 17, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1664 (h0 : 0 < 1664) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1664 :=
  ⟨3, 0, 0, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1665 (h0 : 0 < 1665) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1665 :=
  ⟨0, 0, 8, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1666 (h0 : 0 < 1666) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1666 :=
  ⟨0, 0, 12, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1667 (h0 : 0 < 1667) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1667 :=
  ⟨0, 0, 21, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1668 (h0 : 0 < 1668) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1668 :=
  ⟨0, 1, 21, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1669 (h0 : 0 < 1669) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1669 :=
  ⟨0, 2, 8, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1670 (h0 : 0 < 1670) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1670 :=
  ⟨0, 0, 15, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1671 (h0 : 0 < 1671) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1671 :=
  ⟨0, 1, 15, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1672 (h0 : 0 < 1672) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1672 :=
  ⟨1, 1, 4, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1673 (h0 : 0 < 1673) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1673 :=
  ⟨0, 6, 6, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1674 (h0 : 0 < 1674) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1674 :=
  ⟨0, 2, 15, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1675 (h0 : 0 < 1675) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1675 :=
  ⟨0, 3, 12, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1676 (h0 : 0 < 1676) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1676 :=
  ⟨0, 3, 21, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1677 (h0 : 0 < 1677) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1677 :=
  ⟨0, 6, 14, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1678 (h0 : 0 < 1678) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1678 :=
  ⟨0, 8, 13, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1679 (h0 : 0 < 1679) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1679 :=
  ⟨0, 3, 15, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1680 (h0 : 0 < 1680) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1680 :=
  ⟨1, 3, 7, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1681 (h0 : 0 < 1681) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1681 :=
  ⟨0, 4, 8, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1682 (h0 : 0 < 1682) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1682 :=
  ⟨0, 0, 0, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1683 (h0 : 0 < 1683) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1683 :=
  ⟨0, 0, 1, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1684 (h0 : 0 < 1684) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1684 :=
  ⟨0, 1, 1, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1685 (h0 : 0 < 1685) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1685 :=
  ⟨0, 0, 28, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1686 (h0 : 0 < 1686) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1686 :=
  ⟨0, 0, 2, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1687 (h0 : 0 < 1687) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1687 :=
  ⟨0, 1, 2, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1688 (h0 : 0 < 1688) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1688 :=
  ⟨1, 0, 14, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1689 (h0 : 0 < 1689) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1689 :=
  ⟨0, 2, 28, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1690 (h0 : 0 < 1690) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1690 :=
  ⟨0, 2, 2, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1691 (h0 : 0 < 1691) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1691 :=
  ⟨0, 0, 3, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1692 (h0 : 0 < 1692) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1692 :=
  ⟨0, 1, 3, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1693 (h0 : 0 < 1693) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1693 :=
  ⟨1, 1, 1, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1694 (h0 : 0 < 1694) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1694 :=
  ⟨0, 0, 18, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1695 (h0 : 0 < 1695) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1695 :=
  ⟨0, 1, 18, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1696 (h0 : 0 < 1696) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1696 :=
  ⟨2, 1, 2, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1697 (h0 : 0 < 1697) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1697 :=
  ⟨0, 0, 20, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1698 (h0 : 0 < 1698) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1698 :=
  ⟨0, 0, 4, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1699 (h0 : 0 < 1699) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1699 :=
  ⟨0, 1, 4, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1700 (h0 : 0 < 1700) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1700 :=
  ⟨0, 3, 3, 41, by norm_num, by norm_num, by norm_num⟩

private theorem block_1551_1575 (n : ℕ) (hlo : 1551 ≤ n) (hhi : n ≤ 1575) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_1576_1600 (n : ℕ) (hlo : 1576 ≤ n) (hhi : n ≤ 1600) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_1601_1625 (n : ℕ) (hlo : 1601 ≤ n) (hhi : n ≤ 1625) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_1626_1650 (n : ℕ) (hlo : 1626 ≤ n) (hhi : n ≤ 1650) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_1651_1675 (n : ℕ) (hlo : 1651 ≤ n) (hhi : n ≤ 1675) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_1676_1700 (n : ℕ) (hlo : 1676 ≤ n) (hhi : n ≤ 1700) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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

private theorem of_range (n : ℕ) (hlo : 1551 ≤ n) (hN : n ≤ 1700) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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

def H1 : Prop := ∀ n : ℕ, 1550 < n → n ≤ 1700 → 0 < n → ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 1700 < n → 0 < n → ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1551 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1700
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
