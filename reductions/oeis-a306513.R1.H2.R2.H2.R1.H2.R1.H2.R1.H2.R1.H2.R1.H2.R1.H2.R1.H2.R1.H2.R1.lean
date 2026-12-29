import OMAReductions.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306513.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1700 (cases in [1551, 1700]). -/

namespace OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1551 (he : Even 1551) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1551 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1551 + 2 ∧ (p ≠ q ∨ (1551 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1552 (he : Even 1552) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1552 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1552 + 2 ∧ (p ≠ q ∨ (1552 + 1).Prime)) :=
  Or.inl ⟨17, 3089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1553 (he : Even 1553) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1553 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1553 + 2 ∧ (p ≠ q ∨ (1553 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1554 (he : Even 1554) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1554 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1554 + 2 ∧ (p ≠ q ∨ (1554 + 1).Prime)) :=
  Or.inl ⟨31, 3079, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1555 (he : Even 1555) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1555 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1555 + 2 ∧ (p ≠ q ∨ (1555 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1556 (he : Even 1556) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1556 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1556 + 2 ∧ (p ≠ q ∨ (1556 + 1).Prime)) :=
  Or.inl ⟨5, 3109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1557 (he : Even 1557) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1557 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1557 + 2 ∧ (p ≠ q ∨ (1557 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1558 (he : Even 1558) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1558 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1558 + 2 ∧ (p ≠ q ∨ (1558 + 1).Prime)) :=
  Or.inl ⟨29, 3089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1559 (he : Even 1559) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1559 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1559 + 2 ∧ (p ≠ q ∨ (1559 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1560 (he : Even 1560) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1560 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1560 + 2 ∧ (p ≠ q ∨ (1560 + 1).Prime)) :=
  Or.inl ⟨3, 3119, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1561 (he : Even 1561) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1561 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1561 + 2 ∧ (p ≠ q ∨ (1561 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1562 (he : Even 1562) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1562 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1562 + 2 ∧ (p ≠ q ∨ (1562 + 1).Prime)) :=
  Or.inl ⟨5, 3121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1563 (he : Even 1563) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1563 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1563 + 2 ∧ (p ≠ q ∨ (1563 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1564 (he : Even 1564) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1564 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1564 + 2 ∧ (p ≠ q ∨ (1564 + 1).Prime)) :=
  Or.inl ⟨11, 3119, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1565 (he : Even 1565) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1565 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1565 + 2 ∧ (p ≠ q ∨ (1565 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1566 (he : Even 1566) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1566 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1566 + 2 ∧ (p ≠ q ∨ (1566 + 1).Prime)) :=
  Or.inl ⟨13, 3121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1567 (he : Even 1567) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1567 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1567 + 2 ∧ (p ≠ q ∨ (1567 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1568 (he : Even 1568) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1568 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1568 + 2 ∧ (p ≠ q ∨ (1568 + 1).Prime)) :=
  Or.inl ⟨17, 3121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1569 (he : Even 1569) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1569 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1569 + 2 ∧ (p ≠ q ∨ (1569 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1570 (he : Even 1570) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1570 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1570 + 2 ∧ (p ≠ q ∨ (1570 + 1).Prime)) :=
  Or.inl ⟨5, 3137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1571 (he : Even 1571) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1571 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1571 + 2 ∧ (p ≠ q ∨ (1571 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1572 (he : Even 1572) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1572 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1572 + 2 ∧ (p ≠ q ∨ (1572 + 1).Prime)) :=
  Or.inl ⟨37, 3109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1573 (he : Even 1573) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1573 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1573 + 2 ∧ (p ≠ q ∨ (1573 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1574 (he : Even 1574) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1574 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1574 + 2 ∧ (p ≠ q ∨ (1574 + 1).Prime)) :=
  Or.inl ⟨13, 3137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1575 (he : Even 1575) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1575 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1575 + 2 ∧ (p ≠ q ∨ (1575 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1576 (he : Even 1576) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1576 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1576 + 2 ∧ (p ≠ q ∨ (1576 + 1).Prime)) :=
  Or.inl ⟨17, 3137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1577 (he : Even 1577) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1577 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1577 + 2 ∧ (p ≠ q ∨ (1577 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1578 (he : Even 1578) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1578 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1578 + 2 ∧ (p ≠ q ∨ (1578 + 1).Prime)) :=
  Or.inl ⟨37, 3121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1579 (he : Even 1579) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1579 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1579 + 2 ∧ (p ≠ q ∨ (1579 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1580 (he : Even 1580) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1580 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1580 + 2 ∧ (p ≠ q ∨ (1580 + 1).Prime)) :=
  Or.inl ⟨41, 3121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1581 (he : Even 1581) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1581 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1581 + 2 ∧ (p ≠ q ∨ (1581 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1582 (he : Even 1582) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1582 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1582 + 2 ∧ (p ≠ q ∨ (1582 + 1).Prime)) :=
  Or.inl ⟨3, 3163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1583 (he : Even 1583) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1583 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1583 + 2 ∧ (p ≠ q ∨ (1583 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1584 (he : Even 1584) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1584 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1584 + 2 ∧ (p ≠ q ∨ (1584 + 1).Prime)) :=
  Or.inl ⟨3, 3167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1585 (he : Even 1585) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1585 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1585 + 2 ∧ (p ≠ q ∨ (1585 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1586 (he : Even 1586) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1586 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1586 + 2 ∧ (p ≠ q ∨ (1586 + 1).Prime)) :=
  Or.inl ⟨5, 3169, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1587 (he : Even 1587) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1587 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1587 + 2 ∧ (p ≠ q ∨ (1587 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1588 (he : Even 1588) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1588 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1588 + 2 ∧ (p ≠ q ∨ (1588 + 1).Prime)) :=
  Or.inl ⟨11, 3167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1589 (he : Even 1589) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1589 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1589 + 2 ∧ (p ≠ q ∨ (1589 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1590 (he : Even 1590) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1590 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1590 + 2 ∧ (p ≠ q ∨ (1590 + 1).Prime)) :=
  Or.inl ⟨13, 3169, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1591 (he : Even 1591) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1591 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1591 + 2 ∧ (p ≠ q ∨ (1591 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1592 (he : Even 1592) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1592 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1592 + 2 ∧ (p ≠ q ∨ (1592 + 1).Prime)) :=
  Or.inl ⟨5, 3181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1593 (he : Even 1593) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1593 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1593 + 2 ∧ (p ≠ q ∨ (1593 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1594 (he : Even 1594) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1594 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1594 + 2 ∧ (p ≠ q ∨ (1594 + 1).Prime)) :=
  Or.inl ⟨3, 3187, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1595 (he : Even 1595) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1595 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1595 + 2 ∧ (p ≠ q ∨ (1595 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1596 (he : Even 1596) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1596 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1596 + 2 ∧ (p ≠ q ∨ (1596 + 1).Prime)) :=
  Or.inl ⟨3, 3191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1597 (he : Even 1597) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1597 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1597 + 2 ∧ (p ≠ q ∨ (1597 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1598 (he : Even 1598) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1598 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1598 + 2 ∧ (p ≠ q ∨ (1598 + 1).Prime)) :=
  Or.inl ⟨7, 3191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1599 (he : Even 1599) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1599 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1599 + 2 ∧ (p ≠ q ∨ (1599 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1600 (he : Even 1600) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1600 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1600 + 2 ∧ (p ≠ q ∨ (1600 + 1).Prime)) :=
  Or.inl ⟨11, 3191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1601 (he : Even 1601) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1601 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1601 + 2 ∧ (p ≠ q ∨ (1601 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1602 (he : Even 1602) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1602 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1602 + 2 ∧ (p ≠ q ∨ (1602 + 1).Prime)) :=
  Or.inl ⟨3, 3203, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1603 (he : Even 1603) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1603 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1603 + 2 ∧ (p ≠ q ∨ (1603 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1604 (he : Even 1604) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1604 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1604 + 2 ∧ (p ≠ q ∨ (1604 + 1).Prime)) :=
  Or.inl ⟨7, 3203, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1605 (he : Even 1605) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1605 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1605 + 2 ∧ (p ≠ q ∨ (1605 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1606 (he : Even 1606) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1606 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1606 + 2 ∧ (p ≠ q ∨ (1606 + 1).Prime)) :=
  Or.inl ⟨5, 3209, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1607 (he : Even 1607) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1607 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1607 + 2 ∧ (p ≠ q ∨ (1607 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1608 (he : Even 1608) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1608 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1608 + 2 ∧ (p ≠ q ∨ (1608 + 1).Prime)) :=
  Or.inl ⟨31, 3187, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1609 (he : Even 1609) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1609 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1609 + 2 ∧ (p ≠ q ∨ (1609 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1610 (he : Even 1610) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1610 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1610 + 2 ∧ (p ≠ q ∨ (1610 + 1).Prime)) :=
  Or.inl ⟨5, 3217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1611 (he : Even 1611) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1611 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1611 + 2 ∧ (p ≠ q ∨ (1611 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1612 (he : Even 1612) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1612 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1612 + 2 ∧ (p ≠ q ∨ (1612 + 1).Prime)) :=
  Or.inl ⟨5, 3221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1613 (he : Even 1613) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1613 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1613 + 2 ∧ (p ≠ q ∨ (1613 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1614 (he : Even 1614) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1614 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1614 + 2 ∧ (p ≠ q ∨ (1614 + 1).Prime)) :=
  Or.inl ⟨13, 3217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1615 (he : Even 1615) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1615 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1615 + 2 ∧ (p ≠ q ∨ (1615 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1616 (he : Even 1616) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1616 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1616 + 2 ∧ (p ≠ q ∨ (1616 + 1).Prime)) :=
  Or.inl ⟨5, 3229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1617 (he : Even 1617) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1617 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1617 + 2 ∧ (p ≠ q ∨ (1617 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1618 (he : Even 1618) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1618 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1618 + 2 ∧ (p ≠ q ∨ (1618 + 1).Prime)) :=
  Or.inl ⟨17, 3221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1619 (he : Even 1619) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1619 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1619 + 2 ∧ (p ≠ q ∨ (1619 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1620 (he : Even 1620) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1620 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1620 + 2 ∧ (p ≠ q ∨ (1620 + 1).Prime)) :=
  Or.inl ⟨13, 3229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1621 (he : Even 1621) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1621 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1621 + 2 ∧ (p ≠ q ∨ (1621 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1622 (he : Even 1622) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1622 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1622 + 2 ∧ (p ≠ q ∨ (1622 + 1).Prime)) :=
  Or.inl ⟨17, 3229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1623 (he : Even 1623) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1623 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1623 + 2 ∧ (p ≠ q ∨ (1623 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1624 (he : Even 1624) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1624 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1624 + 2 ∧ (p ≠ q ∨ (1624 + 1).Prime)) :=
  Or.inl ⟨29, 3221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1625 (he : Even 1625) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1625 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1625 + 2 ∧ (p ≠ q ∨ (1625 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1626 (he : Even 1626) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1626 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1626 + 2 ∧ (p ≠ q ∨ (1626 + 1).Prime)) :=
  Or.inl ⟨3, 3251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1627 (he : Even 1627) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1627 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1627 + 2 ∧ (p ≠ q ∨ (1627 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1628 (he : Even 1628) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1628 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1628 + 2 ∧ (p ≠ q ∨ (1628 + 1).Prime)) :=
  Or.inl ⟨5, 3253, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1629 (he : Even 1629) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1629 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1629 + 2 ∧ (p ≠ q ∨ (1629 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1630 (he : Even 1630) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1630 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1630 + 2 ∧ (p ≠ q ∨ (1630 + 1).Prime)) :=
  Or.inl ⟨3, 3259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1631 (he : Even 1631) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1631 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1631 + 2 ∧ (p ≠ q ∨ (1631 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1632 (he : Even 1632) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1632 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1632 + 2 ∧ (p ≠ q ∨ (1632 + 1).Prime)) :=
  Or.inl ⟨7, 3259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1633 (he : Even 1633) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1633 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1633 + 2 ∧ (p ≠ q ∨ (1633 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1634 (he : Even 1634) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1634 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1634 + 2 ∧ (p ≠ q ∨ (1634 + 1).Prime)) :=
  Or.inl ⟨11, 3259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1635 (he : Even 1635) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1635 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1635 + 2 ∧ (p ≠ q ∨ (1635 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1636 (he : Even 1636) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1636 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1636 + 2 ∧ (p ≠ q ∨ (1636 + 1).Prime)) :=
  Or.inl ⟨3, 3271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1637 (he : Even 1637) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1637 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1637 + 2 ∧ (p ≠ q ∨ (1637 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1638 (he : Even 1638) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1638 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1638 + 2 ∧ (p ≠ q ∨ (1638 + 1).Prime)) :=
  Or.inl ⟨7, 3271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1639 (he : Even 1639) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1639 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1639 + 2 ∧ (p ≠ q ∨ (1639 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1640 (he : Even 1640) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1640 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1640 + 2 ∧ (p ≠ q ∨ (1640 + 1).Prime)) :=
  Or.inl ⟨11, 3271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1641 (he : Even 1641) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1641 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1641 + 2 ∧ (p ≠ q ∨ (1641 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1642 (he : Even 1642) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1642 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1642 + 2 ∧ (p ≠ q ∨ (1642 + 1).Prime)) :=
  Or.inl ⟨29, 3257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1643 (he : Even 1643) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1643 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1643 + 2 ∧ (p ≠ q ∨ (1643 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1644 (he : Even 1644) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1644 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1644 + 2 ∧ (p ≠ q ∨ (1644 + 1).Prime)) :=
  Or.inl ⟨19, 3271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1645 (he : Even 1645) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1645 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1645 + 2 ∧ (p ≠ q ∨ (1645 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1646 (he : Even 1646) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1646 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1646 + 2 ∧ (p ≠ q ∨ (1646 + 1).Prime)) :=
  Or.inl ⟨23, 3271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1647 (he : Even 1647) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1647 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1647 + 2 ∧ (p ≠ q ∨ (1647 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1648 (he : Even 1648) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1648 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1648 + 2 ∧ (p ≠ q ∨ (1648 + 1).Prime)) :=
  Or.inl ⟨41, 3257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1649 (he : Even 1649) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1649 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1649 + 2 ∧ (p ≠ q ∨ (1649 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1650 (he : Even 1650) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1650 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1650 + 2 ∧ (p ≠ q ∨ (1650 + 1).Prime)) :=
  Or.inl ⟨3, 3299, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1651 (he : Even 1651) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1651 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1651 + 2 ∧ (p ≠ q ∨ (1651 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1652 (he : Even 1652) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1652 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1652 + 2 ∧ (p ≠ q ∨ (1652 + 1).Prime)) :=
  Or.inl ⟨5, 3301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1653 (he : Even 1653) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1653 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1653 + 2 ∧ (p ≠ q ∨ (1653 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1654 (he : Even 1654) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1654 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1654 + 2 ∧ (p ≠ q ∨ (1654 + 1).Prime)) :=
  Or.inl ⟨3, 3307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1655 (he : Even 1655) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1655 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1655 + 2 ∧ (p ≠ q ∨ (1655 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1656 (he : Even 1656) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1656 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1656 + 2 ∧ (p ≠ q ∨ (1656 + 1).Prime)) :=
  Or.inl ⟨7, 3307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1657 (he : Even 1657) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1657 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1657 + 2 ∧ (p ≠ q ∨ (1657 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1658 (he : Even 1658) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1658 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1658 + 2 ∧ (p ≠ q ∨ (1658 + 1).Prime)) :=
  Or.inl ⟨5, 3313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1659 (he : Even 1659) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1659 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1659 + 2 ∧ (p ≠ q ∨ (1659 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1660 (he : Even 1660) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1660 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1660 + 2 ∧ (p ≠ q ∨ (1660 + 1).Prime)) :=
  Or.inl ⟨3, 3319, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1661 (he : Even 1661) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1661 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1661 + 2 ∧ (p ≠ q ∨ (1661 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1662 (he : Even 1662) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1662 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1662 + 2 ∧ (p ≠ q ∨ (1662 + 1).Prime)) :=
  Or.inl ⟨3, 3323, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1663 (he : Even 1663) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1663 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1663 + 2 ∧ (p ≠ q ∨ (1663 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1664 (he : Even 1664) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1664 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1664 + 2 ∧ (p ≠ q ∨ (1664 + 1).Prime)) :=
  Or.inl ⟨7, 3323, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1665 (he : Even 1665) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1665 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1665 + 2 ∧ (p ≠ q ∨ (1665 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1666 (he : Even 1666) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1666 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1666 + 2 ∧ (p ≠ q ∨ (1666 + 1).Prime)) :=
  Or.inl ⟨3, 3331, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1667 (he : Even 1667) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1667 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1667 + 2 ∧ (p ≠ q ∨ (1667 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1668 (he : Even 1668) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1668 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1668 + 2 ∧ (p ≠ q ∨ (1668 + 1).Prime)) :=
  Or.inl ⟨7, 3331, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1669 (he : Even 1669) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1669 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1669 + 2 ∧ (p ≠ q ∨ (1669 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1670 (he : Even 1670) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1670 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1670 + 2 ∧ (p ≠ q ∨ (1670 + 1).Prime)) :=
  Or.inl ⟨11, 3331, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1671 (he : Even 1671) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1671 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1671 + 2 ∧ (p ≠ q ∨ (1671 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1672 (he : Even 1672) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1672 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1672 + 2 ∧ (p ≠ q ∨ (1672 + 1).Prime)) :=
  Or.inl ⟨3, 3343, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1673 (he : Even 1673) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1673 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1673 + 2 ∧ (p ≠ q ∨ (1673 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1674 (he : Even 1674) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1674 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1674 + 2 ∧ (p ≠ q ∨ (1674 + 1).Prime)) :=
  Or.inl ⟨3, 3347, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1675 (he : Even 1675) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1675 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1675 + 2 ∧ (p ≠ q ∨ (1675 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1676 (he : Even 1676) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1676 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1676 + 2 ∧ (p ≠ q ∨ (1676 + 1).Prime)) :=
  Or.inl ⟨7, 3347, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1677 (he : Even 1677) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1677 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1677 + 2 ∧ (p ≠ q ∨ (1677 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1678 (he : Even 1678) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1678 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1678 + 2 ∧ (p ≠ q ∨ (1678 + 1).Prime)) :=
  Or.inl ⟨11, 3347, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1679 (he : Even 1679) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1679 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1679 + 2 ∧ (p ≠ q ∨ (1679 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1680 (he : Even 1680) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1680 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1680 + 2 ∧ (p ≠ q ∨ (1680 + 1).Prime)) :=
  Or.inl ⟨3, 3359, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1681 (he : Even 1681) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1681 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1681 + 2 ∧ (p ≠ q ∨ (1681 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1682 (he : Even 1682) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1682 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1682 + 2 ∧ (p ≠ q ∨ (1682 + 1).Prime)) :=
  Or.inl ⟨5, 3361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1683 (he : Even 1683) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1683 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1683 + 2 ∧ (p ≠ q ∨ (1683 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1684 (he : Even 1684) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1684 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1684 + 2 ∧ (p ≠ q ∨ (1684 + 1).Prime)) :=
  Or.inl ⟨11, 3359, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1685 (he : Even 1685) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1685 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1685 + 2 ∧ (p ≠ q ∨ (1685 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1686 (he : Even 1686) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1686 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1686 + 2 ∧ (p ≠ q ∨ (1686 + 1).Prime)) :=
  Or.inl ⟨3, 3371, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1687 (he : Even 1687) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1687 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1687 + 2 ∧ (p ≠ q ∨ (1687 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1688 (he : Even 1688) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1688 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1688 + 2 ∧ (p ≠ q ∨ (1688 + 1).Prime)) :=
  Or.inl ⟨5, 3373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1689 (he : Even 1689) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1689 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1689 + 2 ∧ (p ≠ q ∨ (1689 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1690 (he : Even 1690) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1690 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1690 + 2 ∧ (p ≠ q ∨ (1690 + 1).Prime)) :=
  Or.inl ⟨11, 3371, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1691 (he : Even 1691) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1691 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1691 + 2 ∧ (p ≠ q ∨ (1691 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1692 (he : Even 1692) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1692 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1692 + 2 ∧ (p ≠ q ∨ (1692 + 1).Prime)) :=
  Or.inl ⟨13, 3373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1693 (he : Even 1693) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1693 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1693 + 2 ∧ (p ≠ q ∨ (1693 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1694 (he : Even 1694) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1694 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1694 + 2 ∧ (p ≠ q ∨ (1694 + 1).Prime)) :=
  Or.inl ⟨17, 3373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1695 (he : Even 1695) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1695 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1695 + 2 ∧ (p ≠ q ∨ (1695 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1696 (he : Even 1696) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1696 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1696 + 2 ∧ (p ≠ q ∨ (1696 + 1).Prime)) :=
  Or.inl ⟨3, 3391, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1697 (he : Even 1697) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1697 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1697 + 2 ∧ (p ≠ q ∨ (1697 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1698 (he : Even 1698) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1698 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1698 + 2 ∧ (p ≠ q ∨ (1698 + 1).Prime)) :=
  Or.inl ⟨7, 3391, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1699 (he : Even 1699) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1699 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1699 + 2 ∧ (p ≠ q ∨ (1699 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1700 (he : Even 1700) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1700 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1700 + 2 ∧ (p ≠ q ∨ (1700 + 1).Prime)) :=
  Or.inl ⟨11, 3391, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1551_1575 (n : ℕ) (hlo : 1551 ≤ n) (hhi : n ≤ 1575) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_1576_1600 (n : ℕ) (hlo : 1576 ≤ n) (hhi : n ≤ 1600) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_1601_1625 (n : ℕ) (hlo : 1601 ≤ n) (hhi : n ≤ 1625) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_1626_1650 (n : ℕ) (hlo : 1626 ≤ n) (hhi : n ≤ 1650) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_1651_1675 (n : ℕ) (hlo : 1651 ≤ n) (hhi : n ≤ 1675) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_1676_1700 (n : ℕ) (hlo : 1676 ≤ n) (hhi : n ≤ 1700) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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

private theorem of_range (n : ℕ) (hlo : 1551 ≤ n) (hN : n ≤ 1700) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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

def H1 : Prop := ∀ n : ℕ, 1550 < n → n ≤ 1700 → Even n → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime))

def H2 : Prop := ∀ n : ℕ, 1700 < n → Even n → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime))

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1551 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1700
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
