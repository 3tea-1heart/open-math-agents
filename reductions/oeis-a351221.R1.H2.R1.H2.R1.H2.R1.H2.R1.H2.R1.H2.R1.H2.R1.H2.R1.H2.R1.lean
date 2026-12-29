import OMAReductions.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a351221.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1650 (cases in [1501, 1650]). -/

namespace OMA.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1501 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1501 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 11, 13, by norm_num, by norm_num⟩
private theorem exists_1502 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1502 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 3, 310, by norm_num, by norm_num⟩
private theorem exists_1503 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1503 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 14, 151, 7691, by norm_num, by norm_num⟩
private theorem exists_1504 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1504 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 6, 15, 215, by norm_num, by norm_num⟩
private theorem exists_1505 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1505 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 6, 35, by norm_num, by norm_num⟩
private theorem exists_1506 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1506 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 94, 517, by norm_num, by norm_num⟩
private theorem exists_1507 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1507 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 9, 7, by norm_num, by norm_num⟩
private theorem exists_1508 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1508 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 4, 38, by norm_num, by norm_num⟩
private theorem exists_1509 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1509 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 4, 38, by norm_num, by norm_num⟩
private theorem exists_1510 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1510 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨8, 3, 315, 19094, by norm_num, by norm_num⟩
private theorem exists_1511 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1511 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 9, 53, 649, by norm_num, by norm_num⟩
private theorem exists_1512 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1512 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 6, 36, by norm_num, by norm_num⟩
private theorem exists_1513 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1513 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 28, by norm_num, by norm_num⟩
private theorem exists_1514 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1514 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 9, 28, by norm_num, by norm_num⟩
private theorem exists_1515 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1515 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨8, 13, 151, 19720, by norm_num, by norm_num⟩
private theorem exists_1516 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1516 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 2, 38, by norm_num, by norm_num⟩
private theorem exists_1517 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1517 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 15, 502, 6370, by norm_num, by norm_num⟩
private theorem exists_1518 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1518 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 23, 37, 25664, by norm_num, by norm_num⟩
private theorem exists_1519 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1519 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨17, 52, 563, 129290, by norm_num, by norm_num⟩
private theorem exists_1520 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1520 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨8, 21, 619, 8690, by norm_num, by norm_num⟩
private theorem exists_1521 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1521 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 39, by norm_num, by norm_num⟩
private theorem exists_1522 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1522 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 39, by norm_num, by norm_num⟩
private theorem exists_1523 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1523 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 1, 39, by norm_num, by norm_num⟩
private theorem exists_1524 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1524 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 11, 996, by norm_num, by norm_num⟩
private theorem exists_1525 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1525 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 5, 100, 310, by norm_num, by norm_num⟩
private theorem exists_1526 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1526 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 4, 629, 23709, by norm_num, by norm_num⟩
private theorem exists_1527 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1527 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 11, 14, by norm_num, by norm_num⟩
private theorem exists_1528 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1528 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 11, 14, by norm_num, by norm_num⟩
private theorem exists_1529 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1529 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 39, by norm_num, by norm_num⟩
private theorem exists_1530 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1530 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 2, 39, by norm_num, by norm_num⟩
private theorem exists_1531 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1531 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨11, 0, 975, 42254, by norm_num, by norm_num⟩
private theorem exists_1532 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1532 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 5, 39, 152, by norm_num, by norm_num⟩
private theorem exists_1533 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1533 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 5, 82, 742, by norm_num, by norm_num⟩
private theorem exists_1534 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1534 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨10, 28, 791, 23605, by norm_num, by norm_num⟩
private theorem exists_1535 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1535 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 3, 38, by norm_num, by norm_num⟩
private theorem exists_1536 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1536 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 32, by norm_num, by norm_num⟩
private theorem exists_1537 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1537 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 8, 32, by norm_num, by norm_num⟩
private theorem exists_1538 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1538 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 13, 168, 3803, by norm_num, by norm_num⟩
private theorem exists_1539 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1539 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 11, 12, by norm_num, by norm_num⟩
private theorem exists_1540 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1540 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 3, 28, by norm_num, by norm_num⟩
private theorem exists_1541 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1541 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 3, 314, by norm_num, by norm_num⟩
private theorem exists_1542 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1542 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 4, 7, 307, by norm_num, by norm_num⟩
private theorem exists_1543 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1543 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 5, 11, 286, by norm_num, by norm_num⟩
private theorem exists_1544 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1544 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 4, 46, 1012, by norm_num, by norm_num⟩
private theorem exists_1545 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1545 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 56, 975, by norm_num, by norm_num⟩
private theorem exists_1546 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1546 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 5, 284, 1111, by norm_num, by norm_num⟩
private theorem exists_1547 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1547 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 41, 1029, by norm_num, by norm_num⟩
private theorem exists_1548 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1548 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 39, by norm_num, by norm_num⟩
private theorem exists_1549 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1549 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 3, 39, by norm_num, by norm_num⟩
private theorem exists_1550 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1550 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 5, 29, 1044, by norm_num, by norm_num⟩
private theorem exists_1551 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1551 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 4, 103, 184, by norm_num, by norm_num⟩
private theorem exists_1552 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1552 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 14, 548, 25548, by norm_num, by norm_num⟩
private theorem exists_1553 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1553 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 58, 968, by norm_num, by norm_num⟩
private theorem exists_1554 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1554 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 76, 833, by norm_num, by norm_num⟩
private theorem exists_1555 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1555 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 35, 238, by norm_num, by norm_num⟩
private theorem exists_1556 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1556 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 11, 15, by norm_num, by norm_num⟩
private theorem exists_1557 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1557 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 11, 15, by norm_num, by norm_num⟩
private theorem exists_1558 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1558 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 5, 37, by norm_num, by norm_num⟩
private theorem exists_1559 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1559 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 10, 35, 306, by norm_num, by norm_num⟩
private theorem exists_1560 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1560 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 11, 235, 7618, by norm_num, by norm_num⟩
private theorem exists_1561 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1561 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 0, 20, 1063, by norm_num, by norm_num⟩
private theorem exists_1562 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1562 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 3, 20, 1063, by norm_num, by norm_num⟩
private theorem exists_1563 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1563 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 7, 34, by norm_num, by norm_num⟩
private theorem exists_1564 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1564 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 11, 13, by norm_num, by norm_num⟩
private theorem exists_1565 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1565 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 8, 18, by norm_num, by norm_num⟩
private theorem exists_1566 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1566 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 11, 77, 4716, by norm_num, by norm_num⟩
private theorem exists_1567 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1567 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 6, 135, 4688, by norm_num, by norm_num⟩
private theorem exists_1568 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1568 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 35, by norm_num, by norm_num⟩
private theorem exists_1569 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1569 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 38, by norm_num, by norm_num⟩
private theorem exists_1570 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1570 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 29, by norm_num, by norm_num⟩
private theorem exists_1571 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1571 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 9, 29, by norm_num, by norm_num⟩
private theorem exists_1572 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1572 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 4, 38, by norm_num, by norm_num⟩
private theorem exists_1573 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1573 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 7, 104, 13558, by norm_num, by norm_num⟩
private theorem exists_1574 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1574 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 61, 896, by norm_num, by norm_num⟩
private theorem exists_1575 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1575 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 101, 15, by norm_num, by norm_num⟩
private theorem exists_1576 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1576 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 10, 24, by norm_num, by norm_num⟩
private theorem exists_1577 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1577 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 10, 24, by norm_num, by norm_num⟩
private theorem exists_1578 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1578 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 2, 29, by norm_num, by norm_num⟩
private theorem exists_1579 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1579 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 9, 11, by norm_num, by norm_num⟩
private theorem exists_1580 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1580 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 2, 875, 13029, by norm_num, by norm_num⟩
private theorem exists_1581 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1581 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 0, 383, 4193, by norm_num, by norm_num⟩
private theorem exists_1582 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1582 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 15, 201, 2282, by norm_num, by norm_num⟩
private theorem exists_1583 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1583 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 5, 27, by norm_num, by norm_num⟩
private theorem exists_1584 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1584 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 11, 299, 6738, by norm_num, by norm_num⟩
private theorem exists_1585 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1585 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 4, 39, by norm_num, by norm_num⟩
private theorem exists_1586 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1586 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 4, 39, by norm_num, by norm_num⟩
private theorem exists_1587 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1587 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 11, 16, by norm_num, by norm_num⟩
private theorem exists_1588 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1588 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 11, 16, by norm_num, by norm_num⟩
private theorem exists_1589 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1589 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨15, 7, 248, 134478, by norm_num, by norm_num⟩
private theorem exists_1590 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1590 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 9, 47, 8576, by norm_num, by norm_num⟩
private theorem exists_1591 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1591 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 11, 14, by norm_num, by norm_num⟩
private theorem exists_1592 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1592 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨11, 35, 111, 31316, by norm_num, by norm_num⟩
private theorem exists_1593 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1593 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 2, 39, by norm_num, by norm_num⟩
private theorem exists_1594 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1594 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 70, 905, by norm_num, by norm_num⟩
private theorem exists_1595 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1595 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 2, 235, 3456, by norm_num, by norm_num⟩
private theorem exists_1596 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1596 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 103, 266, by norm_num, by norm_num⟩
private theorem exists_1597 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1597 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 3, 29, by norm_num, by norm_num⟩
private theorem exists_1598 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1598 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 53, 1008, by norm_num, by norm_num⟩
private theorem exists_1599 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1599 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 12, 851, 15182, by norm_num, by norm_num⟩
private theorem exists_1600 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1600 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 40, by norm_num, by norm_num⟩
private theorem exists_1601 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1601 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 40, by norm_num, by norm_num⟩
private theorem exists_1602 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1602 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 1, 40, by norm_num, by norm_num⟩
private theorem exists_1603 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1603 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 0, 19, 5004, by norm_num, by norm_num⟩
private theorem exists_1604 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1604 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 0, 83, 773, by norm_num, by norm_num⟩
private theorem exists_1605 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1605 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 3, 83, 773, by norm_num, by norm_num⟩
private theorem exists_1606 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1606 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 16, 749, 20409, by norm_num, by norm_num⟩
private theorem exists_1607 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1607 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 8, 19, 950, by norm_num, by norm_num⟩
private theorem exists_1608 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1608 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 40, by norm_num, by norm_num⟩
private theorem exists_1609 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1609 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 2, 40, by norm_num, by norm_num⟩
private theorem exists_1610 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1610 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 3, 293, 42, by norm_num, by norm_num⟩
private theorem exists_1611 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1611 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 1, 419, 1266, by norm_num, by norm_num⟩
private theorem exists_1612 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1612 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 3, 39, by norm_num, by norm_num⟩
private theorem exists_1613 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1613 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 31, 271, by norm_num, by norm_num⟩
private theorem exists_1614 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1614 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 31, 271, by norm_num, by norm_num⟩
private theorem exists_1615 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1615 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 77, 849, by norm_num, by norm_num⟩
private theorem exists_1616 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1616 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 8, 71, 747, by norm_num, by norm_num⟩
private theorem exists_1617 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1617 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 7, 83, 8646, by norm_num, by norm_num⟩
private theorem exists_1618 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1618 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 5, 1086, by norm_num, by norm_num⟩
private theorem exists_1619 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1619 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 83, 780, by norm_num, by norm_num⟩
private theorem exists_1620 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1620 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 11, 17, by norm_num, by norm_num⟩
private theorem exists_1621 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1621 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 11, 17, by norm_num, by norm_num⟩
private theorem exists_1622 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1622 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 77, 852, by norm_num, by norm_num⟩
private theorem exists_1623 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1623 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 47, 7, by norm_num, by norm_num⟩
private theorem exists_1624 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1624 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 47, 7, by norm_num, by norm_num⟩
private theorem exists_1625 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1625 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 10, 25, by norm_num, by norm_num⟩
private theorem exists_1626 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1626 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 10, 25, by norm_num, by norm_num⟩
private theorem exists_1627 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1627 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 40, by norm_num, by norm_num⟩
private theorem exists_1628 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1628 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 3, 40, by norm_num, by norm_num⟩
private theorem exists_1629 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1629 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 30, by norm_num, by norm_num⟩
private theorem exists_1630 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1630 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 9, 30, by norm_num, by norm_num⟩
private theorem exists_1631 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1631 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 31, 273, by norm_num, by norm_num⟩
private theorem exists_1632 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1632 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 7, 35, by norm_num, by norm_num⟩
private theorem exists_1633 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1633 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 5, 38, by norm_num, by norm_num⟩
private theorem exists_1634 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1634 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 9, 29, by norm_num, by norm_num⟩
private theorem exists_1635 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1635 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 12, 143, 887, by norm_num, by norm_num⟩
private theorem exists_1636 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1636 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 10, 35, 387, by norm_num, by norm_num⟩
private theorem exists_1637 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1637 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 2, 30, by norm_num, by norm_num⟩
private theorem exists_1638 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1638 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 5, 28, by norm_num, by norm_num⟩
private theorem exists_1639 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1639 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 36, by norm_num, by norm_num⟩
private theorem exists_1640 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1640 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 7, 36, by norm_num, by norm_num⟩
private theorem exists_1641 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1641 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 8, 20, by norm_num, by norm_num⟩
private theorem exists_1642 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1642 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 5, 44, 1047, by norm_num, by norm_num⟩
private theorem exists_1643 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1643 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 2, 63, 5042, by norm_num, by norm_num⟩
private theorem exists_1644 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1644 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 106, 86, by norm_num, by norm_num⟩
private theorem exists_1645 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1645 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 12, 383, 4193, by norm_num, by norm_num⟩
private theorem exists_1646 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1646 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 39, by norm_num, by norm_num⟩
private theorem exists_1647 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1647 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 5, 39, by norm_num, by norm_num⟩
private theorem exists_1648 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1648 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 7, 24, by norm_num, by norm_num⟩
private theorem exists_1649 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1649 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 4, 39, by norm_num, by norm_num⟩
private theorem exists_1650 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1650 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 3, 230, 13489, by norm_num, by norm_num⟩

private theorem block_1501_1525 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1525) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  interval_cases n
  · exact exists_1501
  · exact exists_1502
  · exact exists_1503
  · exact exists_1504
  · exact exists_1505
  · exact exists_1506
  · exact exists_1507
  · exact exists_1508
  · exact exists_1509
  · exact exists_1510
  · exact exists_1511
  · exact exists_1512
  · exact exists_1513
  · exact exists_1514
  · exact exists_1515
  · exact exists_1516
  · exact exists_1517
  · exact exists_1518
  · exact exists_1519
  · exact exists_1520
  · exact exists_1521
  · exact exists_1522
  · exact exists_1523
  · exact exists_1524
  · exact exists_1525
private theorem block_1526_1550 (n : ℕ) (hlo : 1526 ≤ n) (hhi : n ≤ 1550) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  interval_cases n
  · exact exists_1526
  · exact exists_1527
  · exact exists_1528
  · exact exists_1529
  · exact exists_1530
  · exact exists_1531
  · exact exists_1532
  · exact exists_1533
  · exact exists_1534
  · exact exists_1535
  · exact exists_1536
  · exact exists_1537
  · exact exists_1538
  · exact exists_1539
  · exact exists_1540
  · exact exists_1541
  · exact exists_1542
  · exact exists_1543
  · exact exists_1544
  · exact exists_1545
  · exact exists_1546
  · exact exists_1547
  · exact exists_1548
  · exact exists_1549
  · exact exists_1550
private theorem block_1551_1575 (n : ℕ) (hlo : 1551 ≤ n) (hhi : n ≤ 1575) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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

private theorem of_range (n : ℕ) (hlo : 1501 ≤ n) (hN : n ≤ 1650) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  rcases Nat.lt_or_ge n 1526 with h1526 | h1526
  · exact block_1501_1525 n hlo (Nat.lt_succ_iff.mp h1526)
  rcases Nat.lt_or_ge n 1551 with h1551 | h1551
  · exact block_1526_1550 n h1526 (Nat.lt_succ_iff.mp h1551)
  rcases Nat.lt_or_ge n 1576 with h1576 | h1576
  · exact block_1551_1575 n h1551 (Nat.lt_succ_iff.mp h1576)
  rcases Nat.lt_or_ge n 1601 with h1601 | h1601
  · exact block_1576_1600 n h1576 (Nat.lt_succ_iff.mp h1601)
  rcases Nat.lt_or_ge n 1626 with h1626 | h1626
  · exact block_1601_1625 n h1601 (Nat.lt_succ_iff.mp h1626)
  exact block_1626_1650 n h1626 hN

def H1 : Prop := ∀ n : ℕ, 1500 < n → n ≤ 1650 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2

def H2 : Prop := ∀ n : ℕ, 1650 < n → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1501 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1650
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
