import OMAReductions.R_oeis_a351206_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a351206.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1620 (cases in [1471, 1620]). -/

namespace OMA.R_oeis_a351206_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1471 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1471 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 6, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1472 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 5, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1473 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1473 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 5, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1474 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1474 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 5, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1475 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1475 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 8, 9, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1476 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1476 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 8, 9, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1477 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1477 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨8, 1, 31, 40, 605, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1478 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1478 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 3, 14, 23, 75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1479 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1479 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 13, 14, 211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1480 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1480 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 4, 4, 5, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1481 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1481 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 2, 11, 11, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1482 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 5, 5, 10, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1483 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1483 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 4, 11, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1484 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1484 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 9, 10, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1485 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1485 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 2, 3, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1486 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1486 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 3, 3, 6, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1487 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1487 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 6, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1488 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1488 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 5, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1489 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1489 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 3, 6, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1490 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1490 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 3, 6, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1491 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1491 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 3, 8, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1492 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1492 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨8, 2, 31, 40, 605, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1493 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1493 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 5, 12, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1494 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1494 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 3, 12, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1495 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1495 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 3, 12, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1496 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1496 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 1, 8, 8, 127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1497 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1497 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 3, 10, 17, 55, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1498 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1498 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 5, 5, 11, 89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1499 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1499 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 7, 12, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1500 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 7, 12, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1501 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1501 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 1, 8, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1502 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1502 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 5, 5, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1503 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1503 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 5, 5, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1504 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 2, 5, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1505 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1505 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 3, 6, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1506 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1506 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 3, 5, 5, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1507 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1507 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 11, 18, 195, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1508 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1508 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 1, 11, 18, 195, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1509 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1509 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 5, 12, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1510 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 3, 12, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1511 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1511 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 1, 10, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1512 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 1, 10, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1513 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1513 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 4, 5, 5, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1514 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 11, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1515 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1515 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 2, 11, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1516 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 3, 10, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1517 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1517 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 3, 10, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1518 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 5, 5, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1519 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1519 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 5, 10, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1520 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 3, 4, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1521 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1521 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 3, 4, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1522 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 0, 13, 17, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1523 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1523 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 1, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1524 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 1, 2, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1525 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1525 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 1, 2, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1526 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 2, 9, 24, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1527 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1527 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 1, 10, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1528 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1528 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 3, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1529 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1529 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 3, 4, 5, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1530 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 4, 11, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1531 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1531 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 4, 11, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1532 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 6, 11, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1533 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1533 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 6, 11, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1534 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1534 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 3, 3, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1535 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1535 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 3, 3, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1536 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1536 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 3, 4, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1537 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1537 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨5, 1, 4, 26, 268, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1538 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1538 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 7, 12, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1539 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1539 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 1, 4, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1540 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1540 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 1, 4, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1541 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1541 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 6, 7, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1542 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1542 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 4, 10, 23, 75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1543 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1543 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 6, 10, 10, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1544 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 3, 4, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1545 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1545 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 3, 4, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1546 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1546 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 4, 11, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1547 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1547 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨10, 1, 2, 57, 837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1548 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1548 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 6, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1549 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1549 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 6, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1550 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1550 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 6, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1551 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1551 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 10, 11, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1552 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1552 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 3, 6, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1553 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1553 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 3, 5, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1554 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 3, 5, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1555 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1555 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 1, 4, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1556 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1556 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 8, 9, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1557 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1557 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨6, 1, 1, 20, 515, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1558 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1558 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 5, 7, 10, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1559 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1559 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 4, 6, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1560 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 4, 6, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1561 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1561 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 3, 12, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1562 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1562 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 5, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1563 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1563 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 2, 5, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1564 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1564 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 6, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1565 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1565 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 2, 6, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1566 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1566 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 5, 10, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1567 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1567 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 10, 11, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1568 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1568 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 3, 6, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1569 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1569 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 3, 5, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1570 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1570 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 3, 3, 6, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1571 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1571 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 9, 10, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1572 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 9, 10, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1573 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1573 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 1, 1, 22, 155, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1574 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1574 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 5, 12, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1575 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1575 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 0, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1576 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1576 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 1, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1577 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1577 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 1, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1578 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1578 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 1, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1579 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1579 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 4, 5, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1580 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1580 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 4, 6, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1581 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1581 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 4, 5, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1582 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1582 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 4, 5, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1583 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1583 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 3, 5, 5, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1584 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 7, 10, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1585 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1585 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 4, 4, 5, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1586 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1586 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨5, 1, 9, 31, 93, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1587 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1587 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 9, 10, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1588 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1588 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 2, 1, 22, 155, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1589 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1589 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 5, 9, 18, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1590 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1590 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 4, 6, 13, 211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1591 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1591 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 2, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1592 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1592 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 2, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1593 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1593 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 5, 5, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1594 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1594 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 5, 5, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1595 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1595 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 6, 11, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1596 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1596 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 4, 6, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1597 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1597 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 4, 5, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1598 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1598 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 4, 25, 51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1599 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1599 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 5, 7, 11, 94, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1600 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1600 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 7, 10, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1601 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1601 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 3, 3, 4, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1602 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1602 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 5, 12, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1603 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1603 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 3, 13, 17, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1604 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1604 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 1, 6, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1605 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1605 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 1, 6, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1606 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1606 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨6, 2, 4, 31, 403, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1607 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1607 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 2, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1608 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1608 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 2, 2, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1609 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1609 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 5, 5, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1610 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1610 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 3, 6, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1611 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1611 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 6, 11, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1612 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1612 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 4, 10, 16, 70, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1613 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1613 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 6, 11, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1614 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1614 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 10, 11, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1615 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1615 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 4, 6, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1616 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1616 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 4, 6, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1617 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1617 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 5, 11, 16, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1618 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1618 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 4, 5, 5, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1619 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1619 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 1, 5, 19, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1620 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1620 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 3, 12, 27, by norm_num, by norm_num, by norm_num⟩

private theorem block_1471_1495 (n : ℕ) (hlo : 1471 ≤ n) (hhi : n ≤ 1495) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
  · exact exists_1471
  · exact exists_1472
  · exact exists_1473
  · exact exists_1474
  · exact exists_1475
  · exact exists_1476
  · exact exists_1477
  · exact exists_1478
  · exact exists_1479
  · exact exists_1480
  · exact exists_1481
  · exact exists_1482
  · exact exists_1483
  · exact exists_1484
  · exact exists_1485
  · exact exists_1486
  · exact exists_1487
  · exact exists_1488
  · exact exists_1489
  · exact exists_1490
  · exact exists_1491
  · exact exists_1492
  · exact exists_1493
  · exact exists_1494
  · exact exists_1495
private theorem block_1496_1520 (n : ℕ) (hlo : 1496 ≤ n) (hhi : n ≤ 1520) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
  · exact exists_1496
  · exact exists_1497
  · exact exists_1498
  · exact exists_1499
  · exact exists_1500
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
private theorem block_1521_1545 (n : ℕ) (hlo : 1521 ≤ n) (hhi : n ≤ 1545) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
  · exact exists_1521
  · exact exists_1522
  · exact exists_1523
  · exact exists_1524
  · exact exists_1525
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
private theorem block_1546_1570 (n : ℕ) (hlo : 1546 ≤ n) (hhi : n ≤ 1570) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
  · exact exists_1546
  · exact exists_1547
  · exact exists_1548
  · exact exists_1549
  · exact exists_1550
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
private theorem block_1571_1595 (n : ℕ) (hlo : 1571 ≤ n) (hhi : n ≤ 1595) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
  · exact exists_1571
  · exact exists_1572
  · exact exists_1573
  · exact exists_1574
  · exact exists_1575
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
private theorem block_1596_1620 (n : ℕ) (hlo : 1596 ≤ n) (hhi : n ≤ 1620) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
  · exact exists_1596
  · exact exists_1597
  · exact exists_1598
  · exact exists_1599
  · exact exists_1600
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

private theorem of_range (n : ℕ) (hlo : 1471 ≤ n) (hN : n ≤ 1620) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  rcases Nat.lt_or_ge n 1496 with h1496 | h1496
  · exact block_1471_1495 n hlo (Nat.lt_succ_iff.mp h1496)
  rcases Nat.lt_or_ge n 1521 with h1521 | h1521
  · exact block_1496_1520 n h1496 (Nat.lt_succ_iff.mp h1521)
  rcases Nat.lt_or_ge n 1546 with h1546 | h1546
  · exact block_1521_1545 n h1521 (Nat.lt_succ_iff.mp h1546)
  rcases Nat.lt_or_ge n 1571 with h1571 | h1571
  · exact block_1546_1570 n h1546 (Nat.lt_succ_iff.mp h1571)
  rcases Nat.lt_or_ge n 1596 with h1596 | h1596
  · exact block_1571_1595 n h1571 (Nat.lt_succ_iff.mp h1596)
  exact block_1596_1620 n h1596 hN

def H1 : Prop := ∀ n : ℕ, 1470 < n → n ≤ 1620 → ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2

def H2 : Prop := ∀ n : ℕ, 1620 < n → ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1471 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a351206_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1620
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a351206_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
