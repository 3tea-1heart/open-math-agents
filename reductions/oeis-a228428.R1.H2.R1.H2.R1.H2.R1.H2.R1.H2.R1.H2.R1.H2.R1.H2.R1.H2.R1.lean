import OMAReductions.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a228428.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1650 (cases in [1501, 1650]). -/

namespace OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a228428

private theorem exists_1501 (h1 : 1 < 1501) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1501 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1485, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1485 = 107996401 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1502 (h1 : 1 < 1502) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1502 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1499, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1499 = 110031391 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1503 (h1 : 1 < 1503) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1503 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1502, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1502 = 110472101 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1504 (h1 : 1 < 1504) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1504 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1498, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1498 = 109885753 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1505 (h1 : 1 < 1505) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1505 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 1496, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 1496 = 109594477 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1506 (h1 : 1 < 1506) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1506 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1496, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1496 = 109595351 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1507 (h1 : 1 < 1507) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1507 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨24, 1483, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 24 + polygonal 100 1483 = 107720773 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1508 (h1 : 1 < 1508) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1508 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨43, 1465, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 43 + polygonal 100 1465 = 105182339 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1509 (h1 : 1 < 1509) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1509 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨37, 1472, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 37 + polygonal 100 1472 = 106166399 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1510 (h1 : 1 < 1510) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1510 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨23, 1487, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 23 + polygonal 100 1487 = 108300469 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1511 (h1 : 1 < 1511) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1511 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨64, 1447, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 64 + polygonal 100 1447 = 102722801 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1512 (h1 : 1 < 1512) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1512 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨26, 1486, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 26 + polygonal 100 1486 = 108161827 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1513 (h1 : 1 < 1513) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1513 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 1505, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 1505 = 110916709 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1514 (h1 : 1 < 1514) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1514 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1508, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1508 = 111358213 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1515 (h1 : 1 < 1515) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1515 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1511, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1511 = 111800987 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1516 (h1 : 1 < 1516) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1516 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1502, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1502 = 110480941 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1517 (h1 : 1 < 1517) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1517 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1516, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1516 = 112541777 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1518 (h1 : 1 < 1518) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1518 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1508, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1508 = 111361127 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1519 (h1 : 1 < 1519) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1519 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1503, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1503 = 110630953 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1520 (h1 : 1 < 1520) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1520 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨67, 1453, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 67 + polygonal 100 1453 = 103594031 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1521 (h1 : 1 < 1521) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1521 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1517, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1517 = 112690931 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1522 (h1 : 1 < 1522) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1522 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨34, 1488, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 34 + polygonal 100 1488 = 108476083 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1523 (h1 : 1 < 1523) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1523 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1507, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1507 = 111220721 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1524 (h1 : 1 < 1524) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1524 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1522, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1522 = 113434759 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1525 (h1 : 1 < 1525) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1525 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨21, 1504, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 21 + polygonal 100 1504 = 110786983 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1526 (h1 : 1 < 1526) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1526 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1523, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1523 = 113584111 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1527 (h1 : 1 < 1527) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1527 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨28, 1499, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 28 + polygonal 100 1499 = 110067791 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1528 (h1 : 1 < 1528) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1528 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1525, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1525 = 113882719 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1529 (h1 : 1 < 1529) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1529 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨25, 1504, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 25 + polygonal 100 1504 = 110795717 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1530 (h1 : 1 < 1530) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1530 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1523, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1523 = 113585861 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1531 (h1 : 1 < 1531) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1531 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1530, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1530 = 114630661 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1532 (h1 : 1 < 1532) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1532 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 1513, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 1513 = 112113263 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1533 (h1 : 1 < 1533) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1533 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 1528, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 1528 = 114332047 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1534 (h1 : 1 < 1534) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1534 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 1515, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 1515 = 112409911 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1535 (h1 : 1 < 1535) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1535 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨37, 1498, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 37 + polygonal 100 1498 = 109948931 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1536 (h1 : 1 < 1536) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1536 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1529, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1529 = 114482861 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1537 (h1 : 1 < 1537) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1537 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1536, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1536 = 115531777 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1538 (h1 : 1 < 1538) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1538 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 1520, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 1520 = 113151499 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1539 (h1 : 1 < 1539) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1539 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1538, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1538 = 115832933 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1540 (h1 : 1 < 1540) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1540 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1538, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1538 = 115833031 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1541 (h1 : 1 < 1541) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1541 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1540, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1540 = 116134481 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1542 (h1 : 1 < 1542) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1542 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1528, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1528 = 114339913 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1543 (h1 : 1 < 1543) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1543 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1539, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1539 = 115984243 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1544 (h1 : 1 < 1544) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1544 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1534, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1534 = 115235387 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1545 (h1 : 1 < 1545) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1545 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1541, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1541 = 116285987 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1546 (h1 : 1 < 1546) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1546 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1532, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1532 = 114939481 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1547 (h1 : 1 < 1547) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1547 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 1538, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 1538 = 115836433 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1548 (h1 : 1 < 1548) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1548 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨31, 1517, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 31 + polygonal 100 1517 = 112735481 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1549 (h1 : 1 < 1549) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1549 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1548, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1548 = 117344593 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1550 (h1 : 1 < 1550) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1550 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 1528, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 1528 = 114353501 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1551 (h1 : 1 < 1551) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1551 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 1543, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 1543 = 116590261 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1552 (h1 : 1 < 1552) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1552 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1545, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1545 = 116892109 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1553 (h1 : 1 < 1553) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1553 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨28, 1525, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 28 + polygonal 100 1525 = 113919119 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1554 (h1 : 1 < 1554) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1554 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1552, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1552 = 117952099 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1555 (h1 : 1 < 1555) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1555 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1543, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1543 = 116593951 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1556 (h1 : 1 < 1556) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1556 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1553, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1553 = 118104391 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1557 (h1 : 1 < 1557) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1557 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨37, 1520, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 37 + polygonal 100 1520 = 113201279 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1558 (h1 : 1 < 1558) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1558 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 1540, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 1540 = 116149339 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1559 (h1 : 1 < 1559) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1559 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1555, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1555 = 118409171 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1560 (h1 : 1 < 1560) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1560 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1558, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1558 = 118866151 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1561 (h1 : 1 < 1561) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1561 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1557, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1557 = 118714051 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1562 (h1 : 1 < 1562) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1562 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1555, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1555 = 118410629 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1563 (h1 : 1 < 1563) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1563 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨13, 1550, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 13 + polygonal 100 1550 = 117655679 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1564 (h1 : 1 < 1564) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1564 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨30, 1534, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 30 + polygonal 100 1534 = 115273237 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1565 (h1 : 1 < 1565) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1565 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨13, 1552, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 13 + polygonal 100 1552 = 117959579 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1566 (h1 : 1 < 1566) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1566 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 1544, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 1544 = 116761181 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1567 (h1 : 1 < 1567) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1567 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1555, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1555 = 118414999 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1568 (h1 : 1 < 1568) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1568 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 1549, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 1549 = 117512903 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1569 (h1 : 1 < 1569) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1569 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1565, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1565 = 119937491 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1570 (h1 : 1 < 1570) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1570 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨23, 1547, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 23 + polygonal 100 1547 = 117217549 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1571 (h1 : 1 < 1571) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1571 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨13, 1558, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 13 + polygonal 100 1558 = 118873631 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1572 (h1 : 1 < 1572) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1572 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1570, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1570 = 120704839 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1573 (h1 : 1 < 1573) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1573 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 1568, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 1568 = 120398287 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1574 (h1 : 1 < 1574) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1574 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1567, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1567 = 120245789 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1575 (h1 : 1 < 1575) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1575 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1559, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1559 = 119030393 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1576 (h1 : 1 < 1576) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1576 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1573, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1573 = 121166911 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1577 (h1 : 1 < 1577) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1577 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1565, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1565 = 119943319 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1578 (h1 : 1 < 1578) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1578 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨43, 1535, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 43 + polygonal 100 1535 = 115468979 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1579 (h1 : 1 < 1579) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1579 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1578, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1578 = 121938373 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1580 (h1 : 1 < 1580) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1580 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1577, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1577 = 121784119 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1581 (h1 : 1 < 1581) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1581 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨37, 1544, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 37 + polygonal 100 1544 = 116803391 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1582 (h1 : 1 < 1582) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1582 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 1563, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 1563 = 119647063 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1583 (h1 : 1 < 1583) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1583 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨28, 1555, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 28 + polygonal 100 1555 = 118445279 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1584 (h1 : 1 < 1584) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1584 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1577, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1577 = 121785869 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1585 (h1 : 1 < 1585) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1585 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 1576, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 1576 = 121632877 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1586 (h1 : 1 < 1586) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1586 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 1567, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 1567 = 120260351 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1587 (h1 : 1 < 1587) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1587 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 1579, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 1579 = 122095741 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1588 (h1 : 1 < 1588) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1588 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨15, 1573, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 15 + polygonal 100 1573 = 121176817 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1589 (h1 : 1 < 1589) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1589 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1577, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1577 = 121790239 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1590 (h1 : 1 < 1590) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1590 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨26, 1564, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 26 + polygonal 100 1564 = 119815183 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1591 (h1 : 1 < 1591) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1591 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1590, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1590 = 123800581 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1592 (h1 : 1 < 1592) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1592 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1586, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1586 = 123179737 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1593 (h1 : 1 < 1593) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1593 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1592, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1592 = 124112321 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1594 (h1 : 1 < 1594) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1594 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1592, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1592 = 124112419 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1595 (h1 : 1 < 1595) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1595 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1579, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1579 = 122104673 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1596 (h1 : 1 < 1596) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1596 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1586, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1586 = 123182651 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1597 (h1 : 1 < 1597) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1597 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1596, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1596 = 124736977 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1598 (h1 : 1 < 1598) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1598 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1595, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1595 = 124580959 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1599 (h1 : 1 < 1599) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1599 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1598, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1598 = 125049893 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1600 (h1 : 1 < 1600) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1600 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1593, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1593 = 124270381 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1601 (h1 : 1 < 1601) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1601 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 1592, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 1592 = 124115821 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1602 (h1 : 1 < 1602) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1602 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1600, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1600 = 125363299 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1603 (h1 : 1 < 1603) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1603 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1587, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1587 = 123345361 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1604 (h1 : 1 < 1604) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1604 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 1585, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 1585 = 123039551 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1605 (h1 : 1 < 1605) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1605 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1589, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1589 = 123656513 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1606 (h1 : 1 < 1606) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1606 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1599, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1599 = 125208541 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1607 (h1 : 1 < 1607) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1607 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 1598, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 1598 = 125053393 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1608 (h1 : 1 < 1608) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1608 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 1597, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 1597 = 124898731 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1609 (h1 : 1 < 1609) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1609 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1608, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1608 = 126620353 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1610 (h1 : 1 < 1610) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1610 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1604, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1604 = 125992453 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1611 (h1 : 1 < 1611) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1611 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1610, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1610 = 126935621 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1612 (h1 : 1 < 1612) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1612 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 1601, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 1601 = 125525347 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1613 (h1 : 1 < 1613) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1613 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨13, 1600, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 13 + polygonal 100 1600 = 125370779 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1614 (h1 : 1 < 1614) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1614 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1607, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1607 = 126464909 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1615 (h1 : 1 < 1615) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1615 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 1607, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 1607 = 126465589 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1616 (h1 : 1 < 1616) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1616 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1609, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1609 = 126779981 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1617 (h1 : 1 < 1617) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1617 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1601, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1601 = 125531657 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1618 (h1 : 1 < 1618) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1618 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1608, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1608 = 126624727 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1619 (h1 : 1 < 1619) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1619 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1603, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1603 = 125845553 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1620 (h1 : 1 < 1620) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1620 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨58, 1562, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 58 + polygonal 100 1562 = 119637779 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1621 (h1 : 1 < 1621) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1621 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1617, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1617 = 128042731 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1622 (h1 : 1 < 1622) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1622 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨27, 1595, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 27 + polygonal 100 1595 = 124614739 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1623 (h1 : 1 < 1623) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1623 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 1618, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 1618 = 128201587 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1624 (h1 : 1 < 1624) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1624 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1622, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1622 = 128835559 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1625 (h1 : 1 < 1625) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1625 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨21, 1604, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 21 + polygonal 100 1604 = 126011383 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1626 (h1 : 1 < 1626) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1626 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 1615, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 1615 = 127730851 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1627 (h1 : 1 < 1627) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1627 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1626, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1626 = 129471877 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1628 (h1 : 1 < 1628) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1628 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1622, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1622 = 128836921 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1629 (h1 : 1 < 1629) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1629 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1625, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1625 = 129313211 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1630 (h1 : 1 < 1630) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1630 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1616, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1616 = 127892617 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1631 (h1 : 1 < 1631) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1631 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1619, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1619 = 128365591 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1632 (h1 : 1 < 1632) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1632 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 1621, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 1621 = 128681947 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1633 (h1 : 1 < 1633) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1633 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1617, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1617 = 128053801 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1634 (h1 : 1 < 1634) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1634 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨51, 1583, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 51 + polygonal 100 1583 = 122836303 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1635 (h1 : 1 < 1635) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1635 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1619, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1619 = 128370833 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1636 (h1 : 1 < 1636) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1636 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1634, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1634 = 130749511 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1637 (h1 : 1 < 1637) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1637 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1625, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1625 = 129319039 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1638 (h1 : 1 < 1638) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1638 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨34, 1604, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 34 + polygonal 100 1604 = 126045443 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1639 (h1 : 1 < 1639) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1639 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1627, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1627 = 129637639 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1640 (h1 : 1 < 1640) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1640 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1637, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1637 = 131230399 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1641 (h1 : 1 < 1641) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1641 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1640, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1640 = 131711681 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1642 (h1 : 1 < 1642) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1642 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1635, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1635 = 130911589 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1643 (h1 : 1 < 1643) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1643 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1639, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1639 = 131551643 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1644 (h1 : 1 < 1644) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1644 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 1625, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 1625 = 129329231 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1645 (h1 : 1 < 1645) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1645 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1641, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1641 = 131872987 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1646 (h1 : 1 < 1646) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1646 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1639, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1639 = 131553101 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1647 (h1 : 1 < 1647) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1647 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1646, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1646 = 132677477 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1648 (h1 : 1 < 1648) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1648 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1642, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1642 = 132034681 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1649 (h1 : 1 < 1649) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1649 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1648, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1648 = 133000193 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1650 (h1 : 1 < 1650) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1650 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1648, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1648 = 133000291 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num

private theorem block_1501_1525 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1525) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_1501 h0
  · exact exists_1502 h0
  · exact exists_1503 h0
  · exact exists_1504 h0
  · exact exists_1505 h0
  · exact exists_1506 h0
  · exact exists_1507 h0
  · exact exists_1508 h0
  · exact exists_1509 h0
  · exact exists_1510 h0
  · exact exists_1511 h0
  · exact exists_1512 h0
  · exact exists_1513 h0
  · exact exists_1514 h0
  · exact exists_1515 h0
  · exact exists_1516 h0
  · exact exists_1517 h0
  · exact exists_1518 h0
  · exact exists_1519 h0
  · exact exists_1520 h0
  · exact exists_1521 h0
  · exact exists_1522 h0
  · exact exists_1523 h0
  · exact exists_1524 h0
  · exact exists_1525 h0
private theorem block_1526_1550 (n : ℕ) (hlo : 1526 ≤ n) (hhi : n ≤ 1550) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_1526 h0
  · exact exists_1527 h0
  · exact exists_1528 h0
  · exact exists_1529 h0
  · exact exists_1530 h0
  · exact exists_1531 h0
  · exact exists_1532 h0
  · exact exists_1533 h0
  · exact exists_1534 h0
  · exact exists_1535 h0
  · exact exists_1536 h0
  · exact exists_1537 h0
  · exact exists_1538 h0
  · exact exists_1539 h0
  · exact exists_1540 h0
  · exact exists_1541 h0
  · exact exists_1542 h0
  · exact exists_1543 h0
  · exact exists_1544 h0
  · exact exists_1545 h0
  · exact exists_1546 h0
  · exact exists_1547 h0
  · exact exists_1548 h0
  · exact exists_1549 h0
  · exact exists_1550 h0
private theorem block_1551_1575 (n : ℕ) (hlo : 1551 ≤ n) (hhi : n ≤ 1575) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
private theorem block_1576_1600 (n : ℕ) (hlo : 1576 ≤ n) (hhi : n ≤ 1600) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
private theorem block_1601_1625 (n : ℕ) (hlo : 1601 ≤ n) (hhi : n ≤ 1625) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
private theorem block_1626_1650 (n : ℕ) (hlo : 1626 ≤ n) (hhi : n ≤ 1650) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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

private theorem of_range (n : ℕ) (hlo : 1501 ≤ n) (hN : n ≤ 1650) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  rcases Nat.lt_or_ge n 1526 with h1526 | h1526
  · exact block_1501_1525 n hlo (Nat.lt_succ_iff.mp h1526) h0
  rcases Nat.lt_or_ge n 1551 with h1551 | h1551
  · exact block_1526_1550 n h1526 (Nat.lt_succ_iff.mp h1551) h0
  rcases Nat.lt_or_ge n 1576 with h1576 | h1576
  · exact block_1551_1575 n h1551 (Nat.lt_succ_iff.mp h1576) h0
  rcases Nat.lt_or_ge n 1601 with h1601 | h1601
  · exact block_1576_1600 n h1576 (Nat.lt_succ_iff.mp h1601) h0
  rcases Nat.lt_or_ge n 1626 with h1626 | h1626
  · exact block_1601_1625 n h1601 (Nat.lt_succ_iff.mp h1626) h0
  exact block_1626_1650 n h1626 hN h0

def H1 : Prop := ∀ n : ℕ, 1500 < n → n ≤ 1650 → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime

def H2 : Prop := ∀ n : ℕ, 1650 < n → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1501 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1650
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
