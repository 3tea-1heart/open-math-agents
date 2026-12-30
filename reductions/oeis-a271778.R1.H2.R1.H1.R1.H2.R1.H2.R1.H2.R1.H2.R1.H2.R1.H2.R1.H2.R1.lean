import OMAReductions.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a271778.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1650 (cases in [1501, 1650]). -/

namespace OMA.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1501 (ho : 1501 % 2 = 1) :
    ∃ x y z w : ℕ, 1501 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 32, 16, 14, by norm_num, ⟨53, by norm_num⟩⟩
private theorem exists_1502 (ho : 1502 % 2 = 1) :
    ∃ x y z w : ℕ, 1502 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1503 (ho : 1503 % 2 = 1) :
    ∃ x y z w : ℕ, 1503 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 21, 31, 10, by norm_num, ⟨73, by norm_num⟩⟩
private theorem exists_1504 (ho : 1504 % 2 = 1) :
    ∃ x y z w : ℕ, 1504 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1505 (ho : 1505 % 2 = 1) :
    ∃ x y z w : ℕ, 1505 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 18, 29, 18, by norm_num, ⟨51, by norm_num⟩⟩
private theorem exists_1506 (ho : 1506 % 2 = 1) :
    ∃ x y z w : ℕ, 1506 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1507 (ho : 1507 % 2 = 1) :
    ∃ x y z w : ℕ, 1507 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 19, 28, 19, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_1508 (ho : 1508 % 2 = 1) :
    ∃ x y z w : ℕ, 1508 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1509 (ho : 1509 % 2 = 1) :
    ∃ x y z w : ℕ, 1509 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 36, 4, 14, by norm_num, ⟨49, by norm_num⟩⟩
private theorem exists_1510 (ho : 1510 % 2 = 1) :
    ∃ x y z w : ℕ, 1510 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1511 (ho : 1511 % 2 = 1) :
    ∃ x y z w : ℕ, 1511 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 31, 18, 15, by norm_num, ⟨52, by norm_num⟩⟩
private theorem exists_1512 (ho : 1512 % 2 = 1) :
    ∃ x y z w : ℕ, 1512 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1513 (ho : 1513 % 2 = 1) :
    ∃ x y z w : ℕ, 1513 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 6, 30, 24, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_1514 (ho : 1514 % 2 = 1) :
    ∃ x y z w : ℕ, 1514 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1515 (ho : 1515 % 2 = 1) :
    ∃ x y z w : ℕ, 1515 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨11, 25, 25, 12, by norm_num, ⟨63, by norm_num⟩⟩
private theorem exists_1516 (ho : 1516 % 2 = 1) :
    ∃ x y z w : ℕ, 1516 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1517 (ho : 1517 % 2 = 1) :
    ∃ x y z w : ℕ, 1517 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 38, 6, 6, by norm_num, ⟨65, by norm_num⟩⟩
private theorem exists_1518 (ho : 1518 % 2 = 1) :
    ∃ x y z w : ℕ, 1518 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1519 (ho : 1519 % 2 = 1) :
    ∃ x y z w : ℕ, 1519 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 21, 27, 18, by norm_num, ⟨49, by norm_num⟩⟩
private theorem exists_1520 (ho : 1520 % 2 = 1) :
    ∃ x y z w : ℕ, 1520 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1521 (ho : 1521 % 2 = 1) :
    ∃ x y z w : ℕ, 1521 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 6, 30, 24, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_1522 (ho : 1522 % 2 = 1) :
    ∃ x y z w : ℕ, 1522 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1523 (ho : 1523 % 2 = 1) :
    ∃ x y z w : ℕ, 1523 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨9, 11, 36, 5, by norm_num, ⟨82, by norm_num⟩⟩
private theorem exists_1524 (ho : 1524 % 2 = 1) :
    ∃ x y z w : ℕ, 1524 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1525 (ho : 1525 % 2 = 1) :
    ∃ x y z w : ℕ, 1525 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 30, 15, 20, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_1526 (ho : 1526 % 2 = 1) :
    ∃ x y z w : ℕ, 1526 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1527 (ho : 1527 % 2 = 1) :
    ∃ x y z w : ℕ, 1527 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 3, 35, 17, by norm_num, ⟨62, by norm_num⟩⟩
private theorem exists_1528 (ho : 1528 % 2 = 1) :
    ∃ x y z w : ℕ, 1528 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1529 (ho : 1529 % 2 = 1) :
    ∃ x y z w : ℕ, 1529 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 30, 22, 12, by norm_num, ⟨63, by norm_num⟩⟩
private theorem exists_1530 (ho : 1530 % 2 = 1) :
    ∃ x y z w : ℕ, 1530 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1531 (ho : 1531 % 2 = 1) :
    ∃ x y z w : ℕ, 1531 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 33, 9, 19, by norm_num, ⟨28, by norm_num⟩⟩
private theorem exists_1532 (ho : 1532 % 2 = 1) :
    ∃ x y z w : ℕ, 1532 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1533 (ho : 1533 % 2 = 1) :
    ∃ x y z w : ℕ, 1533 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 34, 11, 16, by norm_num, ⟨45, by norm_num⟩⟩
private theorem exists_1534 (ho : 1534 % 2 = 1) :
    ∃ x y z w : ℕ, 1534 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1535 (ho : 1535 % 2 = 1) :
    ∃ x y z w : ℕ, 1535 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨7, 15, 35, 6, by norm_num, ⟨81, by norm_num⟩⟩
private theorem exists_1536 (ho : 1536 % 2 = 1) :
    ∃ x y z w : ℕ, 1536 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1537 (ho : 1537 % 2 = 1) :
    ∃ x y z w : ℕ, 1537 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 8, 37, 10, by norm_num, ⟨79, by norm_num⟩⟩
private theorem exists_1538 (ho : 1538 % 2 = 1) :
    ∃ x y z w : ℕ, 1538 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1539 (ho : 1539 % 2 = 1) :
    ∃ x y z w : ℕ, 1539 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 27, 27, 9, by norm_num, ⟨72, by norm_num⟩⟩
private theorem exists_1540 (ho : 1540 % 2 = 1) :
    ∃ x y z w : ℕ, 1540 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1541 (ho : 1541 % 2 = 1) :
    ∃ x y z w : ℕ, 1541 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 30, 20, 15, by norm_num, ⟨54, by norm_num⟩⟩
private theorem exists_1542 (ho : 1542 % 2 = 1) :
    ∃ x y z w : ℕ, 1542 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1543 (ho : 1543 % 2 = 1) :
    ∃ x y z w : ℕ, 1543 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 23, 23, 22, by norm_num, ⟨19, by norm_num⟩⟩
private theorem exists_1544 (ho : 1544 % 2 = 1) :
    ∃ x y z w : ℕ, 1544 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1545 (ho : 1545 % 2 = 1) :
    ∃ x y z w : ℕ, 1545 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 18, 34, 8, by norm_num, ⟨79, by norm_num⟩⟩
private theorem exists_1546 (ho : 1546 % 2 = 1) :
    ∃ x y z w : ℕ, 1546 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1547 (ho : 1547 % 2 = 1) :
    ∃ x y z w : ℕ, 1547 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 3, 31, 24, by norm_num, ⟨15, by norm_num⟩⟩
private theorem exists_1548 (ho : 1548 % 2 = 1) :
    ∃ x y z w : ℕ, 1548 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1549 (ho : 1549 % 2 = 1) :
    ∃ x y z w : ℕ, 1549 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 28, 19, 20, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_1550 (ho : 1550 % 2 = 1) :
    ∃ x y z w : ℕ, 1550 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1551 (ho : 1551 % 2 = 1) :
    ∃ x y z w : ℕ, 1551 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 35, 1, 18, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_1552 (ho : 1552 % 2 = 1) :
    ∃ x y z w : ℕ, 1552 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1553 (ho : 1553 % 2 = 1) :
    ∃ x y z w : ℕ, 1553 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨21, 6, 26, 20, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_1554 (ho : 1554 % 2 = 1) :
    ∃ x y z w : ℕ, 1554 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1555 (ho : 1555 % 2 = 1) :
    ∃ x y z w : ℕ, 1555 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 13, 37, 4, by norm_num, ⟨85, by norm_num⟩⟩
private theorem exists_1556 (ho : 1556 % 2 = 1) :
    ∃ x y z w : ℕ, 1556 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1557 (ho : 1557 % 2 = 1) :
    ∃ x y z w : ℕ, 1557 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 2, 32, 23, by norm_num, ⟨30, by norm_num⟩⟩
private theorem exists_1558 (ho : 1558 % 2 = 1) :
    ∃ x y z w : ℕ, 1558 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1559 (ho : 1559 % 2 = 1) :
    ∃ x y z w : ℕ, 1559 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 37, 9, 10, by norm_num, ⟨61, by norm_num⟩⟩
private theorem exists_1560 (ho : 1560 % 2 = 1) :
    ∃ x y z w : ℕ, 1560 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1561 (ho : 1561 % 2 = 1) :
    ∃ x y z w : ℕ, 1561 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 34, 2, 20, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_1562 (ho : 1562 % 2 = 1) :
    ∃ x y z w : ℕ, 1562 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1563 (ho : 1563 % 2 = 1) :
    ∃ x y z w : ℕ, 1563 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 1, 32, 23, by norm_num, ⟨30, by norm_num⟩⟩
private theorem exists_1564 (ho : 1564 % 2 = 1) :
    ∃ x y z w : ℕ, 1564 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1565 (ho : 1565 % 2 = 1) :
    ∃ x y z w : ℕ, 1565 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 38, 0, 11, by norm_num, ⟨58, by norm_num⟩⟩
private theorem exists_1566 (ho : 1566 % 2 = 1) :
    ∃ x y z w : ℕ, 1566 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1567 (ho : 1567 % 2 = 1) :
    ∃ x y z w : ℕ, 1567 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 23, 29, 14, by norm_num, ⟨65, by norm_num⟩⟩
private theorem exists_1568 (ho : 1568 % 2 = 1) :
    ∃ x y z w : ℕ, 1568 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1569 (ho : 1569 % 2 = 1) :
    ∃ x y z w : ℕ, 1569 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 36, 16, 4, by norm_num, ⟨71, by norm_num⟩⟩
private theorem exists_1570 (ho : 1570 % 2 = 1) :
    ∃ x y z w : ℕ, 1570 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1571 (ho : 1571 % 2 = 1) :
    ∃ x y z w : ℕ, 1571 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 7, 39, 1, by norm_num, ⟨88, by norm_num⟩⟩
private theorem exists_1572 (ho : 1572 % 2 = 1) :
    ∃ x y z w : ℕ, 1572 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1573 (ho : 1573 % 2 = 1) :
    ∃ x y z w : ℕ, 1573 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 28, 28, 2, by norm_num, ⟨79, by norm_num⟩⟩
private theorem exists_1574 (ho : 1574 % 2 = 1) :
    ∃ x y z w : ℕ, 1574 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1575 (ho : 1575 % 2 = 1) :
    ∃ x y z w : ℕ, 1575 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 27, 19, 22, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_1576 (ho : 1576 % 2 = 1) :
    ∃ x y z w : ℕ, 1576 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1577 (ho : 1577 % 2 = 1) :
    ∃ x y z w : ℕ, 1577 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 34, 15, 14, by norm_num, ⟨55, by norm_num⟩⟩
private theorem exists_1578 (ho : 1578 % 2 = 1) :
    ∃ x y z w : ℕ, 1578 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1579 (ho : 1579 % 2 = 1) :
    ∃ x y z w : ℕ, 1579 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 23, 32, 1, by norm_num, ⟨82, by norm_num⟩⟩
private theorem exists_1580 (ho : 1580 % 2 = 1) :
    ∃ x y z w : ℕ, 1580 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1581 (ho : 1581 % 2 = 1) :
    ∃ x y z w : ℕ, 1581 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 34, 8, 19, by norm_num, ⟨30, by norm_num⟩⟩
private theorem exists_1582 (ho : 1582 % 2 = 1) :
    ∃ x y z w : ℕ, 1582 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1583 (ho : 1583 % 2 = 1) :
    ∃ x y z w : ℕ, 1583 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 33, 13, 18, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_1584 (ho : 1584 % 2 = 1) :
    ∃ x y z w : ℕ, 1584 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1585 (ho : 1585 % 2 = 1) :
    ∃ x y z w : ℕ, 1585 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 4, 37, 14, by norm_num, ⟨73, by norm_num⟩⟩
private theorem exists_1586 (ho : 1586 % 2 = 1) :
    ∃ x y z w : ℕ, 1586 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1587 (ho : 1587 % 2 = 1) :
    ∃ x y z w : ℕ, 1587 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 23, 23, 23, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_1588 (ho : 1588 % 2 = 1) :
    ∃ x y z w : ℕ, 1588 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1589 (ho : 1589 % 2 = 1) :
    ∃ x y z w : ℕ, 1589 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 22, 24, 23, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_1590 (ho : 1590 % 2 = 1) :
    ∃ x y z w : ℕ, 1590 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1591 (ho : 1591 % 2 = 1) :
    ∃ x y z w : ℕ, 1591 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 23, 23, 23, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_1592 (ho : 1592 % 2 = 1) :
    ∃ x y z w : ℕ, 1592 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1593 (ho : 1593 % 2 = 1) :
    ∃ x y z w : ℕ, 1593 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 12, 31, 22, by norm_num, ⟨37, by norm_num⟩⟩
private theorem exists_1594 (ho : 1594 % 2 = 1) :
    ∃ x y z w : ℕ, 1594 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1595 (ho : 1595 % 2 = 1) :
    ∃ x y z w : ℕ, 1595 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 33, 7, 21, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_1596 (ho : 1596 % 2 = 1) :
    ∃ x y z w : ℕ, 1596 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1597 (ho : 1597 % 2 = 1) :
    ∃ x y z w : ℕ, 1597 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨8, 34, 16, 11, by norm_num, ⟨62, by norm_num⟩⟩
private theorem exists_1598 (ho : 1598 % 2 = 1) :
    ∃ x y z w : ℕ, 1598 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1599 (ho : 1599 % 2 = 1) :
    ∃ x y z w : ℕ, 1599 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 9, 34, 19, by norm_num, ⟨56, by norm_num⟩⟩
private theorem exists_1600 (ho : 1600 % 2 = 1) :
    ∃ x y z w : ℕ, 1600 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1601 (ho : 1601 % 2 = 1) :
    ∃ x y z w : ℕ, 1601 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 26, 21, 22, by norm_num, ⟨19, by norm_num⟩⟩
private theorem exists_1602 (ho : 1602 % 2 = 1) :
    ∃ x y z w : ℕ, 1602 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1603 (ho : 1603 % 2 = 1) :
    ∃ x y z w : ℕ, 1603 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 23, 23, 23, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_1604 (ho : 1604 % 2 = 1) :
    ∃ x y z w : ℕ, 1604 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1605 (ho : 1605 % 2 = 1) :
    ∃ x y z w : ℕ, 1605 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 30, 17, 20, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_1606 (ho : 1606 % 2 = 1) :
    ∃ x y z w : ℕ, 1606 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1607 (ho : 1607 % 2 = 1) :
    ∃ x y z w : ℕ, 1607 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 33, 17, 15, by norm_num, ⟨54, by norm_num⟩⟩
private theorem exists_1608 (ho : 1608 % 2 = 1) :
    ∃ x y z w : ℕ, 1608 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1609 (ho : 1609 % 2 = 1) :
    ∃ x y z w : ℕ, 1609 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 6, 33, 22, by norm_num, ⟨41, by norm_num⟩⟩
private theorem exists_1610 (ho : 1610 % 2 = 1) :
    ∃ x y z w : ℕ, 1610 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1611 (ho : 1611 % 2 = 1) :
    ∃ x y z w : ℕ, 1611 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 33, 9, 21, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_1612 (ho : 1612 % 2 = 1) :
    ∃ x y z w : ℕ, 1612 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1613 (ho : 1613 % 2 = 1) :
    ∃ x y z w : ℕ, 1613 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 26, 30, 6, by norm_num, ⟨79, by norm_num⟩⟩
private theorem exists_1614 (ho : 1614 % 2 = 1) :
    ∃ x y z w : ℕ, 1614 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1615 (ho : 1615 % 2 = 1) :
    ∃ x y z w : ℕ, 1615 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 7, 38, 11, by norm_num, ⟨80, by norm_num⟩⟩
private theorem exists_1616 (ho : 1616 % 2 = 1) :
    ∃ x y z w : ℕ, 1616 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1617 (ho : 1617 % 2 = 1) :
    ∃ x y z w : ℕ, 1617 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 16, 28, 24, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_1618 (ho : 1618 % 2 = 1) :
    ∃ x y z w : ℕ, 1618 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1619 (ho : 1619 % 2 = 1) :
    ∃ x y z w : ℕ, 1619 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 29, 27, 7, by norm_num, ⟨76, by norm_num⟩⟩
private theorem exists_1620 (ho : 1620 % 2 = 1) :
    ∃ x y z w : ℕ, 1620 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1621 (ho : 1621 % 2 = 1) :
    ∃ x y z w : ℕ, 1621 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 34, 7, 20, by norm_num, ⟨23, by norm_num⟩⟩
private theorem exists_1622 (ho : 1622 % 2 = 1) :
    ∃ x y z w : ℕ, 1622 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1623 (ho : 1623 % 2 = 1) :
    ∃ x y z w : ℕ, 1623 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 23, 23, 23, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_1624 (ho : 1624 % 2 = 1) :
    ∃ x y z w : ℕ, 1624 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1625 (ho : 1625 % 2 = 1) :
    ∃ x y z w : ℕ, 1625 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨15, 30, 10, 20, by norm_num, ⟨15, by norm_num⟩⟩
private theorem exists_1626 (ho : 1626 % 2 = 1) :
    ∃ x y z w : ℕ, 1626 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1627 (ho : 1627 % 2 = 1) :
    ∃ x y z w : ℕ, 1627 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨11, 31, 17, 16, by norm_num, ⟨49, by norm_num⟩⟩
private theorem exists_1628 (ho : 1628 % 2 = 1) :
    ∃ x y z w : ℕ, 1628 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1629 (ho : 1629 % 2 = 1) :
    ∃ x y z w : ℕ, 1629 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 27, 24, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_1630 (ho : 1630 % 2 = 1) :
    ∃ x y z w : ℕ, 1630 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1631 (ho : 1631 % 2 = 1) :
    ∃ x y z w : ℕ, 1631 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 31, 15, 21, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_1632 (ho : 1632 % 2 = 1) :
    ∃ x y z w : ℕ, 1632 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1633 (ho : 1633 % 2 = 1) :
    ∃ x y z w : ℕ, 1633 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 4, 40, 4, by norm_num, ⟨89, by norm_num⟩⟩
private theorem exists_1634 (ho : 1634 % 2 = 1) :
    ∃ x y z w : ℕ, 1634 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1635 (ho : 1635 % 2 = 1) :
    ∃ x y z w : ℕ, 1635 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨9, 37, 4, 13, by norm_num, ⟨54, by norm_num⟩⟩
private theorem exists_1636 (ho : 1636 % 2 = 1) :
    ∃ x y z w : ℕ, 1636 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1637 (ho : 1637 % 2 = 1) :
    ∃ x y z w : ℕ, 1637 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 6, 40, 1, by norm_num, ⟨90, by norm_num⟩⟩
private theorem exists_1638 (ho : 1638 % 2 = 1) :
    ∃ x y z w : ℕ, 1638 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1639 (ho : 1639 % 2 = 1) :
    ∃ x y z w : ℕ, 1639 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 23, 25, 22, by norm_num, ⟨29, by norm_num⟩⟩
private theorem exists_1640 (ho : 1640 % 2 = 1) :
    ∃ x y z w : ℕ, 1640 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1641 (ho : 1641 % 2 = 1) :
    ∃ x y z w : ℕ, 1641 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 14, 31, 22, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_1642 (ho : 1642 % 2 = 1) :
    ∃ x y z w : ℕ, 1642 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1643 (ho : 1643 % 2 = 1) :
    ∃ x y z w : ℕ, 1643 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 39, 1, 11, by norm_num, ⟨60, by norm_num⟩⟩
private theorem exists_1644 (ho : 1644 % 2 = 1) :
    ∃ x y z w : ℕ, 1644 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1645 (ho : 1645 % 2 = 1) :
    ∃ x y z w : ℕ, 1645 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 22, 26, 22, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_1646 (ho : 1646 % 2 = 1) :
    ∃ x y z w : ℕ, 1646 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1647 (ho : 1647 % 2 = 1) :
    ∃ x y z w : ℕ, 1647 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 19, 29, 21, by norm_num, ⟨42, by norm_num⟩⟩
private theorem exists_1648 (ho : 1648 % 2 = 1) :
    ∃ x y z w : ℕ, 1648 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1649 (ho : 1649 % 2 = 1) :
    ∃ x y z w : ℕ, 1649 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 38, 3, 14, by norm_num, ⟨53, by norm_num⟩⟩
private theorem exists_1650 (ho : 1650 % 2 = 1) :
    ∃ x y z w : ℕ, 1650 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)

private theorem block_1501_1525 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1525) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_1526_1550 (n : ℕ) (hlo : 1526 ≤ n) (hhi : n ≤ 1550) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_1551_1575 (n : ℕ) (hlo : 1551 ≤ n) (hhi : n ≤ 1575) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_1576_1600 (n : ℕ) (hlo : 1576 ≤ n) (hhi : n ≤ 1600) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_1601_1625 (n : ℕ) (hlo : 1601 ≤ n) (hhi : n ≤ 1625) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_1626_1650 (n : ℕ) (hlo : 1626 ≤ n) (hhi : n ≤ 1650) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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

private theorem of_range (n : ℕ) (hlo : 1501 ≤ n) (hN : n ≤ 1650) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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

def H1 : Prop := ∀ n : ℕ, 1500 < n → n ≤ 1650 → n % 2 = 1 → ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ)

def H2 : Prop := ∀ n : ℕ, 1650 < n → n % 2 = 1 → ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1501 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1650
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
