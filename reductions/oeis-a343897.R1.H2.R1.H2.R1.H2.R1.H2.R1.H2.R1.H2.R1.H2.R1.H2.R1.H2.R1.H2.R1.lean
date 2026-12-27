import OMAReductions.R_oeis_a343897_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a343897.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1750 (cases in [1601, 1750]). -/

namespace OMA.R_oeis_a343897_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1601 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1601 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 70, 1525, by decide, by decide, by decide, by decide, ⟨465965, by decide⟩⟩
private theorem exists_1602 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1602 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨2, 850, 748, by decide, by decide, by decide, by decide, ⟨2771408, by decide⟩⟩
private theorem exists_1603 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1603 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨49, 1225, 280, by decide, by decide, by decide, by decide, ⟨1516060, by decide⟩⟩
private theorem exists_1604 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1604 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 908, 684, by decide, by decide, by decide, by decide, ⟨2707368, by decide⟩⟩
private theorem exists_1605 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1605 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 1545, 30, by decide, by decide, by decide, by decide, ⟨222300, by decide⟩⟩
private theorem exists_1606 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1606 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨1, 268, 1336, by decide, by decide, by decide, by decide, ⟨1560712, by decide⟩⟩
private theorem exists_1607 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1607 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨30, 35, 1512, by decide, by decide, by decide, by decide, ⟨336000, by decide⟩⟩
private theorem exists_1608 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1608 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨44, 728, 792, by decide, by decide, by decide, by decide, ⟨2523488, by decide⟩⟩
private theorem exists_1609 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1609 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 1365, 216, by decide, by decide, by decide, by decide, ⟨1287552, by decide⟩⟩
private theorem exists_1610 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1610 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 1100, 488, by decide, by decide, by decide, by decide, ⟨2340536, by decide⟩⟩
private theorem exists_1611 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1611 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨30, 231, 1320, by decide, by decide, by decide, by decide, ⟨1346400, by decide⟩⟩
private theorem exists_1612 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1612 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 1336, 260, by decide, by decide, by decide, by decide, ⟨1514752, by decide⟩⟩
private theorem exists_1613 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1613 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 407, 1184, by decide, by decide, by decide, by decide, ⟨2101748, by decide⟩⟩
private theorem exists_1614 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1614 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 94, 1504, by decide, by decide, by decide, by decide, ⟨619648, by decide⟩⟩
private theorem exists_1615 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1615 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 482, 1111, by decide, by decide, by decide, by decide, ⟨2335223, by decide⟩⟩
private theorem exists_1616 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1616 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨16, 144, 1440, by decide, by decide, by decide, by decide, ⟨912384, by decide⟩⟩
private theorem exists_1617 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1617 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 369, 1230, by decide, by decide, by decide, by decide, ⟨1979316, by decide⟩⟩
private theorem exists_1618 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1618 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨34, 1054, 496, by decide, by decide, by decide, by decide, ⟨2285072, by decide⟩⟩
private theorem exists_1619 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1619 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 1545, 44, by decide, by decide, by decide, by decide, ⟨310500, by decide⟩⟩
private theorem exists_1620 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1620 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 801, 801, by decide, by decide, by decide, by decide, ⟨2797092, by decide⟩⟩
private theorem exists_1621 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1621 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 299, 1292, by decide, by decide, by decide, by decide, ⟨1687204, by decide⟩⟩
private theorem exists_1622 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1622 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 1150, 442, by decide, by decide, by decide, by decide, ⟨2216990, by decide⟩⟩
private theorem exists_1623 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1623 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨17, 637, 952, by decide, by decide, by decide, by decide, ⟨2645132, by decide⟩⟩
private theorem exists_1624 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1624 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨20, 560, 1024, by decide, by decide, by decide, by decide, ⟨2502400, by decide⟩⟩
private theorem exists_1625 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1625 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨26, 52, 1521, by decide, by decide, by decide, by decide, ⟨405262, by decide⟩⟩
private theorem exists_1626 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1626 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 238, 1360, by decide, by decide, by decide, by decide, ⟨1414672, by decide⟩⟩
private theorem exists_1627 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1627 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨32, 1248, 315, by decide, by decide, by decide, by decide, ⟨1721856, by decide⟩⟩
private theorem exists_1628 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1628 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 20, 1600, by decide, by decide, by decide, by decide, ⟨143680, by decide⟩⟩
private theorem exists_1629 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1629 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 302, 1309, by decide, by decide, by decide, by decide, ⟨1724353, by decide⟩⟩
private theorem exists_1630 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1630 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 1058, 552, by decide, by decide, by decide, by decide, ⟨2546192, by decide⟩⟩
private theorem exists_1631 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1631 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨44, 1367, 176, by decide, by decide, by decide, by decide, ⟨1076768, by decide⟩⟩
private theorem exists_1632 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1632 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨24, 792, 792, by decide, by decide, by decide, by decide, ⟨2737152, by decide⟩⟩
private theorem exists_1633 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1633 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 509, 1114, by decide, by decide, by decide, by decide, ⟨2471812, by decide⟩⟩
private theorem exists_1634 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1634 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 1542, 80, by decide, by decide, by decide, by decide, ⟨538992, by decide⟩⟩
private theorem exists_1635 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1635 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 1605, 12, by decide, by decide, by decide, by decide, ⟨101916, by decide⟩⟩
private theorem exists_1636 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1636 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨20, 1560, 36, by decide, by decide, by decide, by decide, ⟨274800, by decide⟩⟩
private theorem exists_1637 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1637 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨85, 938, 529, by decide, by decide, by decide, by decide, ⟨2199649, by decide⟩⟩
private theorem exists_1638 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1638 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 350, 1260, by decide, by decide, by decide, by decide, ⟨1924720, by decide⟩⟩
private theorem exists_1639 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1639 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨1, 1633, 4, by decide, by decide, by decide, by decide, ⟨29212, by decide⟩⟩
private theorem exists_1640 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1640 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨55, 154, 1376, by decide, by decide, by decide, by decide, ⟨1010152, by decide⟩⟩
private theorem exists_1641 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1641 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨21, 3, 1596, by decide, by decide, by decide, by decide, ⟨181692, by decide⟩⟩
private theorem exists_1642 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1642 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨36, 1522, 48, by decide, by decide, by decide, by decide, ⟨386688, by decide⟩⟩
private theorem exists_1643 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1643 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨31, 17, 1564, by decide, by decide, by decide, by decide, ⟨285668, by decide⟩⟩
private theorem exists_1644 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1644 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨12, 900, 720, by decide, by decide, by decide, by decide, ⟨2825280, by decide⟩⟩
private theorem exists_1645 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1645 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 447, 1192, by decide, by decide, by decide, by decide, ⟨2322612, by decide⟩⟩
private theorem exists_1646 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1646 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 900, 710, by decide, by decide, by decide, by decide, ⟨2786940, by decide⟩⟩
private theorem exists_1647 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1647 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨1, 1225, 420, by decide, by decide, by decide, by decide, ⟨2242660, by decide⟩⟩
private theorem exists_1648 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1648 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨39, 985, 585, by decide, by decide, by decide, by decide, ⟨2519400, by decide⟩⟩
private theorem exists_1649 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1649 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨17, 34, 1581, by decide, by decide, by decide, by decide, ⟨275417, by decide⟩⟩
private theorem exists_1650 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1650 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨1, 1622, 26, by decide, by decide, by decide, by decide, ⟨183938, by decide⟩⟩
private theorem exists_1651 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1651 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 15, 1600, by decide, by decide, by decide, by decide, ⟨187080, by decide⟩⟩
private theorem exists_1652 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1652 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 728, 896, by decide, by decide, by decide, by decide, ⟨2844352, by decide⟩⟩
private theorem exists_1653 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1653 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨25, 35, 1568, by decide, by decide, by decide, by decide, ⟨319060, by decide⟩⟩
private theorem exists_1654 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1654 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 30, 1596, by decide, by decide, by decide, by decide, ⟨240912, by decide⟩⟩
private theorem exists_1655 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1655 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨75, 65, 1440, by decide, by decide, by decide, by decide, ⟨710700, by decide⟩⟩
private theorem exists_1656 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1656 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨40, 392, 1184, by decide, by decide, by decide, by decide, ⟨2040064, by decide⟩⟩
private theorem exists_1657 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1657 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨59, 63, 1476, by decide, by decide, by decide, by decide, ⟨620028, by decide⟩⟩
private theorem exists_1658 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1658 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨23, 140, 1472, by decide, by decide, by decide, by decide, ⟨916688, by decide⟩⟩
private theorem exists_1659 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1659 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨21, 77, 1540, by decide, by decide, by decide, by decide, ⟨545468, by decide⟩⟩
private theorem exists_1660 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1660 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 12, 1632, by decide, by decide, by decide, by decide, ⟨110592, by decide⟩⟩
private theorem exists_1661 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1661 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨60, 56, 1485, by decide, by decide, by decide, by decide, ⟨601500, by decide⟩⟩
private theorem exists_1662 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1662 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 1330, 304, by decide, by decide, by decide, by decide, ⟨1764112, by decide⟩⟩
private theorem exists_1663 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1663 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨22, 1540, 79, by decide, by decide, by decide, by decide, ⟨547426, by decide⟩⟩
private theorem exists_1664 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1664 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨56, 1400, 152, by decide, by decide, by decide, by decide, ⟨980224, by decide⟩⟩
private theorem exists_1665 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1665 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 1639, 4, by decide, by decide, by decide, by decide, ⟨77572, by decide⟩⟩
private theorem exists_1666 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1666 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 360, 1296, by decide, by decide, by decide, by decide, ⟨2034000, by decide⟩⟩
private theorem exists_1667 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1667 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 244, 1403, by decide, by decide, by decide, by decide, ⟨1494134, by decide⟩⟩
private theorem exists_1668 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1668 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨12, 84, 1560, by decide, by decide, by decide, by decide, ⟨580032, by decide⟩⟩
private theorem exists_1669 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1669 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨75, 1475, 44, by decide, by decide, by decide, by decide, ⟨525500, by decide⟩⟩
private theorem exists_1670 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1670 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 1638, 18, by decide, by decide, by decide, by decide, ⟨136458, by decide⟩⟩
private theorem exists_1671 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1671 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 1325, 316, by decide, by decide, by decide, by decide, ⟨1826980, by decide⟩⟩
private theorem exists_1672 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1672 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨17, 343, 1295, by decide, by decide, by decide, by decide, ⟨1939924, by decide⟩⟩
private theorem exists_1673 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1673 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨21, 1267, 364, by decide, by decide, by decide, by decide, ⟨2013508, by decide⟩⟩
private theorem exists_1674 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1674 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 1339, 309, by decide, by decide, by decide, by decide, ⟨1804972, by decide⟩⟩
private theorem exists_1675 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1675 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨90, 1047, 448, by decide, by decide, by decide, by decide, ⟨2090328, by decide⟩⟩
private theorem exists_1676 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1676 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 964, 704, by decide, by decide, by decide, by decide, ⟨2958272, by decide⟩⟩
private theorem exists_1677 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1677 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨70, 742, 795, by decide, by decide, by decide, by decide, ⟨2597000, by decide⟩⟩
private theorem exists_1678 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1678 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 616, 1040, by decide, by decide, by decide, by decide, ⟨2793296, by decide⟩⟩
private theorem exists_1679 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1679 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨27, 117, 1508, by decide, by decide, by decide, by decide, ⟨799812, by decide⟩⟩
private theorem exists_1680 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1680 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 1561, 105, by decide, by decide, by decide, by decide, ⟨715792, by decide⟩⟩
private theorem exists_1681 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1681 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 695, 980, by decide, by decide, by decide, by decide, ⟨2968900, by decide⟩⟩
private theorem exists_1682 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1682 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨22, 230, 1408, by decide, by decide, by decide, by decide, ⟨1421552, by decide⟩⟩
private theorem exists_1683 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1683 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨2, 1391, 288, by decide, by decide, by decide, by decide, ⟨1746248, by decide⟩⟩
private theorem exists_1684 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1684 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨60, 700, 864, by decide, by decide, by decide, by decide, ⟨2656320, by decide⟩⟩
private theorem exists_1685 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1685 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨35, 595, 1020, by decide, by decide, by decide, by decide, ⟨2653700, by decide⟩⟩
private theorem exists_1686 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1686 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 1302, 372, by decide, by decide, by decide, by decide, ⟨2111472, by decide⟩⟩
private theorem exists_1687 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1687 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨35, 77, 1540, by decide, by decide, by decide, by decide, ⟨592900, by decide⟩⟩
private theorem exists_1688 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1688 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨36, 1336, 280, by decide, by decide, by decide, by decide, ⟨1642784, by decide⟩⟩
private theorem exists_1689 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1689 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 1470, 183, by decide, by decide, by decide, by decide, ⟨1177488, by decide⟩⟩
private theorem exists_1690 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1690 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨20, 130, 1520, by decide, by decide, by decide, by decide, ⟨876800, by decide⟩⟩
private theorem exists_1691 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1691 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 23, 1656, by decide, by decide, by decide, by decide, ⟨174432, by decide⟩⟩
private theorem exists_1692 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1692 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 624, 1056, by decide, by decide, by decide, by decide, ⟨2872512, by decide⟩⟩
private theorem exists_1693 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1693 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 511, 1168, by decide, by decide, by decide, by decide, ⟨2602012, by decide⟩⟩
private theorem exists_1694 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1694 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 30, 1628, by decide, by decide, by decide, by decide, ⟨265008, by decide⟩⟩
private theorem exists_1695 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1695 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨21, 57, 1596, by decide, by decide, by decide, by decide, ⟨435708, by decide⟩⟩
private theorem exists_1696 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1696 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 8, 1672, by decide, by decide, by decide, by decide, ⟨92672, by decide⟩⟩
private theorem exists_1697 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1697 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨25, 15, 1632, by decide, by decide, by decide, by decide, ⟨244260, by decide⟩⟩
private theorem exists_1698 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1698 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 42, 1650, by decide, by decide, by decide, by decide, ⟨303246, by decide⟩⟩
private theorem exists_1699 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1699 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨66, 55, 1512, by decide, by decide, by decide, by decide, ⟨648384, by decide⟩⟩
private theorem exists_1700 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1700 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 1670, 10, by decide, by decide, by decide, by decide, ⟨98800, by decide⟩⟩
private theorem exists_1701 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1701 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 99, 1584, by decide, by decide, by decide, by decide, ⟨687852, by decide⟩⟩
private theorem exists_1702 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1702 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 59, 1633, by decide, by decide, by decide, by decide, ⟨422264, by decide⟩⟩
private theorem exists_1703 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1703 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨54, 435, 1160, by decide, by decide, by decide, by decide, ⟨2227200, by decide⟩⟩
private theorem exists_1704 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1704 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨24, 312, 1344, by decide, by decide, by decide, by decide, ⟨1836288, by decide⟩⟩
private theorem exists_1705 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1705 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨2, 1438, 263, by decide, by decide, by decide, by decide, ⟨1648552, by decide⟩⟩
private theorem exists_1706 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1706 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 204, 1496, by decide, by decide, by decide, by decide, ⟨1330488, by decide⟩⟩
private theorem exists_1707 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1707 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨39, 69, 1560, by decide, by decide, by decide, by decide, ⟨572364, by decide⟩⟩
private theorem exists_1708 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1708 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 112, 1568, by decide, by decide, by decide, by decide, ⟨774592, by decide⟩⟩
private theorem exists_1709 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1709 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 113, 1582, by decide, by decide, by decide, by decide, ⟨781508, by decide⟩⟩
private theorem exists_1710 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1710 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 1690, 10, by decide, by decide, by decide, by decide, ⟨81050, by decide⟩⟩
private theorem exists_1711 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1711 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 715, 990, by decide, by decide, by decide, by decide, ⟨3085500, by decide⟩⟩
private theorem exists_1712 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1712 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨16, 1648, 32, by decide, by decide, by decide, by decide, ⟨252928, by decide⟩⟩
private theorem exists_1713 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1713 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 306, 1377, by decide, by decide, by decide, by decide, ⟨1840131, by decide⟩⟩
private theorem exists_1714 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1714 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 6, 1680, by decide, by decide, by decide, by decide, ⟨134064, by decide⟩⟩
private theorem exists_1715 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1715 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨35, 161, 1484, by decide, by decide, by decide, by decide, ⟨1078588, by decide⟩⟩
private theorem exists_1716 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1716 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 852, 852, by decide, by decide, by decide, by decide, ⟨3164328, by decide⟩⟩
private theorem exists_1717 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1717 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 78, 1617, by decide, by decide, by decide, by decide, ⟨558063, by decide⟩⟩
private theorem exists_1718 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1718 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 302, 1408, by decide, by decide, by decide, by decide, ⟨1853728, by decide⟩⟩
private theorem exists_1719 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1719 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨21, 1635, 42, by decide, by decide, by decide, by decide, ⟨329364, by decide⟩⟩
private theorem exists_1720 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1720 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 84, 1600, by decide, by decide, by decide, by decide, ⟨606048, by decide⟩⟩
private theorem exists_1721 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1721 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨75, 375, 1196, by decide, by decide, by decide, by decide, ⟨2016900, by decide⟩⟩
private theorem exists_1722 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1722 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 10, 1700, by decide, by decide, by decide, by decide, ⟨92240, by decide⟩⟩
private theorem exists_1723 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1723 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨103, 206, 1311, by decide, by decide, by decide, by decide, ⟨1386277, by decide⟩⟩
private theorem exists_1724 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1724 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨68, 1564, 24, by decide, by decide, by decide, by decide, ⟨455872, by decide⟩⟩
private theorem exists_1725 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1725 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨19, 91, 1596, by decide, by decide, by decide, by decide, ⟨653828, by decide⟩⟩
private theorem exists_1726 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1726 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨46, 1588, 46, by decide, by decide, by decide, by decide, ⟨432308, by decide⟩⟩
private theorem exists_1727 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1727 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 1245, 464, by decide, by decide, by decide, by decide, ⟨2518548, by decide⟩⟩
private theorem exists_1728 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1728 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 1641, 69, by decide, by decide, by decide, by decide, ⟨497088, by decide⟩⟩
private theorem exists_1729 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1729 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 1456, 257, by decide, by decide, by decide, by decide, ⟨1631768, by decide⟩⟩
private theorem exists_1730 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1730 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨20, 10, 1680, by decide, by decide, by decide, by decide, ⟨195200, by decide⟩⟩
private theorem exists_1731 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1731 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨22, 1610, 77, by decide, by decide, by decide, by decide, ⟨558712, by decide⟩⟩
private theorem exists_1732 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1732 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨20, 428, 1264, by decide, by decide, by decide, by decide, ⟨2362304, by decide⟩⟩
private theorem exists_1733 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1733 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨40, 725, 928, by decide, by decide, by decide, by decide, ⟨2941760, by decide⟩⟩
private theorem exists_1734 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1734 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 1030, 682, by decide, by decide, by decide, by decide, ⟨3062554, by decide⟩⟩
private theorem exists_1735 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1735 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨12, 824, 887, by decide, by decide, by decide, by decide, ⟨3186628, by decide⟩⟩
private theorem exists_1736 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1736 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨23, 218, 1472, by decide, by decide, by decide, by decide, ⟨1410728, by decide⟩⟩
private theorem exists_1737 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1737 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 1461, 264, by decide, by decide, by decide, by decide, ⟨1681632, by decide⟩⟩
private theorem exists_1738 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1738 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 1725, 3, by decide, by decide, by decide, by decide, ⟨41220, by decide⟩⟩
private theorem exists_1739 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1739 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 701, 1008, by decide, by decide, by decide, by decide, ⟨3081396, by decide⟩⟩
private theorem exists_1740 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1740 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 20, 1700, by decide, by decide, by decide, by decide, ⟨174200, by decide⟩⟩
private theorem exists_1741 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1741 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨95, 715, 836, by decide, by decide, by decide, by decide, ⟨2654300, by decide⟩⟩
private theorem exists_1742 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1742 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨24, 920, 774, by decide, by decide, by decide, by decide, ⟨3106752, by decide⟩⟩
private theorem exists_1743 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1743 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 266, 1463, by decide, by decide, by decide, by decide, ⟨1697213, by decide⟩⟩
private theorem exists_1744 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1744 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨17, 1577, 133, by decide, by decide, by decide, by decide, ⟨920588, by decide⟩⟩
private theorem exists_1745 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1745 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨1, 7, 1736, by decide, by decide, by decide, by decide, ⟨53788, by decide⟩⟩
private theorem exists_1746 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1746 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 36, 1674, by decide, by decide, by decide, by decide, ⟨308772, by decide⟩⟩
private theorem exists_1747 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1747 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨31, 1561, 124, by decide, by decide, by decide, by decide, ⟨865892, by decide⟩⟩
private theorem exists_1748 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1748 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨69, 1219, 391, by decide, by decide, by decide, by decide, ⟨2109652, by decide⟩⟩
private theorem exists_1749 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1749 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨29, 38, 1653, by decide, by decide, by decide, by decide, ⟨376333, by decide⟩⟩
private theorem exists_1750 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1750 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 1250, 482, by decide, by decide, by decide, by decide, ⟨2626726, by decide⟩⟩

private theorem block_1601_1625 (n : ℕ) (hlo : 1601 ≤ n) (hhi : n ≤ 1625) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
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
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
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
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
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
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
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
private theorem block_1701_1725 (n : ℕ) (hlo : 1701 ≤ n) (hhi : n ≤ 1725) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  interval_cases n
  · exact exists_1701
  · exact exists_1702
  · exact exists_1703
  · exact exists_1704
  · exact exists_1705
  · exact exists_1706
  · exact exists_1707
  · exact exists_1708
  · exact exists_1709
  · exact exists_1710
  · exact exists_1711
  · exact exists_1712
  · exact exists_1713
  · exact exists_1714
  · exact exists_1715
  · exact exists_1716
  · exact exists_1717
  · exact exists_1718
  · exact exists_1719
  · exact exists_1720
  · exact exists_1721
  · exact exists_1722
  · exact exists_1723
  · exact exists_1724
  · exact exists_1725
private theorem block_1726_1750 (n : ℕ) (hlo : 1726 ≤ n) (hhi : n ≤ 1750) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  interval_cases n
  · exact exists_1726
  · exact exists_1727
  · exact exists_1728
  · exact exists_1729
  · exact exists_1730
  · exact exists_1731
  · exact exists_1732
  · exact exists_1733
  · exact exists_1734
  · exact exists_1735
  · exact exists_1736
  · exact exists_1737
  · exact exists_1738
  · exact exists_1739
  · exact exists_1740
  · exact exists_1741
  · exact exists_1742
  · exact exists_1743
  · exact exists_1744
  · exact exists_1745
  · exact exists_1746
  · exact exists_1747
  · exact exists_1748
  · exact exists_1749
  · exact exists_1750

private theorem of_range (n : ℕ) (hlo : 1601 ≤ n) (hN : n ≤ 1750) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  rcases Nat.lt_or_ge n 1626 with h1626 | h1626
  · exact block_1601_1625 n hlo (Nat.lt_succ_iff.mp h1626)
  rcases Nat.lt_or_ge n 1651 with h1651 | h1651
  · exact block_1626_1650 n h1626 (Nat.lt_succ_iff.mp h1651)
  rcases Nat.lt_or_ge n 1676 with h1676 | h1676
  · exact block_1651_1675 n h1651 (Nat.lt_succ_iff.mp h1676)
  rcases Nat.lt_or_ge n 1701 with h1701 | h1701
  · exact block_1676_1700 n h1676 (Nat.lt_succ_iff.mp h1701)
  rcases Nat.lt_or_ge n 1726 with h1726 | h1726
  · exact block_1701_1725 n h1701 (Nat.lt_succ_iff.mp h1726)
  exact block_1726_1750 n h1726 hN

def H1 : Prop := ∀ n : ℕ, 1600 < n → n ≤ 1750 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2)

def H2 : Prop := ∀ n : ℕ, 1750 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1601 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a343897_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1750
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a343897_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
