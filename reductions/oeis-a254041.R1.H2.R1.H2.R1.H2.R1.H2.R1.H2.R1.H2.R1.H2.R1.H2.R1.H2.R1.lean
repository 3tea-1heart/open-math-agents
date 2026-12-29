import OMAReductions.R_oeis_a254041_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a254041.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1650 (cases in [1501, 1650]). -/

namespace OMA.R_oeis_a254041_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a254041

private theorem exists_1501 (h4 : 4 < 1501) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1501 :=
  ⟨151, 2851, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1502 (h4 : 4 < 1502) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1502 :=
  ⟨41, 2963, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1503 (h4 : 4 < 1503) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1503 :=
  ⟨37, 2969, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1504 (h4 : 4 < 1504) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1504 :=
  ⟨151, 2857, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1505 (h4 : 4 < 1505) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1505 :=
  ⟨41, 2969, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1506 (h4 : 4 < 1506) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1506 :=
  ⟨43, 2969, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1507 (h4 : 4 < 1507) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1507 :=
  ⟨157, 2857, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1508 (h4 : 4 < 1508) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1508 :=
  ⟨47, 2969, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1509 (h4 : 4 < 1509) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1509 :=
  ⟨61, 2957, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1510 (h4 : 4 < 1510) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1510 :=
  ⟨163, 2857, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1511 (h4 : 4 < 1511) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1511 :=
  ⟨53, 2969, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1512 (h4 : 4 < 1512) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1512 :=
  ⟨61, 2963, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1513 (h4 : 4 < 1513) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1513 :=
  ⟨223, 2803, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1514 (h4 : 4 < 1514) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1514 :=
  ⟨59, 2969, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1515 (h4 : 4 < 1515) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1515 :=
  ⟨61, 2969, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1516 (h4 : 4 < 1516) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1516 :=
  ⟨229, 2803, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1517 (h4 : 4 < 1517) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1517 :=
  ⟨131, 2903, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1518 (h4 : 4 < 1518) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1518 :=
  ⟨67, 2969, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1519 (h4 : 4 < 1519) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1519 :=
  ⟨331, 2707, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1520 (h4 : 4 < 1520) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1520 :=
  ⟨83, 2957, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1521 (h4 : 4 < 1521) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1521 :=
  ⟨73, 2969, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1522 (h4 : 4 < 1522) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1522 :=
  ⟨193, 2851, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1523 (h4 : 4 < 1523) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1523 :=
  ⟨83, 2963, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1524 (h4 : 4 < 1524) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1524 :=
  ⟨79, 2969, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1525 (h4 : 4 < 1525) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1525 :=
  ⟨193, 2857, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1526 (h4 : 4 < 1526) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1526 :=
  ⟨83, 2969, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1527 (h4 : 4 < 1527) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1527 :=
  ⟨97, 2957, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1528 (h4 : 4 < 1528) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1528 :=
  ⟨199, 2857, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1529 (h4 : 4 < 1529) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1529 :=
  ⟨89, 2969, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1530 (h4 : 4 < 1530) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1530 :=
  ⟨97, 2963, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1531 (h4 : 4 < 1531) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1531 :=
  ⟨271, 2791, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1532 (h4 : 4 < 1532) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1532 :=
  ⟨101, 2963, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1533 (h4 : 4 < 1533) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1533 :=
  ⟨5, 3061, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1534 (h4 : 4 < 1534) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1534 :=
  ⟨7, 3061, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1535 (h4 : 4 < 1535) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1535 :=
  ⟨101, 2969, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1536 (h4 : 4 < 1536) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1536 :=
  ⟨5, 3067, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1537 (h4 : 4 < 1537) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1537 :=
  ⟨7, 3067, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1538 (h4 : 4 < 1538) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1538 :=
  ⟨107, 2969, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1539 (h4 : 4 < 1539) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1539 :=
  ⟨11, 3067, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1540 (h4 : 4 < 1540) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1540 :=
  ⟨13, 3067, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1541 (h4 : 4 < 1541) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1541 :=
  ⟨113, 2969, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1542 (h4 : 4 < 1542) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1542 :=
  ⟨17, 3067, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1543 (h4 : 4 < 1543) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1543 :=
  ⟨19, 3067, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1544 (h4 : 4 < 1544) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1544 :=
  ⟨5, 3083, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1545 (h4 : 4 < 1545) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1545 :=
  ⟨7, 3083, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1546 (h4 : 4 < 1546) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1546 :=
  ⟨31, 3061, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1547 (h4 : 4 < 1547) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1547 :=
  ⟨5, 3089, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1548 (h4 : 4 < 1548) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1548 :=
  ⟨7, 3089, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1549 (h4 : 4 < 1549) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1549 :=
  ⟨31, 3067, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1550 (h4 : 4 < 1550) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1550 :=
  ⟨11, 3089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1551 (h4 : 4 < 1551) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1551 :=
  ⟨13, 3089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1552 (h4 : 4 < 1552) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1552 :=
  ⟨37, 3067, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1553 (h4 : 4 < 1553) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1553 :=
  ⟨17, 3089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1554 (h4 : 4 < 1554) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1554 :=
  ⟨19, 3089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1555 (h4 : 4 < 1555) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1555 :=
  ⟨43, 3067, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1556 (h4 : 4 < 1556) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1556 :=
  ⟨23, 3089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1557 (h4 : 4 < 1557) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1557 :=
  ⟨31, 3083, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1558 (h4 : 4 < 1558) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1558 :=
  ⟨313, 2803, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1559 (h4 : 4 < 1559) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1559 :=
  ⟨29, 3089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1560 (h4 : 4 < 1560) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1560 :=
  ⟨31, 3089, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1561 (h4 : 4 < 1561) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1561 :=
  ⟨61, 3061, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1562 (h4 : 4 < 1562) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1562 :=
  ⟨41, 3083, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1563 (h4 : 4 < 1563) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1563 :=
  ⟨37, 3089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1564 (h4 : 4 < 1564) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1564 :=
  ⟨61, 3067, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1565 (h4 : 4 < 1565) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1565 :=
  ⟨41, 3089, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1566 (h4 : 4 < 1566) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1566 :=
  ⟨43, 3089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1567 (h4 : 4 < 1567) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1567 :=
  ⟨67, 3067, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1568 (h4 : 4 < 1568) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1568 :=
  ⟨47, 3089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1569 (h4 : 4 < 1569) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1569 :=
  ⟨229, 2909, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1570 (h4 : 4 < 1570) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1570 :=
  ⟨73, 3067, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1571 (h4 : 4 < 1571) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1571 :=
  ⟨53, 3089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1572 (h4 : 4 < 1572) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1572 :=
  ⟨61, 3083, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1573 (h4 : 4 < 1573) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1573 :=
  ⟨79, 3067, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1574 (h4 : 4 < 1574) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1574 :=
  ⟨59, 3089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1575 (h4 : 4 < 1575) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1575 :=
  ⟨61, 3089, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1576 (h4 : 4 < 1576) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1576 :=
  ⟨433, 2719, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1577 (h4 : 4 < 1577) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1577 :=
  ⟨191, 2963, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1578 (h4 : 4 < 1578) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1578 :=
  ⟨67, 3089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1579 (h4 : 4 < 1579) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1579 :=
  ⟨97, 3061, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1580 (h4 : 4 < 1580) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1580 :=
  ⟨191, 2969, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1581 (h4 : 4 < 1581) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1581 :=
  ⟨73, 3089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1582 (h4 : 4 < 1582) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1582 :=
  ⟨97, 3067, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1583 (h4 : 4 < 1583) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1583 :=
  ⟨83, 3083, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1584 (h4 : 4 < 1584) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1584 :=
  ⟨5, 3163, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1585 (h4 : 4 < 1585) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1585 :=
  ⟨7, 3163, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1586 (h4 : 4 < 1586) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1586 :=
  ⟨83, 3089, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1587 (h4 : 4 < 1587) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1587 :=
  ⟨5, 3169, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1588 (h4 : 4 < 1588) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1588 :=
  ⟨7, 3169, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1589 (h4 : 4 < 1589) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1589 :=
  ⟨89, 3089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1590 (h4 : 4 < 1590) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1590 :=
  ⟨11, 3169, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1591 (h4 : 4 < 1591) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1591 :=
  ⟨13, 3169, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1592 (h4 : 4 < 1592) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1592 :=
  ⟨101, 3083, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1593 (h4 : 4 < 1593) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1593 :=
  ⟨5, 3181, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1594 (h4 : 4 < 1594) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1594 :=
  ⟨7, 3181, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1595 (h4 : 4 < 1595) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1595 :=
  ⟨101, 3089, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1596 (h4 : 4 < 1596) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1596 :=
  ⟨5, 3187, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1597 (h4 : 4 < 1597) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1597 :=
  ⟨7, 3187, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1598 (h4 : 4 < 1598) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1598 :=
  ⟨107, 3089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1599 (h4 : 4 < 1599) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1599 :=
  ⟨11, 3187, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1600 (h4 : 4 < 1600) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1600 :=
  ⟨13, 3187, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1601 (h4 : 4 < 1601) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1601 :=
  ⟨113, 3089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1602 (h4 : 4 < 1602) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1602 :=
  ⟨17, 3187, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1603 (h4 : 4 < 1603) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1603 :=
  ⟨19, 3187, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1604 (h4 : 4 < 1604) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1604 :=
  ⟨5, 3203, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1605 (h4 : 4 < 1605) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1605 :=
  ⟨7, 3203, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1606 (h4 : 4 < 1606) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1606 :=
  ⟨31, 3181, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1607 (h4 : 4 < 1607) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1607 :=
  ⟨5, 3209, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1608 (h4 : 4 < 1608) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1608 :=
  ⟨7, 3209, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1609 (h4 : 4 < 1609) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1609 :=
  ⟨31, 3187, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1610 (h4 : 4 < 1610) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1610 :=
  ⟨11, 3209, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1611 (h4 : 4 < 1611) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1611 :=
  ⟨13, 3209, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1612 (h4 : 4 < 1612) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1612 :=
  ⟨37, 3187, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1613 (h4 : 4 < 1613) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1613 :=
  ⟨17, 3209, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1614 (h4 : 4 < 1614) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1614 :=
  ⟨19, 3209, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1615 (h4 : 4 < 1615) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1615 :=
  ⟨43, 3187, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1616 (h4 : 4 < 1616) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1616 :=
  ⟨23, 3209, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1617 (h4 : 4 < 1617) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1617 :=
  ⟨31, 3203, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1618 (h4 : 4 < 1618) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1618 :=
  ⟨67, 3169, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1619 (h4 : 4 < 1619) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1619 :=
  ⟨29, 3209, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1620 (h4 : 4 < 1620) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1620 :=
  ⟨31, 3209, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1621 (h4 : 4 < 1621) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1621 :=
  ⟨61, 3181, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1622 (h4 : 4 < 1622) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1622 :=
  ⟨41, 3203, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1623 (h4 : 4 < 1623) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1623 :=
  ⟨37, 3209, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1624 (h4 : 4 < 1624) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1624 :=
  ⟨61, 3187, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1625 (h4 : 4 < 1625) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1625 :=
  ⟨41, 3209, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1626 (h4 : 4 < 1626) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1626 :=
  ⟨43, 3209, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1627 (h4 : 4 < 1627) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1627 :=
  ⟨67, 3187, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1628 (h4 : 4 < 1628) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1628 :=
  ⟨5, 3251, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1629 (h4 : 4 < 1629) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1629 :=
  ⟨5, 3253, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1630 (h4 : 4 < 1630) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1630 :=
  ⟨7, 3253, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1631 (h4 : 4 < 1631) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1631 :=
  ⟨5, 3257, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1632 (h4 : 4 < 1632) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1632 :=
  ⟨5, 3259, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1633 (h4 : 4 < 1633) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1633 :=
  ⟨7, 3259, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1634 (h4 : 4 < 1634) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1634 :=
  ⟨11, 3257, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1635 (h4 : 4 < 1635) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1635 :=
  ⟨11, 3259, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1636 (h4 : 4 < 1636) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1636 :=
  ⟨13, 3259, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1637 (h4 : 4 < 1637) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1637 :=
  ⟨17, 3257, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1638 (h4 : 4 < 1638) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1638 :=
  ⟨17, 3259, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1639 (h4 : 4 < 1639) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1639 :=
  ⟨19, 3259, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1640 (h4 : 4 < 1640) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1640 :=
  ⟨23, 3257, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1641 (h4 : 4 < 1641) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1641 :=
  ⟨23, 3259, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1642 (h4 : 4 < 1642) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1642 :=
  ⟨31, 3253, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1643 (h4 : 4 < 1643) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1643 :=
  ⟨29, 3257, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1644 (h4 : 4 < 1644) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1644 :=
  ⟨29, 3259, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1645 (h4 : 4 < 1645) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1645 :=
  ⟨31, 3259, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1646 (h4 : 4 < 1646) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1646 :=
  ⟨41, 3251, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1647 (h4 : 4 < 1647) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1647 :=
  ⟨37, 3257, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1648 (h4 : 4 < 1648) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1648 :=
  ⟨37, 3259, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1649 (h4 : 4 < 1649) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1649 :=
  ⟨41, 3257, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1650 (h4 : 4 < 1650) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1650 :=
  ⟨41, 3259, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩

private theorem block_1501_1525 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1525) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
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
private theorem block_1526_1550 (n : ℕ) (hlo : 1526 ≤ n) (hhi : n ≤ 1550) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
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
private theorem block_1551_1575 (n : ℕ) (hlo : 1551 ≤ n) (hhi : n ≤ 1575) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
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
private theorem block_1576_1600 (n : ℕ) (hlo : 1576 ≤ n) (hhi : n ≤ 1600) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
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
private theorem block_1601_1625 (n : ℕ) (hlo : 1601 ≤ n) (hhi : n ≤ 1625) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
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
private theorem block_1626_1650 (n : ℕ) (hlo : 1626 ≤ n) (hhi : n ≤ 1650) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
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

private theorem of_range (n : ℕ) (hlo : 1501 ≤ n) (hN : n ≤ 1650) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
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

def H1 : Prop := ∀ n : ℕ, 1500 < n → n ≤ 1650 → 4 < n → ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n

def H2 : Prop := ∀ n : ℕ, 1650 < n → 4 < n → ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1501 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a254041_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1650
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a254041_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
