import OMAReductions.R_oeis_a255472_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a255472.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1650 (cases in [1501, 1650]). -/

namespace OMA.R_oeis_a255472_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a255472

private theorem exists_1501 :
    3 < 1501 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1501 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2971, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1502 :
    3 < 1502 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1502 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2999, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1503 :
    3 < 1503 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1503 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3001, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1504 :
    3 < 1504 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1504 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3001, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1505 :
    3 < 1505 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1505 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2999, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1506 :
    3 < 1506 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1506 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 3001, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1507 :
    3 < 1507 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1507 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 3001, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1508 :
    3 < 1508 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1508 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3011, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1509 :
    3 < 1509 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1509 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3011, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1510 :
    3 < 1510 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1510 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨67, 2953, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1511 :
    3 < 1511 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1511 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 3011, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1512 :
    3 < 1512 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1512 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3019, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1513 :
    3 < 1513 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1513 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3019, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1514 :
    3 < 1514 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1514 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3023, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1515 :
    3 < 1515 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1515 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3023, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1516 :
    3 < 1516 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1516 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 3019, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1517 :
    3 < 1517 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1517 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 3023, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1518 :
    3 < 1518 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1518 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 3023, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1519 :
    3 < 1519 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1519 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 3001, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1520 :
    3 < 1520 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1520 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 3023, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1521 :
    3 < 1521 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1521 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3037, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1522 :
    3 < 1522 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1522 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3037, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1523 :
    3 < 1523 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1523 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3041, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1524 :
    3 < 1524 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1524 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3041, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1525 :
    3 < 1525 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1525 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 3037, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1526 :
    3 < 1526 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1526 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 3041, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1527 :
    3 < 1527 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1527 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3049, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1528 :
    3 < 1528 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1528 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3049, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1529 :
    3 < 1529 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1529 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 3041, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1530 :
    3 < 1530 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1530 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 3049, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1531 :
    3 < 1531 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1531 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 3049, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1532 :
    3 < 1532 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1532 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 3061, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1533 :
    3 < 1533 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1533 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3061, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1534 :
    3 < 1534 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1534 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3061, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1535 :
    3 < 1535 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1535 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨47, 3023, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1536 :
    3 < 1536 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1536 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3067, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1537 :
    3 < 1537 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1537 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3067, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1538 :
    3 < 1538 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1538 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨53, 3023, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1539 :
    3 < 1539 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1539 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 3067, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1540 :
    3 < 1540 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1540 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 3067, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1541 :
    3 < 1541 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1541 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨41, 3041, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1542 :
    3 < 1542 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1542 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3079, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1543 :
    3 < 1543 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1543 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 3083, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1544 :
    3 < 1544 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1544 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3083, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1545 :
    3 < 1545 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1545 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3083, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1546 :
    3 < 1546 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1546 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 3079, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1547 :
    3 < 1547 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1547 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3089, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1548 :
    3 < 1548 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1548 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3089, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1549 :
    3 < 1549 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1549 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 3067, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1550 :
    3 < 1550 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1550 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 3089, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1551 :
    3 < 1551 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1551 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 3089, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1552 :
    3 < 1552 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1552 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 3067, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1553 :
    3 < 1553 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1553 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 3089, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1554 :
    3 < 1554 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1554 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨41, 3067, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1555 :
    3 < 1555 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1555 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 3079, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1556 :
    3 < 1556 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1556 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 3089, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1557 :
    3 < 1557 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1557 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3109, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1558 :
    3 < 1558 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1558 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3109, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1559 :
    3 < 1559 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1559 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨107, 3011, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1560 :
    3 < 1560 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1560 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 3109, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1561 :
    3 < 1561 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1561 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 3109, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1562 :
    3 < 1562 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1562 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3119, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1563 :
    3 < 1563 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1563 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3121, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1564 :
    3 < 1564 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1564 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3121, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1565 :
    3 < 1565 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1565 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 3119, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1566 :
    3 < 1566 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1566 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 3121, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1567 :
    3 < 1567 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1567 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 3121, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1568 :
    3 < 1568 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1568 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 3119, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1569 :
    3 < 1569 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1569 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 3121, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1570 :
    3 < 1570 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1570 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 3109, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1571 :
    3 < 1571 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1571 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3137, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1572 :
    3 < 1572 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1572 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3137, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1573 :
    3 < 1573 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1573 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 3109, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1574 :
    3 < 1574 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1574 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 3137, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1575 :
    3 < 1575 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1575 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 3137, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1576 :
    3 < 1576 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1576 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 3121, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1577 :
    3 < 1577 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1577 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 3137, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1578 :
    3 < 1578 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1578 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 3119, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1579 :
    3 < 1579 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1579 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 3121, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1580 :
    3 < 1580 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1580 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 3137, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1581 :
    3 < 1581 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1581 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨41, 3121, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1582 :
    3 < 1582 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1582 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨97, 3067, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1583 :
    3 < 1583 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1583 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 3163, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1584 :
    3 < 1584 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1584 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3163, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1585 :
    3 < 1585 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1585 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3163, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1586 :
    3 < 1586 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1586 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3167, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1587 :
    3 < 1587 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1587 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3169, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1588 :
    3 < 1588 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1588 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3169, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1589 :
    3 < 1589 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1589 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 3167, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1590 :
    3 < 1590 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1590 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 3169, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1591 :
    3 < 1591 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1591 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 3169, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1592 :
    3 < 1592 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1592 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 3181, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1593 :
    3 < 1593 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1593 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3181, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1594 :
    3 < 1594 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1594 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3181, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1595 :
    3 < 1595 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1595 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 3167, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1596 :
    3 < 1596 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1596 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3187, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1597 :
    3 < 1597 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1597 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3187, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1598 :
    3 < 1598 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1598 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3191, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1599 :
    3 < 1599 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1599 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3191, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1600 :
    3 < 1600 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1600 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 3187, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1601 :
    3 < 1601 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1601 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 3191, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1602 :
    3 < 1602 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1602 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 3191, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1603 :
    3 < 1603 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1603 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 3203, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1604 :
    3 < 1604 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1604 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3203, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1605 :
    3 < 1605 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1605 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3203, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1606 :
    3 < 1606 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1606 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 3181, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1607 :
    3 < 1607 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1607 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3209, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1608 :
    3 < 1608 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1608 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3209, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1609 :
    3 < 1609 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1609 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 3187, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1610 :
    3 < 1610 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1610 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 3209, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1611 :
    3 < 1611 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1611 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3217, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1612 :
    3 < 1612 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1612 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3217, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1613 :
    3 < 1613 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1613 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3221, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1614 :
    3 < 1614 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1614 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3221, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1615 :
    3 < 1615 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1615 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 3217, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1616 :
    3 < 1616 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1616 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 3221, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1617 :
    3 < 1617 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1617 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3229, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1618 :
    3 < 1618 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1618 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3229, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1619 :
    3 < 1619 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1619 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 3221, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1620 :
    3 < 1620 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1620 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 3229, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1621 :
    3 < 1621 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1621 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 3229, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1622 :
    3 < 1622 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1622 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 3221, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1623 :
    3 < 1623 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1623 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 3229, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1624 :
    3 < 1624 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1624 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 3217, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1625 :
    3 < 1625 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1625 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨41, 3209, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1626 :
    3 < 1626 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1626 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 3229, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1627 :
    3 < 1627 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1627 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 3251, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1628 :
    3 < 1628 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1628 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 3253, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1629 :
    3 < 1629 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1629 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3253, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1630 :
    3 < 1630 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1630 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3253, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1631 :
    3 < 1631 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1631 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3257, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1632 :
    3 < 1632 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1632 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3259, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1633 :
    3 < 1633 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1633 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3259, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1634 :
    3 < 1634 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1634 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 3257, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1635 :
    3 < 1635 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1635 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 3259, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1636 :
    3 < 1636 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1636 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 3259, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1637 :
    3 < 1637 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1637 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 3257, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1638 :
    3 < 1638 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1638 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 3271, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1639 :
    3 < 1639 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1639 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 3271, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1640 :
    3 < 1640 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1640 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 3257, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1641 :
    3 < 1641 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1641 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 3271, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1642 :
    3 < 1642 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1642 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 3271, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1643 :
    3 < 1643 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1643 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨83, 3203, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1644 :
    3 < 1644 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1644 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 3271, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1645 :
    3 < 1645 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1645 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 3259, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1646 :
    3 < 1646 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1646 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨41, 3251, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1647 :
    3 < 1647 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1647 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 3271, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1648 :
    3 < 1648 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1648 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 3259, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1649 :
    3 < 1649 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1649 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨41, 3257, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1650 :
    3 < 1650 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1650 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨41, 3259, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩

private theorem block_1501_1525 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1525) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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

def H1 : Prop := ∀ n : ℕ, 1500 < n → n ≤ 1650 → 3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q)

def H2 : Prop := ∀ n : ℕ, 1650 < n → 3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1501 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a255472_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1650
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a255472_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
