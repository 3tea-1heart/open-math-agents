import OMAReductions.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275001.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1650 (cases in [1501, 1650]). -/

namespace OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1501 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1501 :=
  ⟨5, by norm_num, ![3, 5, 7, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1502 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1502 :=
  ⟨5, by norm_num, ![2, 2, 2, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1503 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1503 :=
  ⟨4, by norm_num, ![2, 3, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1504 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1504 :=
  ⟨5, by norm_num, ![2, 3, 11, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1505 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1505 :=
  ⟨6, by norm_num, ![2, 3, 5, 7, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1506 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1506 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1507 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1507 :=
  ⟨5, by norm_num, ![2, 2, 3, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1508 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1508 :=
  ⟨4, by norm_num, ![3, 3, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1509 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1509 :=
  ⟨5, by norm_num, ![3, 3, 11, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1510 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1510 :=
  ⟨6, by norm_num, ![3, 3, 5, 7, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1511 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1511 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1512 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1512 :=
  ⟨5, by norm_num, ![2, 3, 3, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1513 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1513 :=
  ⟨6, by norm_num, ![2, 3, 3, 11, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1514 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1514 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 7, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1515 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1515 :=
  ⟨3, by norm_num, ![5, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1516 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1516 :=
  ⟨4, by norm_num, ![5, 11, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1517 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1517 :=
  ⟨5, by norm_num, ![3, 3, 3, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1518 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1518 :=
  ⟨6, by norm_num, ![3, 3, 3, 11, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1519 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1519 :=
  ⟨4, by norm_num, ![2, 5, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1520 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1520 :=
  ⟨5, by norm_num, ![2, 5, 11, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1521 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1521 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1522 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1522 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 11, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1523 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1523 :=
  ⟨5, by norm_num, ![2, 2, 5, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1524 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1524 :=
  ⟨4, by norm_num, ![3, 5, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1525 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1525 :=
  ⟨5, by norm_num, ![3, 5, 11, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1526 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1526 :=
  ⟨6, by norm_num, ![3, 3, 3, 3, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1527 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1527 :=
  ⟨6, by norm_num, ![2, 2, 2, 5, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1528 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1528 :=
  ⟨5, by norm_num, ![2, 3, 5, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1529 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1529 :=
  ⟨6, by norm_num, ![2, 3, 5, 11, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1530 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1530 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 3, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1531 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1531 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 5, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1532 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1532 :=
  ⟨6, by norm_num, ![2, 2, 3, 5, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1533 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1533 :=
  ⟨5, by norm_num, ![3, 3, 5, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1534 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1534 :=
  ⟨6, by norm_num, ![3, 3, 5, 11, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1535 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1535 :=
  ⟨7, by norm_num, ![3, 3, 3, 3, 3, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1536 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1536 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 5, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1537 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1537 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1538 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1538 :=
  ⟨2, by norm_num, ![13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1539 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1539 :=
  ⟨3, by norm_num, ![7, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1540 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1540 :=
  ⟨4, by norm_num, ![5, 5, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1541 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1541 :=
  ⟨5, by norm_num, ![5, 5, 11, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1542 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1542 :=
  ⟨3, by norm_num, ![2, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1543 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1543 :=
  ⟨4, by norm_num, ![2, 7, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1544 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1544 :=
  ⟨5, by norm_num, ![2, 5, 5, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1545 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1545 :=
  ⟨6, by norm_num, ![2, 5, 5, 11, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1546 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1546 :=
  ⟨4, by norm_num, ![2, 2, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1547 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1547 :=
  ⟨3, by norm_num, ![3, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1548 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1548 :=
  ⟨4, by norm_num, ![3, 7, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1549 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1549 :=
  ⟨5, by norm_num, ![3, 5, 5, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1550 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1550 :=
  ⟨5, by norm_num, ![2, 2, 2, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1551 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1551 :=
  ⟨4, by norm_num, ![2, 3, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1552 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1552 :=
  ⟨5, by norm_num, ![2, 3, 7, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1553 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1553 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1554 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1554 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1555 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1555 :=
  ⟨5, by norm_num, ![2, 2, 3, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1556 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1556 :=
  ⟨4, by norm_num, ![3, 3, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1557 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1557 :=
  ⟨5, by norm_num, ![3, 3, 7, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1558 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1558 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1559 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1559 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1560 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1560 :=
  ⟨5, by norm_num, ![2, 3, 3, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1561 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1561 :=
  ⟨6, by norm_num, ![2, 3, 3, 7, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1562 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1562 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 5, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1563 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1563 :=
  ⟨3, by norm_num, ![5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1564 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1564 :=
  ⟨4, by norm_num, ![5, 7, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1565 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1565 :=
  ⟨5, by norm_num, ![3, 3, 3, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1566 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1566 :=
  ⟨6, by norm_num, ![3, 3, 3, 7, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1567 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1567 :=
  ⟨4, by norm_num, ![2, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1568 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1568 :=
  ⟨5, by norm_num, ![2, 5, 7, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1569 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1569 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1570 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1570 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 7, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1571 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1571 :=
  ⟨5, by norm_num, ![2, 2, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1572 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1572 :=
  ⟨4, by norm_num, ![3, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1573 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1573 :=
  ⟨5, by norm_num, ![3, 5, 7, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1574 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1574 :=
  ⟨6, by norm_num, ![3, 3, 3, 3, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1575 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1575 :=
  ⟨6, by norm_num, ![2, 2, 2, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1576 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1576 :=
  ⟨5, by norm_num, ![2, 3, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1577 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1577 :=
  ⟨6, by norm_num, ![2, 3, 5, 7, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1578 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1578 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 3, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1579 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1579 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1580 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1580 :=
  ⟨6, by norm_num, ![2, 2, 3, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1581 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1581 :=
  ⟨5, by norm_num, ![3, 3, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1582 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1582 :=
  ⟨6, by norm_num, ![3, 3, 5, 7, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1583 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1583 :=
  ⟨7, by norm_num, ![3, 3, 3, 3, 3, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1584 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1584 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1585 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1585 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1586 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1586 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 7, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1587 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1587 :=
  ⟨3, by norm_num, ![7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1588 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1588 :=
  ⟨4, by norm_num, ![5, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1589 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1589 :=
  ⟨5, by norm_num, ![5, 5, 7, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1590 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1590 :=
  ⟨6, by norm_num, ![3, 3, 3, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1591 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1591 :=
  ⟨4, by norm_num, ![2, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1592 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1592 :=
  ⟨5, by norm_num, ![2, 5, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1593 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1593 :=
  ⟨6, by norm_num, ![2, 5, 5, 7, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1594 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1594 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1595 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1595 :=
  ⟨5, by norm_num, ![2, 2, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1596 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1596 :=
  ⟨4, by norm_num, ![3, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1597 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1597 :=
  ⟨5, by norm_num, ![3, 5, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1598 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1598 :=
  ⟨6, by norm_num, ![3, 5, 5, 7, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1599 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1599 :=
  ⟨6, by norm_num, ![2, 2, 2, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1600 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1600 :=
  ⟨5, by norm_num, ![2, 3, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1601 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1601 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1602 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1602 :=
  ⟨7, by norm_num, ![2, 3, 5, 5, 7, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1603 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1603 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1604 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1604 :=
  ⟨6, by norm_num, ![2, 2, 3, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1605 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1605 :=
  ⟨5, by norm_num, ![3, 3, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1606 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1606 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1607 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1607 :=
  ⟨7, by norm_num, ![3, 3, 5, 5, 7, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1608 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1608 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1609 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1609 :=
  ⟨6, by norm_num, ![2, 3, 3, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1610 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1610 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1611 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1611 :=
  ⟨3, by norm_num, ![11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1612 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1612 :=
  ⟨4, by norm_num, ![5, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1613 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1613 :=
  ⟨5, by norm_num, ![5, 5, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1614 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1614 :=
  ⟨6, by norm_num, ![3, 3, 3, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1615 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1615 :=
  ⟨4, by norm_num, ![2, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1616 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1616 :=
  ⟨5, by norm_num, ![2, 5, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1617 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1617 :=
  ⟨6, by norm_num, ![2, 5, 5, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1618 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1618 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1619 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1619 :=
  ⟨5, by norm_num, ![2, 2, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1620 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1620 :=
  ⟨4, by norm_num, ![3, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1621 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1621 :=
  ⟨5, by norm_num, ![3, 5, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1622 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1622 :=
  ⟨6, by norm_num, ![3, 5, 5, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1623 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1623 :=
  ⟨6, by norm_num, ![2, 2, 2, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1624 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1624 :=
  ⟨5, by norm_num, ![2, 3, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1625 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1625 :=
  ⟨6, by norm_num, ![2, 3, 5, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1626 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1626 :=
  ⟨7, by norm_num, ![2, 3, 5, 5, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1627 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1627 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1628 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1628 :=
  ⟨6, by norm_num, ![2, 2, 3, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1629 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1629 :=
  ⟨5, by norm_num, ![3, 3, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1630 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1630 :=
  ⟨6, by norm_num, ![3, 3, 5, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1631 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1631 :=
  ⟨7, by norm_num, ![3, 3, 5, 5, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1632 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1632 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1633 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1633 :=
  ⟨6, by norm_num, ![2, 3, 3, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1634 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1634 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1635 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1635 :=
  ⟨8, by norm_num, ![2, 3, 3, 5, 5, 5, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1636 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1636 :=
  ⟨4, by norm_num, ![5, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1637 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1637 :=
  ⟨5, by norm_num, ![5, 5, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1638 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1638 :=
  ⟨6, by norm_num, ![3, 3, 3, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1639 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1639 :=
  ⟨7, by norm_num, ![3, 3, 3, 5, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1640 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1640 :=
  ⟨5, by norm_num, ![2, 5, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1641 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1641 :=
  ⟨6, by norm_num, ![2, 5, 5, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1642 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1642 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1643 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1643 :=
  ⟨8, by norm_num, ![2, 3, 3, 3, 5, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1644 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1644 :=
  ⟨6, by norm_num, ![2, 2, 5, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1645 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1645 :=
  ⟨5, by norm_num, ![3, 5, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1646 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1646 :=
  ⟨6, by norm_num, ![3, 5, 5, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1647 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1647 :=
  ⟨7, by norm_num, ![3, 3, 3, 3, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1648 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1648 :=
  ⟨7, by norm_num, ![2, 2, 2, 5, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1649 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1649 :=
  ⟨6, by norm_num, ![2, 3, 5, 11, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1650 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1650 :=
  ⟨7, by norm_num, ![2, 3, 5, 5, 7, 13, 37], by decide, by simp [Fin.sum_univ_succ]⟩

private theorem block_1501_1525 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1525) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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

def H1 : Prop := ∀ n : ℕ, 1500 < n → n ≤ 1650 → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 1650 < n → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1501 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1650
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
