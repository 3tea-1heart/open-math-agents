import OMAReductions.R_oeis_a303934_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a303934.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1650 (cases in [1501, 1650]). -/

namespace OMA.R_oeis_a303934_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1501 (_h1 : 1 < 1501) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1501 = p + 2 ^ k + 5 ^ m :=
  ⟨2999, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1502 (_h1 : 1 < 1502) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1502 = p + 2 ^ k + 5 ^ m :=
  ⟨3001, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1503 (_h1 : 1 < 1503) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1503 = p + 2 ^ k + 5 ^ m :=
  ⟨3001, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1504 (_h1 : 1 < 1504) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1504 = p + 2 ^ k + 5 ^ m :=
  ⟨2879, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1505 (_h1 : 1 < 1505) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1505 = p + 2 ^ k + 5 ^ m :=
  ⟨2753, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_1506 (_h1 : 1 < 1506) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1506 = p + 2 ^ k + 5 ^ m :=
  ⟨2999, 3, 1, by norm_num, (by rw [show (2 : ℕ) ^ 3 + 5 ^ 1 = 13 by norm_num]; exact (by norm_num : Nat.Prime 13).squarefree), by norm_num⟩
private theorem exists_1507 (_h1 : 1 < 1507) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1507 = p + 2 ^ k + 5 ^ m :=
  ⟨3011, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1508 (_h1 : 1 < 1508) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1508 = p + 2 ^ k + 5 ^ m :=
  ⟨3011, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1509 (_h1 : 1 < 1509) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1509 = p + 2 ^ k + 5 ^ m :=
  ⟨3001, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1510 (_h1 : 1 < 1510) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1510 = p + 2 ^ k + 5 ^ m :=
  ⟨971, 11, 0, by norm_num, (by rw [show (2 : ℕ) ^ 11 + 5 ^ 0 = 2049 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 683).squarefree⟩), by norm_num⟩
private theorem exists_1511 (_h1 : 1 < 1511) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1511 = p + 2 ^ k + 5 ^ m :=
  ⟨3019, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1512 (_h1 : 1 < 1512) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1512 = p + 2 ^ k + 5 ^ m :=
  ⟨3019, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1513 (_h1 : 1 < 1513) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1513 = p + 2 ^ k + 5 ^ m :=
  ⟨3023, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1514 (_h1 : 1 < 1514) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1514 = p + 2 ^ k + 5 ^ m :=
  ⟨3023, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1515 (_h1 : 1 < 1515) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1515 = p + 2 ^ k + 5 ^ m :=
  ⟨3023, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_1516 (_h1 : 1 < 1516) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1516 = p + 2 ^ k + 5 ^ m :=
  ⟨2999, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1517 (_h1 : 1 < 1517) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1517 = p + 2 ^ k + 5 ^ m :=
  ⟨3001, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1518 (_h1 : 1 < 1518) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1518 = p + 2 ^ k + 5 ^ m :=
  ⟨3019, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1519 (_h1 : 1 < 1519) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1519 = p + 2 ^ k + 5 ^ m :=
  ⟨2909, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1520 (_h1 : 1 < 1520) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1520 = p + 2 ^ k + 5 ^ m :=
  ⟨3037, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1521 (_h1 : 1 < 1521) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1521 = p + 2 ^ k + 5 ^ m :=
  ⟨3037, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1522 (_h1 : 1 < 1522) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1522 = p + 2 ^ k + 5 ^ m :=
  ⟨3041, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1523 (_h1 : 1 < 1523) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1523 = p + 2 ^ k + 5 ^ m :=
  ⟨3041, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1524 (_h1 : 1 < 1524) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1524 = p + 2 ^ k + 5 ^ m :=
  ⟨2791, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_1525 (_h1 : 1 < 1525) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1525 = p + 2 ^ k + 5 ^ m :=
  ⟨3037, 3, 1, by norm_num, (by rw [show (2 : ℕ) ^ 3 + 5 ^ 1 = 13 by norm_num]; exact (by norm_num : Nat.Prime 13).squarefree), by norm_num⟩
private theorem exists_1526 (_h1 : 1 < 1526) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1526 = p + 2 ^ k + 5 ^ m :=
  ⟨3049, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1527 (_h1 : 1 < 1527) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1527 = p + 2 ^ k + 5 ^ m :=
  ⟨3049, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1528 (_h1 : 1 < 1528) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1528 = p + 2 ^ k + 5 ^ m :=
  ⟨3023, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1529 (_h1 : 1 < 1529) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1529 = p + 2 ^ k + 5 ^ m :=
  ⟨3041, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1530 (_h1 : 1 < 1530) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1530 = p + 2 ^ k + 5 ^ m :=
  ⟨2803, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_1531 (_h1 : 1 < 1531) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1531 = p + 2 ^ k + 5 ^ m :=
  ⟨1013, 11, 0, by norm_num, (by rw [show (2 : ℕ) ^ 11 + 5 ^ 0 = 2049 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 683).squarefree⟩), by norm_num⟩
private theorem exists_1532 (_h1 : 1 < 1532) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1532 = p + 2 ^ k + 5 ^ m :=
  ⟨3061, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1533 (_h1 : 1 < 1533) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1533 = p + 2 ^ k + 5 ^ m :=
  ⟨3061, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1534 (_h1 : 1 < 1534) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1534 = p + 2 ^ k + 5 ^ m :=
  ⟨2939, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1535 (_h1 : 1 < 1535) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1535 = p + 2 ^ k + 5 ^ m :=
  ⟨3067, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1536 (_h1 : 1 < 1536) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1536 = p + 2 ^ k + 5 ^ m :=
  ⟨3067, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1537 (_h1 : 1 < 1537) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1537 = p + 2 ^ k + 5 ^ m :=
  ⟨3041, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1538 (_h1 : 1 < 1538) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1538 = p + 2 ^ k + 5 ^ m :=
  ⟨3011, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1539 (_h1 : 1 < 1539) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1539 = p + 2 ^ k + 5 ^ m :=
  ⟨3061, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1540 (_h1 : 1 < 1540) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1540 = p + 2 ^ k + 5 ^ m :=
  ⟨1031, 11, 0, by norm_num, (by rw [show (2 : ℕ) ^ 11 + 5 ^ 0 = 2049 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 683).squarefree⟩), by norm_num⟩
private theorem exists_1541 (_h1 : 1 < 1541) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1541 = p + 2 ^ k + 5 ^ m :=
  ⟨3079, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1542 (_h1 : 1 < 1542) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1542 = p + 2 ^ k + 5 ^ m :=
  ⟨3079, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1543 (_h1 : 1 < 1543) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1543 = p + 2 ^ k + 5 ^ m :=
  ⟨3083, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1544 (_h1 : 1 < 1544) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1544 = p + 2 ^ k + 5 ^ m :=
  ⟨3083, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1545 (_h1 : 1 < 1545) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1545 = p + 2 ^ k + 5 ^ m :=
  ⟨2833, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_1546 (_h1 : 1 < 1546) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1546 = p + 2 ^ k + 5 ^ m :=
  ⟨3089, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1547 (_h1 : 1 < 1547) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1547 = p + 2 ^ k + 5 ^ m :=
  ⟨3089, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1548 (_h1 : 1 < 1548) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1548 = p + 2 ^ k + 5 ^ m :=
  ⟨3079, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1549 (_h1 : 1 < 1549) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1549 = p + 2 ^ k + 5 ^ m :=
  ⟨2969, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1550 (_h1 : 1 < 1550) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1550 = p + 2 ^ k + 5 ^ m :=
  ⟨3083, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1551 (_h1 : 1 < 1551) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1551 = p + 2 ^ k + 5 ^ m :=
  ⟨3037, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1552 (_h1 : 1 < 1552) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1552 = p + 2 ^ k + 5 ^ m :=
  ⟨3083, 4, 1, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 1 = 21 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 7).squarefree⟩), by norm_num⟩
private theorem exists_1553 (_h1 : 1 < 1553) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1553 = p + 2 ^ k + 5 ^ m :=
  ⟨3089, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1554 (_h1 : 1 < 1554) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1554 = p + 2 ^ k + 5 ^ m :=
  ⟨2851, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_1555 (_h1 : 1 < 1555) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1555 = p + 2 ^ k + 5 ^ m :=
  ⟨1061, 11, 0, by norm_num, (by rw [show (2 : ℕ) ^ 11 + 5 ^ 0 = 2049 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 683).squarefree⟩), by norm_num⟩
private theorem exists_1556 (_h1 : 1 < 1556) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1556 = p + 2 ^ k + 5 ^ m :=
  ⟨3109, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1557 (_h1 : 1 < 1557) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1557 = p + 2 ^ k + 5 ^ m :=
  ⟨3109, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1558 (_h1 : 1 < 1558) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1558 = p + 2 ^ k + 5 ^ m :=
  ⟨3083, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1559 (_h1 : 1 < 1559) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1559 = p + 2 ^ k + 5 ^ m :=
  ⟨2861, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_1560 (_h1 : 1 < 1560) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1560 = p + 2 ^ k + 5 ^ m :=
  ⟨3083, 5, 1, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 1 = 37 by norm_num]; exact (by norm_num : Nat.Prime 37).squarefree), by norm_num⟩
private theorem exists_1561 (_h1 : 1 < 1561) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1561 = p + 2 ^ k + 5 ^ m :=
  ⟨3119, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1562 (_h1 : 1 < 1562) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1562 = p + 2 ^ k + 5 ^ m :=
  ⟨3121, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1563 (_h1 : 1 < 1563) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1563 = p + 2 ^ k + 5 ^ m :=
  ⟨3121, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1564 (_h1 : 1 < 1564) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1564 = p + 2 ^ k + 5 ^ m :=
  ⟨2999, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1565 (_h1 : 1 < 1565) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1565 = p + 2 ^ k + 5 ^ m :=
  ⟨3001, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1566 (_h1 : 1 < 1566) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1566 = p + 2 ^ k + 5 ^ m :=
  ⟨3067, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1567 (_h1 : 1 < 1567) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1567 = p + 2 ^ k + 5 ^ m :=
  ⟨3121, 3, 1, by norm_num, (by rw [show (2 : ℕ) ^ 3 + 5 ^ 1 = 13 by norm_num]; exact (by norm_num : Nat.Prime 13).squarefree), by norm_num⟩
private theorem exists_1568 (_h1 : 1 < 1568) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1568 = p + 2 ^ k + 5 ^ m :=
  ⟨3119, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1569 (_h1 : 1 < 1569) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1569 = p + 2 ^ k + 5 ^ m :=
  ⟨3121, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1570 (_h1 : 1 < 1570) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1570 = p + 2 ^ k + 5 ^ m :=
  ⟨3137, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1571 (_h1 : 1 < 1571) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1571 = p + 2 ^ k + 5 ^ m :=
  ⟨3137, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1572 (_h1 : 1 < 1572) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1572 = p + 2 ^ k + 5 ^ m :=
  ⟨3079, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1573 (_h1 : 1 < 1573) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1573 = p + 2 ^ k + 5 ^ m :=
  ⟨1097, 11, 0, by norm_num, (by rw [show (2 : ℕ) ^ 11 + 5 ^ 0 = 2049 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 683).squarefree⟩), by norm_num⟩
private theorem exists_1574 (_h1 : 1 < 1574) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1574 = p + 2 ^ k + 5 ^ m :=
  ⟨3083, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1575 (_h1 : 1 < 1575) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1575 = p + 2 ^ k + 5 ^ m :=
  ⟨3137, 3, 1, by norm_num, (by rw [show (2 : ℕ) ^ 3 + 5 ^ 1 = 13 by norm_num]; exact (by norm_num : Nat.Prime 13).squarefree), by norm_num⟩
private theorem exists_1576 (_h1 : 1 < 1576) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1576 = p + 2 ^ k + 5 ^ m :=
  ⟨3119, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1577 (_h1 : 1 < 1577) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1577 = p + 2 ^ k + 5 ^ m :=
  ⟨3137, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1578 (_h1 : 1 < 1578) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1578 = p + 2 ^ k + 5 ^ m :=
  ⟨3119, 5, 1, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 1 = 37 by norm_num]; exact (by norm_num : Nat.Prime 37).squarefree), by norm_num⟩
private theorem exists_1579 (_h1 : 1 < 1579) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1579 = p + 2 ^ k + 5 ^ m :=
  ⟨1109, 11, 0, by norm_num, (by rw [show (2 : ℕ) ^ 11 + 5 ^ 0 = 2049 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 683).squarefree⟩), by norm_num⟩
private theorem exists_1580 (_h1 : 1 < 1580) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1580 = p + 2 ^ k + 5 ^ m :=
  ⟨2903, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_1581 (_h1 : 1 < 1581) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1581 = p + 2 ^ k + 5 ^ m :=
  ⟨1109, 11, 1, by norm_num, (by rw [show (2 : ℕ) ^ 11 + 5 ^ 1 = 2053 by norm_num]; exact (by norm_num : Nat.Prime 2053).squarefree), by norm_num⟩
private theorem exists_1582 (_h1 : 1 < 1582) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1582 = p + 2 ^ k + 5 ^ m :=
  ⟨2647, 9, 1, by norm_num, (by rw [show (2 : ℕ) ^ 9 + 5 ^ 1 = 517 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩), by norm_num⟩
private theorem exists_1583 (_h1 : 1 < 1583) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1583 = p + 2 ^ k + 5 ^ m :=
  ⟨3163, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1584 (_h1 : 1 < 1584) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1584 = p + 2 ^ k + 5 ^ m :=
  ⟨3163, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1585 (_h1 : 1 < 1585) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1585 = p + 2 ^ k + 5 ^ m :=
  ⟨3167, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1586 (_h1 : 1 < 1586) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1586 = p + 2 ^ k + 5 ^ m :=
  ⟨3169, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1587 (_h1 : 1 < 1587) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1587 = p + 2 ^ k + 5 ^ m :=
  ⟨3169, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1588 (_h1 : 1 < 1588) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1588 = p + 2 ^ k + 5 ^ m :=
  ⟨3169, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_1589 (_h1 : 1 < 1589) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1589 = p + 2 ^ k + 5 ^ m :=
  ⟨3049, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1590 (_h1 : 1 < 1590) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1590 = p + 2 ^ k + 5 ^ m :=
  ⟨3163, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1591 (_h1 : 1 < 1591) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1591 = p + 2 ^ k + 5 ^ m :=
  ⟨3169, 3, 1, by norm_num, (by rw [show (2 : ℕ) ^ 3 + 5 ^ 1 = 13 by norm_num]; exact (by norm_num : Nat.Prime 13).squarefree), by norm_num⟩
private theorem exists_1592 (_h1 : 1 < 1592) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1592 = p + 2 ^ k + 5 ^ m :=
  ⟨3181, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1593 (_h1 : 1 < 1593) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1593 = p + 2 ^ k + 5 ^ m :=
  ⟨3181, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1594 (_h1 : 1 < 1594) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1594 = p + 2 ^ k + 5 ^ m :=
  ⟨3181, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_1595 (_h1 : 1 < 1595) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1595 = p + 2 ^ k + 5 ^ m :=
  ⟨3187, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1596 (_h1 : 1 < 1596) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1596 = p + 2 ^ k + 5 ^ m :=
  ⟨3187, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1597 (_h1 : 1 < 1597) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1597 = p + 2 ^ k + 5 ^ m :=
  ⟨3191, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1598 (_h1 : 1 < 1598) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1598 = p + 2 ^ k + 5 ^ m :=
  ⟨3191, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1599 (_h1 : 1 < 1599) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1599 = p + 2 ^ k + 5 ^ m :=
  ⟨3181, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1600 (_h1 : 1 < 1600) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1600 = p + 2 ^ k + 5 ^ m :=
  ⟨3167, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1601 (_h1 : 1 < 1601) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1601 = p + 2 ^ k + 5 ^ m :=
  ⟨3169, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1602 (_h1 : 1 < 1602) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1602 = p + 2 ^ k + 5 ^ m :=
  ⟨3187, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1603 (_h1 : 1 < 1603) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1603 = p + 2 ^ k + 5 ^ m :=
  ⟨3203, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1604 (_h1 : 1 < 1604) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1604 = p + 2 ^ k + 5 ^ m :=
  ⟨3203, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1605 (_h1 : 1 < 1605) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1605 = p + 2 ^ k + 5 ^ m :=
  ⟨2953, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_1606 (_h1 : 1 < 1606) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1606 = p + 2 ^ k + 5 ^ m :=
  ⟨3209, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1607 (_h1 : 1 < 1607) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1607 = p + 2 ^ k + 5 ^ m :=
  ⟨3209, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1608 (_h1 : 1 < 1608) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1608 = p + 2 ^ k + 5 ^ m :=
  ⟨3209, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_1609 (_h1 : 1 < 1609) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1609 = p + 2 ^ k + 5 ^ m :=
  ⟨3089, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1610 (_h1 : 1 < 1610) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1610 = p + 2 ^ k + 5 ^ m :=
  ⟨3217, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1611 (_h1 : 1 < 1611) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1611 = p + 2 ^ k + 5 ^ m :=
  ⟨3217, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1612 (_h1 : 1 < 1612) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1612 = p + 2 ^ k + 5 ^ m :=
  ⟨3221, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1613 (_h1 : 1 < 1613) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1613 = p + 2 ^ k + 5 ^ m :=
  ⟨3221, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1614 (_h1 : 1 < 1614) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1614 = p + 2 ^ k + 5 ^ m :=
  ⟨3163, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1615 (_h1 : 1 < 1615) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1615 = p + 2 ^ k + 5 ^ m :=
  ⟨1181, 11, 0, by norm_num, (by rw [show (2 : ℕ) ^ 11 + 5 ^ 0 = 2049 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 683).squarefree⟩), by norm_num⟩
private theorem exists_1616 (_h1 : 1 < 1616) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1616 = p + 2 ^ k + 5 ^ m :=
  ⟨3229, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1617 (_h1 : 1 < 1617) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1617 = p + 2 ^ k + 5 ^ m :=
  ⟨3229, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1618 (_h1 : 1 < 1618) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1618 = p + 2 ^ k + 5 ^ m :=
  ⟨3203, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1619 (_h1 : 1 < 1619) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1619 = p + 2 ^ k + 5 ^ m :=
  ⟨3221, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1620 (_h1 : 1 < 1620) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1620 = p + 2 ^ k + 5 ^ m :=
  ⟨3203, 5, 1, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 1 = 37 by norm_num]; exact (by norm_num : Nat.Prime 37).squarefree), by norm_num⟩
private theorem exists_1621 (_h1 : 1 < 1621) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1621 = p + 2 ^ k + 5 ^ m :=
  ⟨3209, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1622 (_h1 : 1 < 1622) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1622 = p + 2 ^ k + 5 ^ m :=
  ⟨3203, 4, 2, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 2 = 41 by norm_num]; exact (by norm_num : Nat.Prime 41).squarefree), by norm_num⟩
private theorem exists_1623 (_h1 : 1 < 1623) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1623 = p + 2 ^ k + 5 ^ m :=
  ⟨3229, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1624 (_h1 : 1 < 1624) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1624 = p + 2 ^ k + 5 ^ m :=
  ⟨3119, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1625 (_h1 : 1 < 1625) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1625 = p + 2 ^ k + 5 ^ m :=
  ⟨3217, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1626 (_h1 : 1 < 1626) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1626 = p + 2 ^ k + 5 ^ m :=
  ⟨3187, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1627 (_h1 : 1 < 1627) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1627 = p + 2 ^ k + 5 ^ m :=
  ⟨3251, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1628 (_h1 : 1 < 1628) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1628 = p + 2 ^ k + 5 ^ m :=
  ⟨3253, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1629 (_h1 : 1 < 1629) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1629 = p + 2 ^ k + 5 ^ m :=
  ⟨3253, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1630 (_h1 : 1 < 1630) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1630 = p + 2 ^ k + 5 ^ m :=
  ⟨3257, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1631 (_h1 : 1 < 1631) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1631 = p + 2 ^ k + 5 ^ m :=
  ⟨3259, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1632 (_h1 : 1 < 1632) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1632 = p + 2 ^ k + 5 ^ m :=
  ⟨3259, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1633 (_h1 : 1 < 1633) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1633 = p + 2 ^ k + 5 ^ m :=
  ⟨3137, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1634 (_h1 : 1 < 1634) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1634 = p + 2 ^ k + 5 ^ m :=
  ⟨3251, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1635 (_h1 : 1 < 1635) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1635 = p + 2 ^ k + 5 ^ m :=
  ⟨3253, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1636 (_h1 : 1 < 1636) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1636 = p + 2 ^ k + 5 ^ m :=
  ⟨1223, 11, 0, by norm_num, (by rw [show (2 : ℕ) ^ 11 + 5 ^ 0 = 2049 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 683).squarefree⟩), by norm_num⟩
private theorem exists_1637 (_h1 : 1 < 1637) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1637 = p + 2 ^ k + 5 ^ m :=
  ⟨3271, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1638 (_h1 : 1 < 1638) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1638 = p + 2 ^ k + 5 ^ m :=
  ⟨3271, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1639 (_h1 : 1 < 1639) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1639 = p + 2 ^ k + 5 ^ m :=
  ⟨1229, 11, 0, by norm_num, (by rw [show (2 : ℕ) ^ 11 + 5 ^ 0 = 2049 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 683).squarefree⟩), by norm_num⟩
private theorem exists_1640 (_h1 : 1 < 1640) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1640 = p + 2 ^ k + 5 ^ m :=
  ⟨3023, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_1641 (_h1 : 1 < 1641) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1641 = p + 2 ^ k + 5 ^ m :=
  ⟨3217, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1642 (_h1 : 1 < 1642) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1642 = p + 2 ^ k + 5 ^ m :=
  ⟨3251, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1643 (_h1 : 1 < 1643) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1643 = p + 2 ^ k + 5 ^ m :=
  ⟨3253, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1644 (_h1 : 1 < 1644) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1644 = p + 2 ^ k + 5 ^ m :=
  ⟨3271, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1645 (_h1 : 1 < 1645) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1645 = p + 2 ^ k + 5 ^ m :=
  ⟨3257, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1646 (_h1 : 1 < 1646) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1646 = p + 2 ^ k + 5 ^ m :=
  ⟨3259, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1647 (_h1 : 1 < 1647) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1647 = p + 2 ^ k + 5 ^ m :=
  ⟨3229, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1648 (_h1 : 1 < 1648) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1648 = p + 2 ^ k + 5 ^ m :=
  ⟨3167, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1649 (_h1 : 1 < 1649) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1649 = p + 2 ^ k + 5 ^ m :=
  ⟨3169, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1650 (_h1 : 1 < 1650) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1650 = p + 2 ^ k + 5 ^ m :=
  ⟨3167, 7, 1, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 1 = 133 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩), by norm_num⟩

private theorem block_1501_1525 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1525) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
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
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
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
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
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
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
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
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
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
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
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
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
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

def H1 : Prop := ∀ n : ℕ, 1500 < n → n ≤ 1650 → 1 < n → ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m

def H2 : Prop := ∀ n : ℕ, 1650 < n → 1 < n → ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1501 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a303934_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1650
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a303934_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
