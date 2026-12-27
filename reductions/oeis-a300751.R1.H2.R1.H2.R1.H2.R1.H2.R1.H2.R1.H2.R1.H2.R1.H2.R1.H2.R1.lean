import OMAReductions.R_oeis_a300751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a300751.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1600 (cases in [1451, 1600]). -/

namespace OMA.R_oeis_a300751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1451 (_hpos : 0 < 1451) :
    ∃ x y z w : ℕ, 1451 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 21, 29, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1452 (_hpos : 0 < 1452) :
    ∃ x y z w : ℕ, 1452 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 2, 38, by decide, by decide, ⟨4, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1453 (_hpos : 0 < 1453) :
    ∃ x y z w : ℕ, 1453 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 0, 38, by decide, by decide, ⟨3, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1454 (_hpos : 0 < 1454) :
    ∃ x y z w : ℕ, 1454 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 15, 35, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1455 (_hpos : 0 < 1455) :
    ∃ x y z w : ℕ, 1455 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 1, 19, 33, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1456 (_hpos : 0 < 1456) :
    ∃ x y z w : ℕ, 1456 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 0, 12, 36, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_1457 (_hpos : 0 < 1457) :
    ∃ x y z w : ℕ, 1457 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 38, 3, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1458 (_hpos : 0 < 1458) :
    ∃ x y z w : ℕ, 1458 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 5, 37, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1459 (_hpos : 0 < 1459) :
    ∃ x y z w : ℕ, 1459 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 33, 9, 17, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1460 (_hpos : 0 < 1460) :
    ∃ x y z w : ℕ, 1460 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 32, 20, 6, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1461 (_hpos : 0 < 1461) :
    ∃ x y z w : ℕ, 1461 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 0, 1, 38, by decide, by decide, ⟨3, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_1462 (_hpos : 0 < 1462) :
    ∃ x y z w : ℕ, 1462 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 28, 26, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_1463 (_hpos : 0 < 1463) :
    ∃ x y z w : ℕ, 1463 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 3, 37, 9, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1464 (_hpos : 0 < 1464) :
    ∃ x y z w : ℕ, 1464 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 38, 4, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1465 (_hpos : 0 < 1465) :
    ∃ x y z w : ℕ, 1465 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 1, 4, 38, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1466 (_hpos : 0 < 1466) :
    ∃ x y z w : ℕ, 1466 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 5, 36, 12, by decide, by decide, ⟨14, by decide⟩, Or.inr (Or.inr ⟨6, by decide⟩)⟩
private theorem exists_1467 (_hpos : 0 < 1467) :
    ∃ x y z w : ℕ, 1467 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 27, 27, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1468 (_hpos : 0 < 1468) :
    ∃ x y z w : ℕ, 1468 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 25, 1, 29, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨5, by decide⟩)⟩
private theorem exists_1469 (_hpos : 0 < 1469) :
    ∃ x y z w : ℕ, 1469 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 5, 38, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1470 (_hpos : 0 < 1470) :
    ∃ x y z w : ℕ, 1470 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 17, 34, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1471 (_hpos : 0 < 1471) :
    ∃ x y z w : ℕ, 1471 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 10, 1, 37, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_1472 (_hpos : 0 < 1472) :
    ∃ x y z w : ℕ, 1472 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 4, 36, 12, by decide, by decide, ⟨14, by decide⟩, Or.inr (Or.inl ⟨2, by decide⟩)⟩
private theorem exists_1473 (_hpos : 0 < 1473) :
    ∃ x y z w : ℕ, 1473 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 38, 5, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1474 (_hpos : 0 < 1474) :
    ∃ x y z w : ℕ, 1474 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 32, 21, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1475 (_hpos : 0 < 1475) :
    ∃ x y z w : ℕ, 1475 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 32, 9, 19, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_1476 (_hpos : 0 < 1476) :
    ∃ x y z w : ℕ, 1476 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 0, 28, 26, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_1477 (_hpos : 0 < 1477) :
    ∃ x y z w : ℕ, 1477 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 0, 24, 30, by decide, by decide, ⟨11, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_1478 (_hpos : 0 < 1478) :
    ∃ x y z w : ℕ, 1478 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 23, 25, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1479 (_hpos : 0 < 1479) :
    ∃ x y z w : ℕ, 1479 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 33, 19, 5, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1480 (_hpos : 0 < 1480) :
    ∃ x y z w : ℕ, 1480 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 30, 2, 24, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1481 (_hpos : 0 < 1481) :
    ∃ x y z w : ℕ, 1481 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 24, 29, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1482 (_hpos : 0 < 1482) :
    ∃ x y z w : ℕ, 1482 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 0, 16, 35, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_1483 (_hpos : 0 < 1483) :
    ∃ x y z w : ℕ, 1483 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 23, 15, 27, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1484 (_hpos : 0 < 1484) :
    ∃ x y z w : ℕ, 1484 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 6, 38, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1485 (_hpos : 0 < 1485) :
    ∃ x y z w : ℕ, 1485 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 6, 1, 38, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1486 (_hpos : 0 < 1486) :
    ∃ x y z w : ℕ, 1486 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 5, 4, 38, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
private theorem exists_1487 (_hpos : 0 < 1487) :
    ∃ x y z w : ℕ, 1487 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 6, 9, 37, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_1488 (_hpos : 0 < 1488) :
    ∃ x y z w : ℕ, 1488 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 20, 8, 32, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1489 (_hpos : 0 < 1489) :
    ∃ x y z w : ℕ, 1489 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 33, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1490 (_hpos : 0 < 1490) :
    ∃ x y z w : ℕ, 1490 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 5, 36, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1491 (_hpos : 0 < 1491) :
    ∃ x y z w : ℕ, 1491 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 29, 19, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1492 (_hpos : 0 < 1492) :
    ∃ x y z w : ℕ, 1492 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 32, 18, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1493 (_hpos : 0 < 1493) :
    ∃ x y z w : ℕ, 1493 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 20, 33, 2, by decide, by decide, ⟨15, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1494 (_hpos : 0 < 1494) :
    ∃ x y z w : ℕ, 1494 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 23, 31, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1495 (_hpos : 0 < 1495) :
    ∃ x y z w : ℕ, 1495 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 18, 9, 33, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_1496 (_hpos : 0 < 1496) :
    ∃ x y z w : ℕ, 1496 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 38, 6, 4, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1497 (_hpos : 0 < 1497) :
    ∃ x y z w : ℕ, 1497 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 38, 7, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1498 (_hpos : 0 < 1498) :
    ∃ x y z w : ℕ, 1498 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 20, 33, 3, by decide, by decide, ⟨15, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1499 (_hpos : 0 < 1499) :
    ∃ x y z w : ℕ, 1499 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 11, 37, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1500 (_hpos : 0 < 1500) :
    ∃ x y z w : ℕ, 1500 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 14, 20, 30, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1501 (_hpos : 0 < 1501) :
    ∃ x y z w : ℕ, 1501 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 14, 25, 26, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1502 (_hpos : 0 < 1502) :
    ∃ x y z w : ℕ, 1502 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 3, 38, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1503 (_hpos : 0 < 1503) :
    ∃ x y z w : ℕ, 1503 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 6, 25, 29, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inr ⟨5, by decide⟩)⟩
private theorem exists_1504 (_hpos : 0 < 1504) :
    ∃ x y z w : ℕ, 1504 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 28, 12, 24, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1505 (_hpos : 0 < 1505) :
    ∃ x y z w : ℕ, 1505 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 20, 33, 4, by decide, by decide, ⟨15, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1506 (_hpos : 0 < 1506) :
    ∃ x y z w : ℕ, 1506 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 20, 4, 33, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
private theorem exists_1507 (_hpos : 0 < 1507) :
    ∃ x y z w : ℕ, 1507 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 11, 9, 36, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_1508 (_hpos : 0 < 1508) :
    ∃ x y z w : ℕ, 1508 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨7, 9, 3, 37, by decide, by decide, ⟨7, by decide⟩, Or.inr (Or.inl ⟨3, by decide⟩)⟩
private theorem exists_1509 (_hpos : 0 < 1509) :
    ∃ x y z w : ℕ, 1509 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 14, 32, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1510 (_hpos : 0 < 1510) :
    ∃ x y z w : ℕ, 1510 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 21, 30, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1511 (_hpos : 0 < 1511) :
    ∃ x y z w : ℕ, 1511 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 9, 14, 35, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inl ⟨3, by decide⟩)⟩
private theorem exists_1512 (_hpos : 0 < 1512) :
    ∃ x y z w : ℕ, 1512 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 38, 8, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1513 (_hpos : 0 < 1513) :
    ∃ x y z w : ℕ, 1513 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 0, 37, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1514 (_hpos : 0 < 1514) :
    ∃ x y z w : ℕ, 1514 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 20, 33, 5, by decide, by decide, ⟨15, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1515 (_hpos : 0 < 1515) :
    ∃ x y z w : ℕ, 1515 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 12, 37, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_1516 (_hpos : 0 < 1516) :
    ∃ x y z w : ℕ, 1516 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 38, 6, 6, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1517 (_hpos : 0 < 1517) :
    ∃ x y z w : ℕ, 1517 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 8, 38, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1518 (_hpos : 0 < 1518) :
    ∃ x y z w : ℕ, 1518 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 5, 36, 14, by decide, by decide, ⟨14, by decide⟩, Or.inr (Or.inr ⟨6, by decide⟩)⟩
private theorem exists_1519 (_hpos : 0 < 1519) :
    ∃ x y z w : ℕ, 1519 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 11, 13, 35, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1520 (_hpos : 0 < 1520) :
    ∃ x y z w : ℕ, 1520 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨8, 12, 4, 36, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨4, by decide⟩⟩
private theorem exists_1521 (_hpos : 0 < 1521) :
    ∃ x y z w : ℕ, 1521 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 10, 14, 35, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1522 (_hpos : 0 < 1522) :
    ∃ x y z w : ℕ, 1522 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 27, 28, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1523 (_hpos : 0 < 1523) :
    ∃ x y z w : ℕ, 1523 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 0, 39, 1, by decide, by decide, ⟨14, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_1524 (_hpos : 0 < 1524) :
    ∃ x y z w : ℕ, 1524 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 32, 20, 10, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1525 (_hpos : 0 < 1525) :
    ∃ x y z w : ℕ, 1525 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 15, 36, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1526 (_hpos : 0 < 1526) :
    ∃ x y z w : ℕ, 1526 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 25, 30, 1, by decide, by decide, ⟨15, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1527 (_hpos : 0 < 1527) :
    ∃ x y z w : ℕ, 1527 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 9, 38, by decide, by decide, ⟨7, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_1528 (_hpos : 0 < 1528) :
    ∃ x y z w : ℕ, 1528 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 28, 22, 16, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1529 (_hpos : 0 < 1529) :
    ∃ x y z w : ℕ, 1529 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 2, 39, by decide, by decide, ⟨4, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1530 (_hpos : 0 < 1530) :
    ∃ x y z w : ℕ, 1530 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 0, 39, by decide, by decide, ⟨3, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1531 (_hpos : 0 < 1531) :
    ∃ x y z w : ℕ, 1531 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 33, 9, 19, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1532 (_hpos : 0 < 1532) :
    ∃ x y z w : ℕ, 1532 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 33, 21, by decide, by decide, ⟨13, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_1533 (_hpos : 0 < 1533) :
    ∃ x y z w : ℕ, 1533 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 5, 38, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1534 (_hpos : 0 < 1534) :
    ∃ x y z w : ℕ, 1534 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 25, 30, 3, by decide, by decide, ⟨15, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1535 (_hpos : 0 < 1535) :
    ∃ x y z w : ℕ, 1535 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 3, 1, 39, by decide, by decide, ⟨4, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1536 (_hpos : 0 < 1536) :
    ∃ x y z w : ℕ, 1536 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨16, 16, 0, 32, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inl ⟨4, by decide⟩)⟩
private theorem exists_1537 (_hpos : 0 < 1537) :
    ∃ x y z w : ℕ, 1537 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 15, 36, 4, by decide, by decide, ⟨15, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1538 (_hpos : 0 < 1538) :
    ∃ x y z w : ℕ, 1538 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 20, 33, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1539 (_hpos : 0 < 1539) :
    ∃ x y z w : ℕ, 1539 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 17, 35, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1540 (_hpos : 0 < 1540) :
    ∃ x y z w : ℕ, 1540 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 24, 30, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1541 (_hpos : 0 < 1541) :
    ∃ x y z w : ℕ, 1541 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 25, 30, 4, by decide, by decide, ⟨15, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1542 (_hpos : 0 < 1542) :
    ∃ x y z w : ℕ, 1542 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 2, 37, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1543 (_hpos : 0 < 1543) :
    ∃ x y z w : ℕ, 1543 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨11, 11, 25, 26, by decide, by decide, ⟨13, by decide⟩, Or.inr (Or.inr ⟨5, by decide⟩)⟩
private theorem exists_1544 (_hpos : 0 < 1544) :
    ∃ x y z w : ℕ, 1544 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 38, 6, 8, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1545 (_hpos : 0 < 1545) :
    ∃ x y z w : ℕ, 1545 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 32, 20, 11, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1546 (_hpos : 0 < 1546) :
    ∃ x y z w : ℕ, 1546 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 5, 39, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1547 (_hpos : 0 < 1547) :
    ∃ x y z w : ℕ, 1547 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 27, 23, 17, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1548 (_hpos : 0 < 1548) :
    ∃ x y z w : ℕ, 1548 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 38, 10, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1549 (_hpos : 0 < 1549) :
    ∃ x y z w : ℕ, 1549 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 16, 35, 8, by decide, by decide, ⟨15, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1550 (_hpos : 0 < 1550) :
    ∃ x y z w : ℕ, 1550 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 2, 39, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1551 (_hpos : 0 < 1551) :
    ∃ x y z w : ℕ, 1551 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 3, 37, 13, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1552 (_hpos : 0 < 1552) :
    ∃ x y z w : ℕ, 1552 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨8, 32, 8, 20, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨4, by decide⟩⟩
private theorem exists_1553 (_hpos : 0 < 1553) :
    ∃ x y z w : ℕ, 1553 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 2, 35, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1554 (_hpos : 0 < 1554) :
    ∃ x y z w : ℕ, 1554 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 23, 20, 25, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1555 (_hpos : 0 < 1555) :
    ∃ x y z w : ℕ, 1555 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 32, 9, 21, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_1556 (_hpos : 0 < 1556) :
    ∃ x y z w : ℕ, 1556 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 34, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1557 (_hpos : 0 < 1557) :
    ∃ x y z w : ℕ, 1557 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 23, 32, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1558 (_hpos : 0 < 1558) :
    ∃ x y z w : ℕ, 1558 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 0, 39, 6, by decide, by decide, ⟨14, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_1559 (_hpos : 0 < 1559) :
    ∃ x y z w : ℕ, 1559 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 3, 5, 39, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1560 (_hpos : 0 < 1560) :
    ∃ x y z w : ℕ, 1560 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 22, 26, 20, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1561 (_hpos : 0 < 1561) :
    ∃ x y z w : ℕ, 1561 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 6, 39, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1562 (_hpos : 0 < 1562) :
    ∃ x y z w : ℕ, 1562 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 32, 23, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1563 (_hpos : 0 < 1563) :
    ∃ x y z w : ℕ, 1563 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 35, 17, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1564 (_hpos : 0 < 1564) :
    ∃ x y z w : ℕ, 1564 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 4, 10, 38, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1565 (_hpos : 0 < 1565) :
    ∃ x y z w : ℕ, 1565 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 38, 11, 0, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1566 (_hpos : 0 < 1566) :
    ∃ x y z w : ℕ, 1566 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 22, 11, 31, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1567 (_hpos : 0 < 1567) :
    ∃ x y z w : ℕ, 1567 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 1, 6, 39, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_1568 (_hpos : 0 < 1568) :
    ∃ x y z w : ℕ, 1568 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 32, 20, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1569 (_hpos : 0 < 1569) :
    ∃ x y z w : ℕ, 1569 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 38, 11, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1570 (_hpos : 0 < 1570) :
    ∃ x y z w : ℕ, 1570 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 15, 36, 7, by decide, by decide, ⟨15, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1571 (_hpos : 0 < 1571) :
    ∃ x y z w : ℕ, 1571 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 21, 31, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1572 (_hpos : 0 < 1572) :
    ∃ x y z w : ℕ, 1572 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 8, 38, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1573 (_hpos : 0 < 1573) :
    ∃ x y z w : ℕ, 1573 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 20, 4, 34, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
private theorem exists_1574 (_hpos : 0 < 1574) :
    ∃ x y z w : ℕ, 1574 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 11, 38, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1575 (_hpos : 0 < 1575) :
    ∃ x y z w : ℕ, 1575 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 33, 22, by decide, by decide, ⟨13, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_1576 (_hpos : 0 < 1576) :
    ∃ x y z w : ℕ, 1576 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨10, 30, 0, 24, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inr ⟨0, by decide⟩)⟩
private theorem exists_1577 (_hpos : 0 < 1577) :
    ∃ x y z w : ℕ, 1577 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 27, 8, 28, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1578 (_hpos : 0 < 1578) :
    ∃ x y z w : ℕ, 1578 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 32, 5, 23, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1579 (_hpos : 0 < 1579) :
    ∃ x y z w : ℕ, 1579 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 27, 29, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1580 (_hpos : 0 < 1580) :
    ∃ x y z w : ℕ, 1580 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 30, 2, 26, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1581 (_hpos : 0 < 1581) :
    ∃ x y z w : ℕ, 1581 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 29, 26, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1582 (_hpos : 0 < 1582) :
    ∃ x y z w : ℕ, 1582 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 23, 27, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1583 (_hpos : 0 < 1583) :
    ∃ x y z w : ℕ, 1583 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 21, 7, 33, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1584 (_hpos : 0 < 1584) :
    ∃ x y z w : ℕ, 1584 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 0, 28, 28, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_1585 (_hpos : 0 < 1585) :
    ∃ x y z w : ℕ, 1585 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 15, 36, 8, by decide, by decide, ⟨15, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1586 (_hpos : 0 < 1586) :
    ∃ x y z w : ℕ, 1586 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 0, 39, 8, by decide, by decide, ⟨14, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_1587 (_hpos : 0 < 1587) :
    ∃ x y z w : ℕ, 1587 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨7, 39, 4, 1, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
private theorem exists_1588 (_hpos : 0 < 1588) :
    ∃ x y z w : ℕ, 1588 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 0, 38, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1589 (_hpos : 0 < 1589) :
    ∃ x y z w : ℕ, 1589 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 17, 34, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1590 (_hpos : 0 < 1590) :
    ∃ x y z w : ℕ, 1590 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 38, 11, 5, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1591 (_hpos : 0 < 1591) :
    ∃ x y z w : ℕ, 1591 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 1, 19, 35, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1592 (_hpos : 0 < 1592) :
    ∃ x y z w : ℕ, 1592 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 38, 12, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1593 (_hpos : 0 < 1593) :
    ∃ x y z w : ℕ, 1593 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 32, 20, 13, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1594 (_hpos : 0 < 1594) :
    ∃ x y z w : ℕ, 1594 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 8, 39, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1595 (_hpos : 0 < 1595) :
    ∃ x y z w : ℕ, 1595 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 23, 15, 29, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1596 (_hpos : 0 < 1596) :
    ∃ x y z w : ℕ, 1596 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 4, 26, 30, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1597 (_hpos : 0 < 1597) :
    ∃ x y z w : ℕ, 1597 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 16, 6, 36, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨4, by decide⟩)⟩
private theorem exists_1598 (_hpos : 0 < 1598) :
    ∃ x y z w : ℕ, 1598 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 15, 37, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1599 (_hpos : 0 < 1599) :
    ∃ x y z w : ℕ, 1599 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 23, 25, 21, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1600 (_hpos : 0 < 1600) :
    ∃ x y z w : ℕ, 1600 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨20, 20, 4, 28, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩

private theorem block_1451_1475 (n : ℕ) (hlo : 1451 ≤ n) (hhi : n ≤ 1475) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_1451 h0
  · exact exists_1452 h0
  · exact exists_1453 h0
  · exact exists_1454 h0
  · exact exists_1455 h0
  · exact exists_1456 h0
  · exact exists_1457 h0
  · exact exists_1458 h0
  · exact exists_1459 h0
  · exact exists_1460 h0
  · exact exists_1461 h0
  · exact exists_1462 h0
  · exact exists_1463 h0
  · exact exists_1464 h0
  · exact exists_1465 h0
  · exact exists_1466 h0
  · exact exists_1467 h0
  · exact exists_1468 h0
  · exact exists_1469 h0
  · exact exists_1470 h0
  · exact exists_1471 h0
  · exact exists_1472 h0
  · exact exists_1473 h0
  · exact exists_1474 h0
  · exact exists_1475 h0
private theorem block_1476_1500 (n : ℕ) (hlo : 1476 ≤ n) (hhi : n ≤ 1500) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_1476 h0
  · exact exists_1477 h0
  · exact exists_1478 h0
  · exact exists_1479 h0
  · exact exists_1480 h0
  · exact exists_1481 h0
  · exact exists_1482 h0
  · exact exists_1483 h0
  · exact exists_1484 h0
  · exact exists_1485 h0
  · exact exists_1486 h0
  · exact exists_1487 h0
  · exact exists_1488 h0
  · exact exists_1489 h0
  · exact exists_1490 h0
  · exact exists_1491 h0
  · exact exists_1492 h0
  · exact exists_1493 h0
  · exact exists_1494 h0
  · exact exists_1495 h0
  · exact exists_1496 h0
  · exact exists_1497 h0
  · exact exists_1498 h0
  · exact exists_1499 h0
  · exact exists_1500 h0
private theorem block_1501_1525 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1525) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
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
private theorem block_1526_1550 (n : ℕ) (hlo : 1526 ≤ n) (hhi : n ≤ 1550) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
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
private theorem block_1551_1575 (n : ℕ) (hlo : 1551 ≤ n) (hhi : n ≤ 1575) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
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
private theorem block_1576_1600 (n : ℕ) (hlo : 1576 ≤ n) (hhi : n ≤ 1600) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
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

private theorem of_range (n : ℕ) (hlo : 1451 ≤ n) (hN : n ≤ 1600) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  rcases Nat.lt_or_ge n 1476 with h1476 | h1476
  · exact block_1451_1475 n hlo (Nat.lt_succ_iff.mp h1476) h0
  rcases Nat.lt_or_ge n 1501 with h1501 | h1501
  · exact block_1476_1500 n h1476 (Nat.lt_succ_iff.mp h1501) h0
  rcases Nat.lt_or_ge n 1526 with h1526 | h1526
  · exact block_1501_1525 n h1501 (Nat.lt_succ_iff.mp h1526) h0
  rcases Nat.lt_or_ge n 1551 with h1551 | h1551
  · exact block_1526_1550 n h1526 (Nat.lt_succ_iff.mp h1551) h0
  rcases Nat.lt_or_ge n 1576 with h1576 | h1576
  · exact block_1551_1575 n h1551 (Nat.lt_succ_iff.mp h1576) h0
  exact block_1576_1600 n h1576 hN h0

def H1 : Prop := ∀ n : ℕ, 1450 < n → n ≤ 1600 → 0 < n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z)

def H2 : Prop := ∀ n : ℕ, 1600 < n → 0 < n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1451 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a300751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1600
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a300751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
