import OMAReductions.R_oeis_a284343_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a284343.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1500 (cases in [1351, 1500]). -/

namespace OMA.R_oeis_a284343_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem rep1_1351 (hd : ¬ 4 ∣ 1351) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1351 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 23, 25, 14, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1351 (hd : ¬ 4 ∣ 1351) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1351 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 23, 25, 14, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1351 (hd : ¬ 4 ∣ 1351) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1351 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 15, 15, 30, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1351 (hd : ¬ 4 ∣ 1351) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1351 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1351 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1351 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1351 hd, rep2_1351 hd, rep3_1351 hd⟩
private theorem rep1_1352 (hd : ¬ 4 ∣ 1352) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1352 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1352 (hd : ¬ 4 ∣ 1352) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1352 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1352 (hd : ¬ 4 ∣ 1352) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1352 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1352 (hd : ¬ 4 ∣ 1352) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1352 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1352 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1352 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1352 hd, rep2_1352 hd, rep3_1352 hd⟩
private theorem rep1_1353 (hd : ¬ 4 ∣ 1353) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1353 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1353 (hd : ¬ 4 ∣ 1353) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1353 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1353 (hd : ¬ 4 ∣ 1353) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1353 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1353 (hd : ¬ 4 ∣ 1353) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1353 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1353 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1353 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1353 hd, rep2_1353 hd, rep3_1353 hd⟩
private theorem rep1_1354 (hd : ¬ 4 ∣ 1354) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1354 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨5, 7, 16, 32, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1354 (hd : ¬ 4 ∣ 1354) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1354 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 15, 15, 30, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1354 (hd : ¬ 4 ∣ 1354) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1354 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 8, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1354 (hd : ¬ 4 ∣ 1354) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1354 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1354 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1354 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1354 hd, rep2_1354 hd, rep3_1354 hd⟩
private theorem rep1_1355 (hd : ¬ 4 ∣ 1355) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1355 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 11, 12, 33, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1355 (hd : ¬ 4 ∣ 1355) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1355 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 25, 27, 0, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1355 (hd : ¬ 4 ∣ 1355) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1355 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 25, 27, 0, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1355 (hd : ¬ 4 ∣ 1355) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1355 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1355 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1355 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1355 hd, rep2_1355 hd, rep3_1355 hd⟩
private theorem rep1_1356 (hd : ¬ 4 ∣ 1356) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1356 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1356 (hd : ¬ 4 ∣ 1356) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1356 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1356 (hd : ¬ 4 ∣ 1356) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1356 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1356 (hd : ¬ 4 ∣ 1356) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1356 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1356 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1356 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1356 hd, rep2_1356 hd, rep3_1356 hd⟩
private theorem rep1_1357 (hd : ¬ 4 ∣ 1357) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1357 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 22, 29, 4, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1357 (hd : ¬ 4 ∣ 1357) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1357 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 8, 8, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1357 (hd : ¬ 4 ∣ 1357) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1357 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 10, 34, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1357 (hd : ¬ 4 ∣ 1357) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1357 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1357 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1357 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1357 hd, rep2_1357 hd, rep3_1357 hd⟩
private theorem rep1_1358 (hd : ¬ 4 ∣ 1358) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1358 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 6, 36, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1358 (hd : ¬ 4 ∣ 1358) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1358 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 7, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1358 (hd : ¬ 4 ∣ 1358) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1358 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 7, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1358 (hd : ¬ 4 ∣ 1358) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1358 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1358 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1358 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1358 hd, rep2_1358 hd, rep3_1358 hd⟩
private theorem rep1_1359 (hd : ¬ 4 ∣ 1359) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1359 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 9, 11, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1359 (hd : ¬ 4 ∣ 1359) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1359 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 9, 11, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1359 (hd : ¬ 4 ∣ 1359) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1359 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 9, 11, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1359 (hd : ¬ 4 ∣ 1359) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1359 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1359 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1359 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1359 hd, rep2_1359 hd, rep3_1359 hd⟩
private theorem rep1_1360 (hd : ¬ 4 ∣ 1360) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1360 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1360 (hd : ¬ 4 ∣ 1360) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1360 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1360 (hd : ¬ 4 ∣ 1360) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1360 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1360 (hd : ¬ 4 ∣ 1360) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1360 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1360 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1360 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1360 hd, rep2_1360 hd, rep3_1360 hd⟩
private theorem rep1_1361 (hd : ¬ 4 ∣ 1361) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1361 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 26, 26, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1361 (hd : ¬ 4 ∣ 1361) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1361 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 26, 26, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1361 (hd : ¬ 4 ∣ 1361) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1361 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 26, 26, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1361 (hd : ¬ 4 ∣ 1361) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1361 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1361 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1361 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1361 hd, rep2_1361 hd, rep3_1361 hd⟩
private theorem rep1_1362 (hd : ¬ 4 ∣ 1362) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1362 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1362 (hd : ¬ 4 ∣ 1362) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1362 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1362 (hd : ¬ 4 ∣ 1362) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1362 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1362 (hd : ¬ 4 ∣ 1362) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1362 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1362 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1362 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1362 hd, rep2_1362 hd, rep3_1362 hd⟩
private theorem rep1_1363 (hd : ¬ 4 ∣ 1363) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1363 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 15, 20, 27, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1363 (hd : ¬ 4 ∣ 1363) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1363 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 25, 27, 0, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1363 (hd : ¬ 4 ∣ 1363) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1363 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 13, 13, 32, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1363 (hd : ¬ 4 ∣ 1363) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1363 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1363 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1363 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1363 hd, rep2_1363 hd, rep3_1363 hd⟩
private theorem rep1_1364 (hd : ¬ 4 ∣ 1364) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1364 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1364 (hd : ¬ 4 ∣ 1364) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1364 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1364 (hd : ¬ 4 ∣ 1364) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1364 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1364 (hd : ¬ 4 ∣ 1364) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1364 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1364 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1364 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1364 hd, rep2_1364 hd, rep3_1364 hd⟩
private theorem rep1_1365 (hd : ¬ 4 ∣ 1365) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1365 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 14, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1365 (hd : ¬ 4 ∣ 1365) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1365 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 14, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1365 (hd : ¬ 4 ∣ 1365) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1365 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 14, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1365 (hd : ¬ 4 ∣ 1365) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1365 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1365 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1365 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1365 hd, rep2_1365 hd, rep3_1365 hd⟩
private theorem rep1_1366 (hd : ¬ 4 ∣ 1366) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1366 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 21, 21, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1366 (hd : ¬ 4 ∣ 1366) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1366 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 21, 21, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1366 (hd : ¬ 4 ∣ 1366) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1366 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 21, 21, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1366 (hd : ¬ 4 ∣ 1366) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1366 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1366 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1366 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1366 hd, rep2_1366 hd, rep3_1366 hd⟩
private theorem rep1_1367 (hd : ¬ 4 ∣ 1367) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1367 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 21, 22, 21, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1367 (hd : ¬ 4 ∣ 1367) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1367 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 9, 11, 34, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1367 (hd : ¬ 4 ∣ 1367) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1367 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 21, 21, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1367 (hd : ¬ 4 ∣ 1367) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1367 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1367 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1367 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1367 hd, rep2_1367 hd, rep3_1367 hd⟩
private theorem rep1_1368 (hd : ¬ 4 ∣ 1368) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1368 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1368 (hd : ¬ 4 ∣ 1368) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1368 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1368 (hd : ¬ 4 ∣ 1368) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1368 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1368 (hd : ¬ 4 ∣ 1368) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1368 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1368 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1368 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1368 hd, rep2_1368 hd, rep3_1368 hd⟩
private theorem rep1_1369 (hd : ¬ 4 ∣ 1369) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1369 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 0, 0, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1369 (hd : ¬ 4 ∣ 1369) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1369 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 0, 0, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1369 (hd : ¬ 4 ∣ 1369) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1369 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 0, 0, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1369 (hd : ¬ 4 ∣ 1369) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1369 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1369 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1369 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1369 hd, rep2_1369 hd, rep3_1369 hd⟩
private theorem rep1_1370 (hd : ¬ 4 ∣ 1370) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1370 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 20, 27, 15, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1370 (hd : ¬ 4 ∣ 1370) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1370 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 21, 21, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1370 (hd : ¬ 4 ∣ 1370) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1370 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 0, 37, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1370 (hd : ¬ 4 ∣ 1370) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1370 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1370 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1370 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1370 hd, rep2_1370 hd, rep3_1370 hd⟩
private theorem rep1_1371 (hd : ¬ 4 ∣ 1371) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1371 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1371 (hd : ¬ 4 ∣ 1371) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1371 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1371 (hd : ¬ 4 ∣ 1371) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1371 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1371 (hd : ¬ 4 ∣ 1371) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1371 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1371 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1371 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1371 hd, rep2_1371 hd, rep3_1371 hd⟩
private theorem rep1_1372 (hd : ¬ 4 ∣ 1372) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1372 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1372 (hd : ¬ 4 ∣ 1372) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1372 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1372 (hd : ¬ 4 ∣ 1372) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1372 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1372 (hd : ¬ 4 ∣ 1372) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1372 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1372 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1372 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1372 hd, rep2_1372 hd, rep3_1372 hd⟩
private theorem rep1_1373 (hd : ¬ 4 ∣ 1373) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1373 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 24, 27, 8, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1373 (hd : ¬ 4 ∣ 1373) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1373 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 0, 37, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1373 (hd : ¬ 4 ∣ 1373) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1373 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 24, 28, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1373 (hd : ¬ 4 ∣ 1373) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1373 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1373 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1373 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1373 hd, rep2_1373 hd, rep3_1373 hd⟩
private theorem rep1_1374 (hd : ¬ 4 ∣ 1374) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1374 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1374 (hd : ¬ 4 ∣ 1374) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1374 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1374 (hd : ¬ 4 ∣ 1374) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1374 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1374 (hd : ¬ 4 ∣ 1374) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1374 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1374 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1374 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1374 hd, rep2_1374 hd, rep3_1374 hd⟩
private theorem rep1_1375 (hd : ¬ 4 ∣ 1375) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1375 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 2, 37, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1375 (hd : ¬ 4 ∣ 1375) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1375 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 1, 37, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1375 (hd : ¬ 4 ∣ 1375) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1375 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 21, 27, 14, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1375 (hd : ¬ 4 ∣ 1375) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1375 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1375 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1375 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1375 hd, rep2_1375 hd, rep3_1375 hd⟩
private theorem rep1_1376 (hd : ¬ 4 ∣ 1376) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1376 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1376 (hd : ¬ 4 ∣ 1376) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1376 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1376 (hd : ¬ 4 ∣ 1376) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1376 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1376 (hd : ¬ 4 ∣ 1376) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1376 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1376 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1376 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1376 hd, rep2_1376 hd, rep3_1376 hd⟩
private theorem rep1_1377 (hd : ¬ 4 ∣ 1377) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1377 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 2, 2, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1377 (hd : ¬ 4 ∣ 1377) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1377 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 2, 2, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1377 (hd : ¬ 4 ∣ 1377) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1377 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 2, 2, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1377 (hd : ¬ 4 ∣ 1377) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1377 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1377 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1377 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1377 hd, rep2_1377 hd, rep3_1377 hd⟩
private theorem rep1_1378 (hd : ¬ 4 ∣ 1378) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1378 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 11, 34, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1378 (hd : ¬ 4 ∣ 1378) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1378 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 19, 23, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1378 (hd : ¬ 4 ∣ 1378) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1378 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 2, 37, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1378 (hd : ¬ 4 ∣ 1378) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1378 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1378 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1378 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1378 hd, rep2_1378 hd, rep3_1378 hd⟩
private theorem rep1_1379 (hd : ¬ 4 ∣ 1379) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1379 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 19, 21, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1379 (hd : ¬ 4 ∣ 1379) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1379 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 19, 21, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1379 (hd : ¬ 4 ∣ 1379) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1379 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 19, 21, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1379 (hd : ¬ 4 ∣ 1379) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1379 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1379 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1379 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1379 hd, rep2_1379 hd, rep3_1379 hd⟩
private theorem rep1_1380 (hd : ¬ 4 ∣ 1380) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1380 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1380 (hd : ¬ 4 ∣ 1380) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1380 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1380 (hd : ¬ 4 ∣ 1380) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1380 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1380 (hd : ¬ 4 ∣ 1380) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1380 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1380 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1380 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1380 hd, rep2_1380 hd, rep3_1380 hd⟩
private theorem rep1_1381 (hd : ¬ 4 ∣ 1381) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1381 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨6, 12, 24, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1381 (hd : ¬ 4 ∣ 1381) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1381 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 2, 2, 37, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1381 (hd : ¬ 4 ∣ 1381) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1381 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 16, 22, 25, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1381 (hd : ¬ 4 ∣ 1381) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1381 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1381 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1381 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1381 hd, rep2_1381 hd, rep3_1381 hd⟩
private theorem rep1_1382 (hd : ¬ 4 ∣ 1382) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1382 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 23, 23, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1382 (hd : ¬ 4 ∣ 1382) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1382 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 23, 23, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1382 (hd : ¬ 4 ∣ 1382) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1382 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 23, 23, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1382 (hd : ¬ 4 ∣ 1382) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1382 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1382 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1382 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1382 hd, rep2_1382 hd, rep3_1382 hd⟩
private theorem rep1_1383 (hd : ¬ 4 ∣ 1383) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1383 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 3, 37, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1383 (hd : ¬ 4 ∣ 1383) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1383 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 23, 27, 11, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1383 (hd : ¬ 4 ∣ 1383) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1383 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 23, 23, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1383 (hd : ¬ 4 ∣ 1383) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1383 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1383 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1383 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1383 hd, rep2_1383 hd, rep3_1383 hd⟩
private theorem rep1_1384 (hd : ¬ 4 ∣ 1384) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1384 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1384 (hd : ¬ 4 ∣ 1384) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1384 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1384 (hd : ¬ 4 ∣ 1384) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1384 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1384 (hd : ¬ 4 ∣ 1384) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1384 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1384 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1384 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1384 hd, rep2_1384 hd, rep3_1384 hd⟩
private theorem rep1_1385 (hd : ¬ 4 ∣ 1385) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1385 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 22, 24, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1385 (hd : ¬ 4 ∣ 1385) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1385 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 22, 24, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1385 (hd : ¬ 4 ∣ 1385) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1385 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 22, 24, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1385 (hd : ¬ 4 ∣ 1385) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1385 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1385 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1385 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1385 hd, rep2_1385 hd, rep3_1385 hd⟩
private theorem rep1_1386 (hd : ¬ 4 ∣ 1386) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1386 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 23, 28, 8, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1386 (hd : ¬ 4 ∣ 1386) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1386 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 23, 23, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1386 (hd : ¬ 4 ∣ 1386) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1386 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 23, 29, 0, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1386 (hd : ¬ 4 ∣ 1386) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1386 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1386 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1386 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1386 hd, rep2_1386 hd, rep3_1386 hd⟩
private theorem rep1_1387 (hd : ¬ 4 ∣ 1387) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1387 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1387 (hd : ¬ 4 ∣ 1387) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1387 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1387 (hd : ¬ 4 ∣ 1387) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1387 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1387 (hd : ¬ 4 ∣ 1387) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1387 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1387 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1387 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1387 hd, rep2_1387 hd, rep3_1387 hd⟩
private theorem rep1_1388 (hd : ¬ 4 ∣ 1388) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1388 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1388 (hd : ¬ 4 ∣ 1388) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1388 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1388 (hd : ¬ 4 ∣ 1388) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1388 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1388 (hd : ¬ 4 ∣ 1388) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1388 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1388 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1388 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1388 hd, rep2_1388 hd, rep3_1388 hd⟩
private theorem rep1_1389 (hd : ¬ 4 ∣ 1389) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1389 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 4, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1389 (hd : ¬ 4 ∣ 1389) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1389 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 4, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1389 (hd : ¬ 4 ∣ 1389) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1389 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 26, 26, 6, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1389 (hd : ¬ 4 ∣ 1389) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1389 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1389 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1389 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1389 hd, rep2_1389 hd, rep3_1389 hd⟩
private theorem rep1_1390 (hd : ¬ 4 ∣ 1390) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1390 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1390 (hd : ¬ 4 ∣ 1390) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1390 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1390 (hd : ¬ 4 ∣ 1390) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1390 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1390 (hd : ¬ 4 ∣ 1390) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1390 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1390 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1390 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1390 hd, rep2_1390 hd, rep3_1390 hd⟩
private theorem rep1_1391 (hd : ¬ 4 ∣ 1391) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1391 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 25, 27, 6, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1391 (hd : ¬ 4 ∣ 1391) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1391 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 25, 27, 6, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1391 (hd : ¬ 4 ∣ 1391) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1391 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 25, 27, 6, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1391 (hd : ¬ 4 ∣ 1391) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1391 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1391 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1391 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1391 hd, rep2_1391 hd, rep3_1391 hd⟩
private theorem rep1_1392 (hd : ¬ 4 ∣ 1392) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1392 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1392 (hd : ¬ 4 ∣ 1392) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1392 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1392 (hd : ¬ 4 ∣ 1392) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1392 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1392 (hd : ¬ 4 ∣ 1392) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1392 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1392 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1392 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1392 hd, rep2_1392 hd, rep3_1392 hd⟩
private theorem rep1_1393 (hd : ¬ 4 ∣ 1393) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1393 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 18, 24, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1393 (hd : ¬ 4 ∣ 1393) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1393 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 18, 24, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1393 (hd : ¬ 4 ∣ 1393) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1393 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 2, 4, 37, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1393 (hd : ¬ 4 ∣ 1393) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1393 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1393 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1393 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1393 hd, rep2_1393 hd, rep3_1393 hd⟩
private theorem rep1_1394 (hd : ¬ 4 ∣ 1394) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1394 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1394 (hd : ¬ 4 ∣ 1394) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1394 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1394 (hd : ¬ 4 ∣ 1394) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1394 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1394 (hd : ¬ 4 ∣ 1394) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1394 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1394 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1394 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1394 hd, rep2_1394 hd, rep3_1394 hd⟩
private theorem rep1_1395 (hd : ¬ 4 ∣ 1395) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1395 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 4, 37, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1395 (hd : ¬ 4 ∣ 1395) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1395 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 3, 9, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1395 (hd : ¬ 4 ∣ 1395) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1395 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 7, 7, 36, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1395 (hd : ¬ 4 ∣ 1395) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1395 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1395 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1395 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1395 hd, rep2_1395 hd, rep3_1395 hd⟩
private theorem rep1_1396 (hd : ¬ 4 ∣ 1396) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1396 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1396 (hd : ¬ 4 ∣ 1396) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1396 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1396 (hd : ¬ 4 ∣ 1396) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1396 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1396 (hd : ¬ 4 ∣ 1396) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1396 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1396 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1396 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1396 hd, rep2_1396 hd, rep3_1396 hd⟩
private theorem rep1_1397 (hd : ¬ 4 ∣ 1397) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1397 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1397 (hd : ¬ 4 ∣ 1397) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1397 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1397 (hd : ¬ 4 ∣ 1397) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1397 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1397 (hd : ¬ 4 ∣ 1397) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1397 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1397 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1397 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1397 hd, rep2_1397 hd, rep3_1397 hd⟩
private theorem rep1_1398 (hd : ¬ 4 ∣ 1398) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1398 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1398 (hd : ¬ 4 ∣ 1398) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1398 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1398 (hd : ¬ 4 ∣ 1398) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1398 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1398 (hd : ¬ 4 ∣ 1398) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1398 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1398 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1398 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1398 hd, rep2_1398 hd, rep3_1398 hd⟩
private theorem rep1_1399 (hd : ¬ 4 ∣ 1399) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1399 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 5, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1399 (hd : ¬ 4 ∣ 1399) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1399 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 5, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1399 (hd : ¬ 4 ∣ 1399) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1399 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 11, 11, 34, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1399 (hd : ¬ 4 ∣ 1399) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1399 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1399 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1399 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1399 hd, rep2_1399 hd, rep3_1399 hd⟩
private theorem rep1_1400 (hd : ¬ 4 ∣ 1400) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1400 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1400 (hd : ¬ 4 ∣ 1400) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1400 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1400 (hd : ¬ 4 ∣ 1400) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1400 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1400 (hd : ¬ 4 ∣ 1400) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1400 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1400 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1400 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1400 hd, rep2_1400 hd, rep3_1400 hd⟩
private theorem rep1_1401 (hd : ¬ 4 ∣ 1401) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1401 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1401 (hd : ¬ 4 ∣ 1401) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1401 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1401 (hd : ¬ 4 ∣ 1401) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1401 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1401 (hd : ¬ 4 ∣ 1401) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1401 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1401 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1401 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1401 hd, rep2_1401 hd, rep3_1401 hd⟩
private theorem rep1_1402 (hd : ¬ 4 ∣ 1402) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1402 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 25, 26, 10, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1402 (hd : ¬ 4 ∣ 1402) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1402 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 11, 11, 34, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1402 (hd : ¬ 4 ∣ 1402) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1402 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 4, 37, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1402 (hd : ¬ 4 ∣ 1402) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1402 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1402 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1402 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1402 hd, rep2_1402 hd, rep3_1402 hd⟩
private theorem rep1_1403 (hd : ¬ 4 ∣ 1403) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1403 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 13, 33, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1403 (hd : ¬ 4 ∣ 1403) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1403 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 17, 23, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1403 (hd : ¬ 4 ∣ 1403) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1403 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 17, 23, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1403 (hd : ¬ 4 ∣ 1403) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1403 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1403 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1403 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1403 hd, rep2_1403 hd, rep3_1403 hd⟩
private theorem rep1_1404 (hd : ¬ 4 ∣ 1404) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1404 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1404 (hd : ¬ 4 ∣ 1404) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1404 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1404 (hd : ¬ 4 ∣ 1404) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1404 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1404 (hd : ¬ 4 ∣ 1404) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1404 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1404 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1404 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1404 hd, rep2_1404 hd, rep3_1404 hd⟩
private theorem rep1_1405 (hd : ¬ 4 ∣ 1405) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1405 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 16, 19, 28, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1405 (hd : ¬ 4 ∣ 1405) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1405 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 4, 37, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1405 (hd : ¬ 4 ∣ 1405) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1405 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 24, 28, 6, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1405 (hd : ¬ 4 ∣ 1405) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1405 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1405 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1405 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1405 hd, rep2_1405 hd, rep3_1405 hd⟩
private theorem rep1_1406 (hd : ¬ 4 ∣ 1406) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1406 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 26, 27, 0, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1406 (hd : ¬ 4 ∣ 1406) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1406 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 9, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1406 (hd : ¬ 4 ∣ 1406) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1406 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 9, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1406 (hd : ¬ 4 ∣ 1406) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1406 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1406 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1406 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1406 hd, rep2_1406 hd, rep3_1406 hd⟩
private theorem rep1_1407 (hd : ¬ 4 ∣ 1407) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1407 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 9, 10, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1407 (hd : ¬ 4 ∣ 1407) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1407 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨6, 7, 19, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1407 (hd : ¬ 4 ∣ 1407) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1407 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 5, 37, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1407 (hd : ¬ 4 ∣ 1407) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1407 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1407 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1407 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1407 hd, rep2_1407 hd, rep3_1407 hd⟩
private theorem rep1_1408 (hd : ¬ 4 ∣ 1408) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1408 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1408 (hd : ¬ 4 ∣ 1408) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1408 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1408 (hd : ¬ 4 ∣ 1408) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1408 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1408 (hd : ¬ 4 ∣ 1408) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1408 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1408 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1408 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1408 hd, rep2_1408 hd, rep3_1408 hd⟩
private theorem rep1_1409 (hd : ¬ 4 ∣ 1409) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1409 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 22, 22, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1409 (hd : ¬ 4 ∣ 1409) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1409 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 22, 22, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1409 (hd : ¬ 4 ∣ 1409) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1409 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 22, 22, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1409 (hd : ¬ 4 ∣ 1409) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1409 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1409 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1409 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1409 hd, rep2_1409 hd, rep3_1409 hd⟩
private theorem rep1_1410 (hd : ¬ 4 ∣ 1410) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1410 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 7, 8, 36, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1410 (hd : ¬ 4 ∣ 1410) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1410 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 9, 13, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1410 (hd : ¬ 4 ∣ 1410) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1410 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 22, 22, 21, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1410 (hd : ¬ 4 ∣ 1410) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1410 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1410 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1410 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1410 hd, rep2_1410 hd, rep3_1410 hd⟩
private theorem rep1_1411 (hd : ¬ 4 ∣ 1411) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1411 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1411 (hd : ¬ 4 ∣ 1411) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1411 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1411 (hd : ¬ 4 ∣ 1411) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1411 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1411 (hd : ¬ 4 ∣ 1411) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1411 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1411 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1411 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1411 hd, rep2_1411 hd, rep3_1411 hd⟩
private theorem rep1_1412 (hd : ¬ 4 ∣ 1412) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1412 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1412 (hd : ¬ 4 ∣ 1412) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1412 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1412 (hd : ¬ 4 ∣ 1412) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1412 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1412 (hd : ¬ 4 ∣ 1412) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1412 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1412 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1412 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1412 hd, rep2_1412 hd, rep3_1412 hd⟩
private theorem rep1_1413 (hd : ¬ 4 ∣ 1413) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1413 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 2, 6, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1413 (hd : ¬ 4 ∣ 1413) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1413 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 2, 6, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1413 (hd : ¬ 4 ∣ 1413) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1413 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 16, 16, 30, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1413 (hd : ¬ 4 ∣ 1413) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1413 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1413 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1413 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1413 hd, rep2_1413 hd, rep3_1413 hd⟩
private theorem rep1_1414 (hd : ¬ 4 ∣ 1414) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1414 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1414 (hd : ¬ 4 ∣ 1414) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1414 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1414 (hd : ¬ 4 ∣ 1414) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1414 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1414 (hd : ¬ 4 ∣ 1414) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1414 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1414 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1414 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1414 hd, rep2_1414 hd, rep3_1414 hd⟩
private theorem rep1_1415 (hd : ¬ 4 ∣ 1415) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1415 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 15, 17, 30, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1415 (hd : ¬ 4 ∣ 1415) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1415 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 15, 17, 30, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1415 (hd : ¬ 4 ∣ 1415) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1415 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 15, 17, 30, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1415 (hd : ¬ 4 ∣ 1415) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1415 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1415 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1415 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1415 hd, rep2_1415 hd, rep3_1415 hd⟩
private theorem rep1_1416 (hd : ¬ 4 ∣ 1416) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1416 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1416 (hd : ¬ 4 ∣ 1416) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1416 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1416 (hd : ¬ 4 ∣ 1416) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1416 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1416 (hd : ¬ 4 ∣ 1416) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1416 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1416 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1416 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1416 hd, rep2_1416 hd, rep3_1416 hd⟩
private theorem rep1_1417 (hd : ¬ 4 ∣ 1417) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1417 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 6, 9, 36, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1417 (hd : ¬ 4 ∣ 1417) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1417 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨7, 4, 14, 34, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1417 (hd : ¬ 4 ∣ 1417) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1417 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 14, 32, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1417 (hd : ¬ 4 ∣ 1417) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1417 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1417 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1417 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1417 hd, rep2_1417 hd, rep3_1417 hd⟩
private theorem rep1_1418 (hd : ¬ 4 ∣ 1418) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1418 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 20, 21, 24, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1418 (hd : ¬ 4 ∣ 1418) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1418 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 5, 9, 36, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1418 (hd : ¬ 4 ∣ 1418) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1418 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 15, 17, 30, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1418 (hd : ¬ 4 ∣ 1418) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1418 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1418 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1418 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1418 hd, rep2_1418 hd, rep3_1418 hd⟩
private theorem rep1_1419 (hd : ¬ 4 ∣ 1419) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1419 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1419 (hd : ¬ 4 ∣ 1419) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1419 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1419 (hd : ¬ 4 ∣ 1419) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1419 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1419 (hd : ¬ 4 ∣ 1419) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1419 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1419 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1419 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1419 hd, rep2_1419 hd, rep3_1419 hd⟩
private theorem rep1_1420 (hd : ¬ 4 ∣ 1420) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1420 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1420 (hd : ¬ 4 ∣ 1420) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1420 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1420 (hd : ¬ 4 ∣ 1420) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1420 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1420 (hd : ¬ 4 ∣ 1420) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1420 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1420 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1420 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1420 hd, rep2_1420 hd, rep3_1420 hd⟩
private theorem rep1_1421 (hd : ¬ 4 ∣ 1421) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1421 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 20, 24, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1421 (hd : ¬ 4 ∣ 1421) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1421 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 20, 24, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1421 (hd : ¬ 4 ∣ 1421) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1421 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 20, 24, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1421 (hd : ¬ 4 ∣ 1421) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1421 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1421 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1421 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1421 hd, rep2_1421 hd, rep3_1421 hd⟩
private theorem rep1_1422 (hd : ¬ 4 ∣ 1422) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1422 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1422 (hd : ¬ 4 ∣ 1422) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1422 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1422 (hd : ¬ 4 ∣ 1422) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1422 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1422 (hd : ¬ 4 ∣ 1422) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1422 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1422 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1422 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1422 hd, rep2_1422 hd, rep3_1422 hd⟩
private theorem rep1_1423 (hd : ¬ 4 ∣ 1423) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1423 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 25, 26, 11, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1423 (hd : ¬ 4 ∣ 1423) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1423 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 5, 37, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1423 (hd : ¬ 4 ∣ 1423) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1423 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 13, 17, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1423 (hd : ¬ 4 ∣ 1423) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1423 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1423 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1423 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1423 hd, rep2_1423 hd, rep3_1423 hd⟩
private theorem rep1_1424 (hd : ¬ 4 ∣ 1424) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1424 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1424 (hd : ¬ 4 ∣ 1424) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1424 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1424 (hd : ¬ 4 ∣ 1424) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1424 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1424 (hd : ¬ 4 ∣ 1424) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1424 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1424 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1424 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1424 hd, rep2_1424 hd, rep3_1424 hd⟩
private theorem rep1_1425 (hd : ¬ 4 ∣ 1425) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1425 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 10, 10, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1425 (hd : ¬ 4 ∣ 1425) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1425 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 10, 10, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1425 (hd : ¬ 4 ∣ 1425) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1425 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 10, 10, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1425 (hd : ¬ 4 ∣ 1425) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1425 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1425 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1425 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1425 hd, rep2_1425 hd, rep3_1425 hd⟩
private theorem rep1_1426 (hd : ¬ 4 ∣ 1426) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1426 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 24, 29, 0, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1426 (hd : ¬ 4 ∣ 1426) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1426 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨6, 3, 15, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1426 (hd : ¬ 4 ∣ 1426) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1426 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 10, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1426 (hd : ¬ 4 ∣ 1426) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1426 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1426 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1426 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1426 hd, rep2_1426 hd, rep3_1426 hd⟩
private theorem rep1_1427 (hd : ¬ 4 ∣ 1427) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1427 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1427 (hd : ¬ 4 ∣ 1427) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1427 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1427 (hd : ¬ 4 ∣ 1427) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1427 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1427 (hd : ¬ 4 ∣ 1427) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1427 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1427 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1427 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1427 hd, rep2_1427 hd, rep3_1427 hd⟩
private theorem rep1_1428 (hd : ¬ 4 ∣ 1428) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1428 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1428 (hd : ¬ 4 ∣ 1428) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1428 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1428 (hd : ¬ 4 ∣ 1428) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1428 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1428 (hd : ¬ 4 ∣ 1428) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1428 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1428 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1428 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1428 hd, rep2_1428 hd, rep3_1428 hd⟩
private theorem rep1_1429 (hd : ¬ 4 ∣ 1429) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1429 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 10, 13, 34, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1429 (hd : ¬ 4 ∣ 1429) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1429 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 10, 10, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1429 (hd : ¬ 4 ∣ 1429) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1429 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 14, 18, 30, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1429 (hd : ¬ 4 ∣ 1429) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1429 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1429 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1429 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1429 hd, rep2_1429 hd, rep3_1429 hd⟩
private theorem rep1_1430 (hd : ¬ 4 ∣ 1430) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1430 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 14, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1430 (hd : ¬ 4 ∣ 1430) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1430 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 14, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1430 (hd : ¬ 4 ∣ 1430) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1430 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 14, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1430 (hd : ¬ 4 ∣ 1430) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1430 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1430 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1430 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1430 hd, rep2_1430 hd, rep3_1430 hd⟩
private theorem rep1_1431 (hd : ¬ 4 ∣ 1431) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1431 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 6, 37, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1431 (hd : ¬ 4 ∣ 1431) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1431 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 7, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1431 (hd : ¬ 4 ∣ 1431) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1431 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 7, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1431 (hd : ¬ 4 ∣ 1431) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1431 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1431 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1431 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1431 hd, rep2_1431 hd, rep3_1431 hd⟩
private theorem rep1_1432 (hd : ¬ 4 ∣ 1432) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1432 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1432 (hd : ¬ 4 ∣ 1432) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1432 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1432 (hd : ¬ 4 ∣ 1432) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1432 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1432 (hd : ¬ 4 ∣ 1432) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1432 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1432 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1432 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1432 hd, rep2_1432 hd, rep3_1432 hd⟩
private theorem rep1_1433 (hd : ¬ 4 ∣ 1433) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1433 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 26, 26, 9, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1433 (hd : ¬ 4 ∣ 1433) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1433 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 26, 26, 9, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1433 (hd : ¬ 4 ∣ 1433) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1433 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 26, 26, 9, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1433 (hd : ¬ 4 ∣ 1433) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1433 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1433 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1433 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1433 hd, rep2_1433 hd, rep3_1433 hd⟩
private theorem rep1_1434 (hd : ¬ 4 ∣ 1434) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1434 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 23, 26, 15, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1434 (hd : ¬ 4 ∣ 1434) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1434 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨6, 17, 25, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1434 (hd : ¬ 4 ∣ 1434) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1434 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 26, 26, 9, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1434 (hd : ¬ 4 ∣ 1434) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1434 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1434 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1434 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1434 hd, rep2_1434 hd, rep3_1434 hd⟩
private theorem rep1_1435 (hd : ¬ 4 ∣ 1435) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1435 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 17, 19, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1435 (hd : ¬ 4 ∣ 1435) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1435 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 17, 19, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1435 (hd : ¬ 4 ∣ 1435) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1435 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 17, 19, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1435 (hd : ¬ 4 ∣ 1435) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1435 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1435 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1435 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1435 hd, rep2_1435 hd, rep3_1435 hd⟩
private theorem rep1_1436 (hd : ¬ 4 ∣ 1436) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1436 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1436 (hd : ¬ 4 ∣ 1436) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1436 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1436 (hd : ¬ 4 ∣ 1436) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1436 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1436 (hd : ¬ 4 ∣ 1436) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1436 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1436 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1436 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1436 hd, rep2_1436 hd, rep3_1436 hd⟩
private theorem rep1_1437 (hd : ¬ 4 ∣ 1437) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1437 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 8, 12, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1437 (hd : ¬ 4 ∣ 1437) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1437 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 8, 12, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1437 (hd : ¬ 4 ∣ 1437) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1437 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 8, 12, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1437 (hd : ¬ 4 ∣ 1437) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1437 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1437 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1437 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1437 hd, rep2_1437 hd, rep3_1437 hd⟩
private theorem rep1_1438 (hd : ¬ 4 ∣ 1438) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1438 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 19, 20, 26, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1438 (hd : ¬ 4 ∣ 1438) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1438 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 12, 14, 33, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1438 (hd : ¬ 4 ∣ 1438) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1438 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 17, 19, 28, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1438 (hd : ¬ 4 ∣ 1438) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1438 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1438 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1438 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1438 hd, rep2_1438 hd, rep3_1438 hd⟩
private theorem rep1_1439 (hd : ¬ 4 ∣ 1439) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1439 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 11, 15, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1439 (hd : ¬ 4 ∣ 1439) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1439 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 11, 15, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1439 (hd : ¬ 4 ∣ 1439) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1439 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 11, 15, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1439 (hd : ¬ 4 ∣ 1439) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1439 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1439 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1439 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1439 hd, rep2_1439 hd, rep3_1439 hd⟩
private theorem rep1_1440 (hd : ¬ 4 ∣ 1440) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1440 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1440 (hd : ¬ 4 ∣ 1440) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1440 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1440 (hd : ¬ 4 ∣ 1440) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1440 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1440 (hd : ¬ 4 ∣ 1440) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1440 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1440 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1440 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1440 hd, rep2_1440 hd, rep3_1440 hd⟩
private theorem rep1_1441 (hd : ¬ 4 ∣ 1441) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1441 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 6, 6, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1441 (hd : ¬ 4 ∣ 1441) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1441 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 6, 6, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1441 (hd : ¬ 4 ∣ 1441) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1441 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 6, 6, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1441 (hd : ¬ 4 ∣ 1441) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1441 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1441 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1441 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1441 hd, rep2_1441 hd, rep3_1441 hd⟩
private theorem rep1_1442 (hd : ¬ 4 ∣ 1442) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1442 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 9, 36, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1442 (hd : ¬ 4 ∣ 1442) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1442 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 3, 11, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1442 (hd : ¬ 4 ∣ 1442) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1442 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 6, 37, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1442 (hd : ¬ 4 ∣ 1442) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1442 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1442 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1442 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1442 hd, rep2_1442 hd, rep3_1442 hd⟩
private theorem rep1_1443 (hd : ¬ 4 ∣ 1443) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1443 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 15, 16, 31, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1443 (hd : ¬ 4 ∣ 1443) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1443 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 11, 17, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1443 (hd : ¬ 4 ∣ 1443) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1443 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 11, 17, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1443 (hd : ¬ 4 ∣ 1443) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1443 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1443 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1443 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1443 hd, rep2_1443 hd, rep3_1443 hd⟩
private theorem rep1_1444 (hd : ¬ 4 ∣ 1444) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1444 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1444 (hd : ¬ 4 ∣ 1444) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1444 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1444 (hd : ¬ 4 ∣ 1444) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1444 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1444 (hd : ¬ 4 ∣ 1444) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1444 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1444 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1444 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1444 hd, rep2_1444 hd, rep3_1444 hd⟩
private theorem rep1_1445 (hd : ¬ 4 ∣ 1445) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1445 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 18, 21, 26, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1445 (hd : ¬ 4 ∣ 1445) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1445 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 6, 6, 37, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1445 (hd : ¬ 4 ∣ 1445) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1445 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 0, 38, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1445 (hd : ¬ 4 ∣ 1445) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1445 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1445 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1445 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1445 hd, rep2_1445 hd, rep3_1445 hd⟩
private theorem rep1_1446 (hd : ¬ 4 ∣ 1446) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1446 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 38, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1446 (hd : ¬ 4 ∣ 1446) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1446 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 38, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1446 (hd : ¬ 4 ∣ 1446) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1446 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 38, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1446 (hd : ¬ 4 ∣ 1446) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1446 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1446 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1446 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1446 hd, rep2_1446 hd, rep3_1446 hd⟩
private theorem rep1_1447 (hd : ¬ 4 ∣ 1447) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1447 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 11, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1447 (hd : ¬ 4 ∣ 1447) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1447 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 11, 13, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1447 (hd : ¬ 4 ∣ 1447) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1447 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 1, 38, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1447 (hd : ¬ 4 ∣ 1447) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1447 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1447 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1447 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1447 hd, rep2_1447 hd, rep3_1447 hd⟩
private theorem rep1_1448 (hd : ¬ 4 ∣ 1448) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1448 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1448 (hd : ¬ 4 ∣ 1448) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1448 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1448 (hd : ¬ 4 ∣ 1448) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1448 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1448 (hd : ¬ 4 ∣ 1448) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1448 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1448 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1448 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1448 hd, rep2_1448 hd, rep3_1448 hd⟩
private theorem rep1_1449 (hd : ¬ 4 ∣ 1449) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1449 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 38, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1449 (hd : ¬ 4 ∣ 1449) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1449 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 38, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1449 (hd : ¬ 4 ∣ 1449) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1449 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 38, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1449 (hd : ¬ 4 ∣ 1449) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1449 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1449 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1449 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1449 hd, rep2_1449 hd, rep3_1449 hd⟩
private theorem rep1_1450 (hd : ¬ 4 ∣ 1450) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1450 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 2, 38, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1450 (hd : ¬ 4 ∣ 1450) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1450 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 1, 38, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1450 (hd : ¬ 4 ∣ 1450) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1450 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 11, 13, 34, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1450 (hd : ¬ 4 ∣ 1450) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1450 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1450 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1450 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1450 hd, rep2_1450 hd, rep3_1450 hd⟩
private theorem rep1_1451 (hd : ¬ 4 ∣ 1451) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1451 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 19, 19, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1451 (hd : ¬ 4 ∣ 1451) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1451 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 19, 19, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1451 (hd : ¬ 4 ∣ 1451) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1451 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 19, 19, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1451 (hd : ¬ 4 ∣ 1451) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1451 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1451 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1451 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1451 hd, rep2_1451 hd, rep3_1451 hd⟩
private theorem rep1_1452 (hd : ¬ 4 ∣ 1452) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1452 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1452 (hd : ¬ 4 ∣ 1452) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1452 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1452 (hd : ¬ 4 ∣ 1452) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1452 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1452 (hd : ¬ 4 ∣ 1452) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1452 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1452 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1452 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1452 hd, rep2_1452 hd, rep3_1452 hd⟩
private theorem rep1_1453 (hd : ¬ 4 ∣ 1453) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1453 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 8, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1453 (hd : ¬ 4 ∣ 1453) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1453 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 8, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1453 (hd : ¬ 4 ∣ 1453) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1453 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 2, 38, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1453 (hd : ¬ 4 ∣ 1453) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1453 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1453 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1453 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1453 hd, rep2_1453 hd, rep3_1453 hd⟩
private theorem rep1_1454 (hd : ¬ 4 ∣ 1454) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1454 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 18, 20, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1454 (hd : ¬ 4 ∣ 1454) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1454 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 18, 20, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1454 (hd : ¬ 4 ∣ 1454) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1454 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 18, 20, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1454 (hd : ¬ 4 ∣ 1454) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1454 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1454 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1454 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1454 hd, rep2_1454 hd, rep3_1454 hd⟩
private theorem rep1_1455 (hd : ¬ 4 ∣ 1455) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1455 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 3, 38, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1455 (hd : ¬ 4 ∣ 1455) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1455 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 3, 38, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1455 (hd : ¬ 4 ∣ 1455) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1455 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 3, 38, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1455 (hd : ¬ 4 ∣ 1455) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1455 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1455 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1455 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1455 hd, rep2_1455 hd, rep3_1455 hd⟩
private theorem rep1_1456 (hd : ¬ 4 ∣ 1456) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1456 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1456 (hd : ¬ 4 ∣ 1456) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1456 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1456 (hd : ¬ 4 ∣ 1456) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1456 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1456 (hd : ¬ 4 ∣ 1456) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1456 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1456 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1456 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1456 hd, rep2_1456 hd, rep3_1456 hd⟩
private theorem rep1_1457 (hd : ¬ 4 ∣ 1457) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1457 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 3, 38, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1457 (hd : ¬ 4 ∣ 1457) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1457 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 0, 2, 38, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1457 (hd : ¬ 4 ∣ 1457) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1457 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 18, 20, 27, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1457 (hd : ¬ 4 ∣ 1457) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1457 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1457 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1457 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1457 hd, rep2_1457 hd, rep3_1457 hd⟩
private theorem rep1_1458 (hd : ¬ 4 ∣ 1458) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1458 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1458 (hd : ¬ 4 ∣ 1458) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1458 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1458 (hd : ¬ 4 ∣ 1458) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1458 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1458 (hd : ¬ 4 ∣ 1458) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1458 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1458 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1458 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1458 hd, rep2_1458 hd, rep3_1458 hd⟩
private theorem rep1_1459 (hd : ¬ 4 ∣ 1459) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1459 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 27, 27, 1, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1459 (hd : ¬ 4 ∣ 1459) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1459 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 27, 27, 1, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1459 (hd : ¬ 4 ∣ 1459) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1459 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 27, 27, 1, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1459 (hd : ¬ 4 ∣ 1459) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1459 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1459 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1459 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1459 hd, rep2_1459 hd, rep3_1459 hd⟩
private theorem rep1_1460 (hd : ¬ 4 ∣ 1460) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1460 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1460 (hd : ¬ 4 ∣ 1460) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1460 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1460 (hd : ¬ 4 ∣ 1460) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1460 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1460 (hd : ¬ 4 ∣ 1460) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1460 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1460 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1460 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1460 hd, rep2_1460 hd, rep3_1460 hd⟩
private theorem rep1_1461 (hd : ¬ 4 ∣ 1461) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1461 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 10, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1461 (hd : ¬ 4 ∣ 1461) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1461 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 10, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1461 (hd : ¬ 4 ∣ 1461) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1461 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 10, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1461 (hd : ¬ 4 ∣ 1461) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1461 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1461 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1461 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1461 hd, rep2_1461 hd, rep3_1461 hd⟩
private theorem rep1_1462 (hd : ¬ 4 ∣ 1462) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1462 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 38, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1462 (hd : ¬ 4 ∣ 1462) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1462 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 38, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1462 (hd : ¬ 4 ∣ 1462) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1462 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 38, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1462 (hd : ¬ 4 ∣ 1462) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1462 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1462 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1462 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1462 hd, rep2_1462 hd, rep3_1462 hd⟩
private theorem rep1_1463 (hd : ¬ 4 ∣ 1463) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1463 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 17, 21, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1463 (hd : ¬ 4 ∣ 1463) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1463 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 17, 21, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1463 (hd : ¬ 4 ∣ 1463) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1463 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 3, 38, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1463 (hd : ¬ 4 ∣ 1463) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1463 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1463 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1463 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1463 hd, rep2_1463 hd, rep3_1463 hd⟩
private theorem rep1_1464 (hd : ¬ 4 ∣ 1464) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1464 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1464 (hd : ¬ 4 ∣ 1464) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1464 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1464 (hd : ¬ 4 ∣ 1464) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1464 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1464 (hd : ¬ 4 ∣ 1464) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1464 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1464 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1464 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1464 hd, rep2_1464 hd, rep3_1464 hd⟩
private theorem rep1_1465 (hd : ¬ 4 ∣ 1465) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1465 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 38, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1465 (hd : ¬ 4 ∣ 1465) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1465 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 38, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1465 (hd : ¬ 4 ∣ 1465) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1465 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 38, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1465 (hd : ¬ 4 ∣ 1465) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1465 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1465 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1465 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1465 hd, rep2_1465 hd, rep3_1465 hd⟩
private theorem rep1_1466 (hd : ¬ 4 ∣ 1466) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1466 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 12, 17, 32, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1466 (hd : ¬ 4 ∣ 1466) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1466 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 3, 38, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1466 (hd : ¬ 4 ∣ 1466) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1466 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 15, 21, 28, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1466 (hd : ¬ 4 ∣ 1466) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1466 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1466 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1466 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1466 hd, rep2_1466 hd, rep3_1466 hd⟩
private theorem rep1_1467 (hd : ¬ 4 ∣ 1467) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1467 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1467 (hd : ¬ 4 ∣ 1467) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1467 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1467 (hd : ¬ 4 ∣ 1467) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1467 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1467 (hd : ¬ 4 ∣ 1467) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1467 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1467 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1467 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1467 hd, rep2_1467 hd, rep3_1467 hd⟩
private theorem rep1_1468 (hd : ¬ 4 ∣ 1468) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1468 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1468 (hd : ¬ 4 ∣ 1468) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1468 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1468 (hd : ¬ 4 ∣ 1468) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1468 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1468 (hd : ¬ 4 ∣ 1468) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1468 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1468 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1468 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1468 hd, rep2_1468 hd, rep3_1468 hd⟩
private theorem rep1_1469 (hd : ¬ 4 ∣ 1469) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1469 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 20, 27, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1469 (hd : ¬ 4 ∣ 1469) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1469 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 8, 10, 36, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1469 (hd : ¬ 4 ∣ 1469) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1469 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 0, 4, 38, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1469 (hd : ¬ 4 ∣ 1469) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1469 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1469 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1469 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1469 hd, rep2_1469 hd, rep3_1469 hd⟩
private theorem rep1_1470 (hd : ¬ 4 ∣ 1470) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1470 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 4, 38, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1470 (hd : ¬ 4 ∣ 1470) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1470 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1470 (hd : ¬ 4 ∣ 1470) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1470 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1470 (hd : ¬ 4 ∣ 1470) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1470 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1470 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1470 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1470 hd, rep2_1470 hd, rep3_1470 hd⟩
private theorem rep1_1471 (hd : ¬ 4 ∣ 1471) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1471 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 25, 26, 13, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1471 (hd : ¬ 4 ∣ 1471) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1471 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 7, 7, 37, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1471 (hd : ¬ 4 ∣ 1471) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1471 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 25, 29, 1, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1471 (hd : ¬ 4 ∣ 1471) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1471 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1471 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1471 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1471 hd, rep2_1471 hd, rep3_1471 hd⟩
private theorem rep1_1472 (hd : ¬ 4 ∣ 1472) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1472 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1472 (hd : ¬ 4 ∣ 1472) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1472 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1472 (hd : ¬ 4 ∣ 1472) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1472 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1472 (hd : ¬ 4 ∣ 1472) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1472 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1472 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1472 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1472 hd, rep2_1472 hd, rep3_1472 hd⟩
private theorem rep1_1473 (hd : ¬ 4 ∣ 1473) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1473 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 16, 16, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1473 (hd : ¬ 4 ∣ 1473) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1473 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 16, 16, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1473 (hd : ¬ 4 ∣ 1473) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1473 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 16, 16, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1473 (hd : ¬ 4 ∣ 1473) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1473 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1473 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1473 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1473 hd, rep2_1473 hd, rep3_1473 hd⟩
private theorem rep1_1474 (hd : ¬ 4 ∣ 1474) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1474 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1474 (hd : ¬ 4 ∣ 1474) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1474 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1474 (hd : ¬ 4 ∣ 1474) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1474 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1474 (hd : ¬ 4 ∣ 1474) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1474 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1474 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1474 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1474 hd, rep2_1474 hd, rep3_1474 hd⟩
private theorem rep1_1475 (hd : ¬ 4 ∣ 1475) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1475 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 25, 25, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1475 (hd : ¬ 4 ∣ 1475) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1475 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 25, 25, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1475 (hd : ¬ 4 ∣ 1475) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1475 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 25, 25, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1475 (hd : ¬ 4 ∣ 1475) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1475 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1475 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1475 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1475 hd, rep2_1475 hd, rep3_1475 hd⟩
private theorem rep1_1476 (hd : ¬ 4 ∣ 1476) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1476 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1476 (hd : ¬ 4 ∣ 1476) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1476 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1476 (hd : ¬ 4 ∣ 1476) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1476 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1476 (hd : ¬ 4 ∣ 1476) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1476 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1476 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1476 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1476 hd, rep2_1476 hd, rep3_1476 hd⟩
private theorem rep1_1477 (hd : ¬ 4 ∣ 1477) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1477 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1477 (hd : ¬ 4 ∣ 1477) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1477 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1477 (hd : ¬ 4 ∣ 1477) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1477 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 4, 38, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1477 (hd : ¬ 4 ∣ 1477) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1477 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1477 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1477 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1477 hd, rep2_1477 hd, rep3_1477 hd⟩
private theorem rep1_1478 (hd : ¬ 4 ∣ 1478) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1478 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 17, 17, 30, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1478 (hd : ¬ 4 ∣ 1478) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1478 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 17, 17, 30, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1478 (hd : ¬ 4 ∣ 1478) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1478 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 17, 17, 30, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1478 (hd : ¬ 4 ∣ 1478) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1478 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1478 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1478 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1478 hd, rep2_1478 hd, rep3_1478 hd⟩
private theorem rep1_1479 (hd : ¬ 4 ∣ 1479) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1479 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 5, 38, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1479 (hd : ¬ 4 ∣ 1479) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1479 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 5, 38, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1479 (hd : ¬ 4 ∣ 1479) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1479 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 5, 38, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1479 (hd : ¬ 4 ∣ 1479) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1479 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1479 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1479 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1479 hd, rep2_1479 hd, rep3_1479 hd⟩
private theorem rep1_1480 (hd : ¬ 4 ∣ 1480) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1480 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1480 (hd : ¬ 4 ∣ 1480) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1480 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1480 (hd : ¬ 4 ∣ 1480) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1480 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1480 (hd : ¬ 4 ∣ 1480) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1480 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1480 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1480 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1480 hd, rep2_1480 hd, rep3_1480 hd⟩
private theorem rep1_1481 (hd : ¬ 4 ∣ 1481) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1481 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 14, 14, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1481 (hd : ¬ 4 ∣ 1481) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1481 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 14, 14, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1481 (hd : ¬ 4 ∣ 1481) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1481 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 14, 14, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1481 (hd : ¬ 4 ∣ 1481) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1481 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1481 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1481 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1481 hd, rep2_1481 hd, rep3_1481 hd⟩
private theorem rep1_1482 (hd : ¬ 4 ∣ 1482) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1482 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 12, 19, 31, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1482 (hd : ¬ 4 ∣ 1482) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1482 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 17, 17, 30, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1482 (hd : ¬ 4 ∣ 1482) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1482 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 14, 33, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1482 (hd : ¬ 4 ∣ 1482) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1482 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1482 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1482 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1482 hd, rep2_1482 hd, rep3_1482 hd⟩
private theorem rep1_1483 (hd : ¬ 4 ∣ 1483) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1483 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 27, 27, 5, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1483 (hd : ¬ 4 ∣ 1483) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1483 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 27, 27, 5, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1483 (hd : ¬ 4 ∣ 1483) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1483 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 27, 27, 5, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1483 (hd : ¬ 4 ∣ 1483) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1483 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1483 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1483 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1483 hd, rep2_1483 hd, rep3_1483 hd⟩
private theorem rep1_1484 (hd : ¬ 4 ∣ 1484) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1484 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1484 (hd : ¬ 4 ∣ 1484) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1484 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1484 (hd : ¬ 4 ∣ 1484) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1484 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1484 (hd : ¬ 4 ∣ 1484) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1484 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1484 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1484 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1484 hd, rep2_1484 hd, rep3_1484 hd⟩
private theorem rep1_1485 (hd : ¬ 4 ∣ 1485) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1485 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 8, 11, 36, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1485 (hd : ¬ 4 ∣ 1485) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1485 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 14, 14, 33, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1485 (hd : ¬ 4 ∣ 1485) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1485 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 14, 18, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1485 (hd : ¬ 4 ∣ 1485) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1485 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1485 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1485 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1485 hd, rep2_1485 hd, rep3_1485 hd⟩
private theorem rep1_1486 (hd : ¬ 4 ∣ 1486) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1486 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 5, 38, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1486 (hd : ¬ 4 ∣ 1486) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1486 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 26, 28, 5, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1486 (hd : ¬ 4 ∣ 1486) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1486 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 26, 28, 5, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1486 (hd : ¬ 4 ∣ 1486) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1486 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1486 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1486 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1486 hd, rep2_1486 hd, rep3_1486 hd⟩
private theorem rep1_1487 (hd : ¬ 4 ∣ 1487) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1487 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 26, 27, 9, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1487 (hd : ¬ 4 ∣ 1487) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1487 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 23, 27, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1487 (hd : ¬ 4 ∣ 1487) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1487 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 13, 15, 33, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1487 (hd : ¬ 4 ∣ 1487) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1487 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1487 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1487 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1487 hd, rep2_1487 hd, rep3_1487 hd⟩
private theorem rep1_1488 (hd : ¬ 4 ∣ 1488) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1488 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1488 (hd : ¬ 4 ∣ 1488) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1488 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1488 (hd : ¬ 4 ∣ 1488) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1488 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1488 (hd : ¬ 4 ∣ 1488) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1488 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1488 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1488 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1488 hd, rep2_1488 hd, rep3_1488 hd⟩
private theorem rep1_1489 (hd : ¬ 4 ∣ 1489) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1489 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 18, 18, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1489 (hd : ¬ 4 ∣ 1489) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1489 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 18, 18, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1489 (hd : ¬ 4 ∣ 1489) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1489 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 18, 18, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1489 (hd : ¬ 4 ∣ 1489) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1489 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1489 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1489 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1489 hd, rep2_1489 hd, rep3_1489 hd⟩
private theorem rep1_1490 (hd : ¬ 4 ∣ 1490) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1490 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 6, 9, 37, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1490 (hd : ¬ 4 ∣ 1490) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1490 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 15, 19, 30, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1490 (hd : ¬ 4 ∣ 1490) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1490 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 18, 18, 29, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1490 (hd : ¬ 4 ∣ 1490) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1490 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1490 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1490 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1490 hd, rep2_1490 hd, rep3_1490 hd⟩
private theorem rep1_1491 (hd : ¬ 4 ∣ 1491) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1491 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 11, 12, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1491 (hd : ¬ 4 ∣ 1491) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1491 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 5, 9, 37, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1491 (hd : ¬ 4 ∣ 1491) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1491 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 13, 17, 32, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1491 (hd : ¬ 4 ∣ 1491) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1491 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1491 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1491 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1491 hd, rep2_1491 hd, rep3_1491 hd⟩
private theorem rep1_1492 (hd : ¬ 4 ∣ 1492) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1492 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1492 (hd : ¬ 4 ∣ 1492) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1492 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1492 (hd : ¬ 4 ∣ 1492) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1492 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1492 (hd : ¬ 4 ∣ 1492) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1492 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1492 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1492 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1492 hd, rep2_1492 hd, rep3_1492 hd⟩
private theorem rep1_1493 (hd : ¬ 4 ∣ 1493) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1493 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 6, 38, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1493 (hd : ¬ 4 ∣ 1493) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1493 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 12, 16, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1493 (hd : ¬ 4 ∣ 1493) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1493 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 12, 16, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1493 (hd : ¬ 4 ∣ 1493) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1493 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1493 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1493 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1493 hd, rep2_1493 hd, rep3_1493 hd⟩
private theorem rep1_1494 (hd : ¬ 4 ∣ 1494) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1494 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 38, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1494 (hd : ¬ 4 ∣ 1494) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1494 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 38, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1494 (hd : ¬ 4 ∣ 1494) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1494 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 38, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1494 (hd : ¬ 4 ∣ 1494) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1494 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1494 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1494 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1494 hd, rep2_1494 hd, rep3_1494 hd⟩
private theorem rep1_1495 (hd : ¬ 4 ∣ 1495) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1495 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 25, 29, 5, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1495 (hd : ¬ 4 ∣ 1495) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1495 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 25, 29, 5, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1495 (hd : ¬ 4 ∣ 1495) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1495 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 5, 38, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1495 (hd : ¬ 4 ∣ 1495) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1495 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1495 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1495 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1495 hd, rep2_1495 hd, rep3_1495 hd⟩
private theorem rep1_1496 (hd : ¬ 4 ∣ 1496) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1496 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1496 (hd : ¬ 4 ∣ 1496) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1496 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1496 (hd : ¬ 4 ∣ 1496) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1496 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1496 (hd : ¬ 4 ∣ 1496) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1496 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1496 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1496 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1496 hd, rep2_1496 hd, rep3_1496 hd⟩
private theorem rep1_1497 (hd : ¬ 4 ∣ 1497) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1497 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1497 (hd : ¬ 4 ∣ 1497) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1497 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1497 (hd : ¬ 4 ∣ 1497) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1497 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 37, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1497 (hd : ¬ 4 ∣ 1497) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1497 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1497 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1497 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1497 hd, rep2_1497 hd, rep3_1497 hd⟩
private theorem rep1_1498 (hd : ¬ 4 ∣ 1498) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1498 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 22, 23, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1498 (hd : ¬ 4 ∣ 1498) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1498 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 5, 38, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1498 (hd : ¬ 4 ∣ 1498) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1498 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 8, 37, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1498 (hd : ¬ 4 ∣ 1498) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1498 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1498 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1498 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1498 hd, rep2_1498 hd, rep3_1498 hd⟩
private theorem rep1_1499 (hd : ¬ 4 ∣ 1499) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1499 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 23, 23, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1499 (hd : ¬ 4 ∣ 1499) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1499 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 23, 23, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1499 (hd : ¬ 4 ∣ 1499) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1499 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 23, 23, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1499 (hd : ¬ 4 ∣ 1499) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1499 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1499 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1499 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1499 hd, rep2_1499 hd, rep3_1499 hd⟩
private theorem rep1_1500 (hd : ¬ 4 ∣ 1500) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1500 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1500 (hd : ¬ 4 ∣ 1500) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1500 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1500 (hd : ¬ 4 ∣ 1500) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1500 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1500 (hd : ¬ 4 ∣ 1500) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1500 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1500 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1500 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1500 hd, rep2_1500 hd, rep3_1500 hd⟩

private theorem block_1351_1375 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1375) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_1351 h0
  · exact exists_1352 h0
  · exact exists_1353 h0
  · exact exists_1354 h0
  · exact exists_1355 h0
  · exact exists_1356 h0
  · exact exists_1357 h0
  · exact exists_1358 h0
  · exact exists_1359 h0
  · exact exists_1360 h0
  · exact exists_1361 h0
  · exact exists_1362 h0
  · exact exists_1363 h0
  · exact exists_1364 h0
  · exact exists_1365 h0
  · exact exists_1366 h0
  · exact exists_1367 h0
  · exact exists_1368 h0
  · exact exists_1369 h0
  · exact exists_1370 h0
  · exact exists_1371 h0
  · exact exists_1372 h0
  · exact exists_1373 h0
  · exact exists_1374 h0
  · exact exists_1375 h0
private theorem block_1376_1400 (n : ℕ) (hlo : 1376 ≤ n) (hhi : n ≤ 1400) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_1376 h0
  · exact exists_1377 h0
  · exact exists_1378 h0
  · exact exists_1379 h0
  · exact exists_1380 h0
  · exact exists_1381 h0
  · exact exists_1382 h0
  · exact exists_1383 h0
  · exact exists_1384 h0
  · exact exists_1385 h0
  · exact exists_1386 h0
  · exact exists_1387 h0
  · exact exists_1388 h0
  · exact exists_1389 h0
  · exact exists_1390 h0
  · exact exists_1391 h0
  · exact exists_1392 h0
  · exact exists_1393 h0
  · exact exists_1394 h0
  · exact exists_1395 h0
  · exact exists_1396 h0
  · exact exists_1397 h0
  · exact exists_1398 h0
  · exact exists_1399 h0
  · exact exists_1400 h0
private theorem block_1401_1425 (n : ℕ) (hlo : 1401 ≤ n) (hhi : n ≤ 1425) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_1401 h0
  · exact exists_1402 h0
  · exact exists_1403 h0
  · exact exists_1404 h0
  · exact exists_1405 h0
  · exact exists_1406 h0
  · exact exists_1407 h0
  · exact exists_1408 h0
  · exact exists_1409 h0
  · exact exists_1410 h0
  · exact exists_1411 h0
  · exact exists_1412 h0
  · exact exists_1413 h0
  · exact exists_1414 h0
  · exact exists_1415 h0
  · exact exists_1416 h0
  · exact exists_1417 h0
  · exact exists_1418 h0
  · exact exists_1419 h0
  · exact exists_1420 h0
  · exact exists_1421 h0
  · exact exists_1422 h0
  · exact exists_1423 h0
  · exact exists_1424 h0
  · exact exists_1425 h0
private theorem block_1426_1450 (n : ℕ) (hlo : 1426 ≤ n) (hhi : n ≤ 1450) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_1426 h0
  · exact exists_1427 h0
  · exact exists_1428 h0
  · exact exists_1429 h0
  · exact exists_1430 h0
  · exact exists_1431 h0
  · exact exists_1432 h0
  · exact exists_1433 h0
  · exact exists_1434 h0
  · exact exists_1435 h0
  · exact exists_1436 h0
  · exact exists_1437 h0
  · exact exists_1438 h0
  · exact exists_1439 h0
  · exact exists_1440 h0
  · exact exists_1441 h0
  · exact exists_1442 h0
  · exact exists_1443 h0
  · exact exists_1444 h0
  · exact exists_1445 h0
  · exact exists_1446 h0
  · exact exists_1447 h0
  · exact exists_1448 h0
  · exact exists_1449 h0
  · exact exists_1450 h0
private theorem block_1451_1475 (n : ℕ) (hlo : 1451 ≤ n) (hhi : n ≤ 1475) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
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
private theorem block_1476_1500 (n : ℕ) (hlo : 1476 ≤ n) (hhi : n ≤ 1500) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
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

private theorem of_range (n : ℕ) (hlo : 1351 ≤ n) (hN : n ≤ 1500) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  rcases Nat.lt_or_ge n 1376 with h1376 | h1376
  · exact block_1351_1375 n hlo (Nat.lt_succ_iff.mp h1376) h0
  rcases Nat.lt_or_ge n 1401 with h1401 | h1401
  · exact block_1376_1400 n h1376 (Nat.lt_succ_iff.mp h1401) h0
  rcases Nat.lt_or_ge n 1426 with h1426 | h1426
  · exact block_1401_1425 n h1401 (Nat.lt_succ_iff.mp h1426) h0
  rcases Nat.lt_or_ge n 1451 with h1451 | h1451
  · exact block_1426_1450 n h1426 (Nat.lt_succ_iff.mp h1451) h0
  rcases Nat.lt_or_ge n 1476 with h1476 | h1476
  · exact block_1451_1475 n h1451 (Nat.lt_succ_iff.mp h1476) h0
  exact block_1476_1500 n h1476 hN h0

def H1 : Prop := ∀ n : ℕ, 1350 < n → n ≤ 1500 → ¬ 4 ∣ n → (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j))

def H2 : Prop := ∀ n : ℕ, 1500 < n → ¬ 4 ∣ n → (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j))

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1351 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a284343_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1500
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a284343_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
