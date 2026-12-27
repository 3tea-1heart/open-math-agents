import OMAReductions.R_oeis_a255472_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a255472.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1500 (cases in [1351, 1500]). -/

namespace OMA.R_oeis_a255472_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a255472

private theorem exists_1351 :
    3 < 1351 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1351 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2689, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1352 :
    3 < 1352 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1352 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2699, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1353 :
    3 < 1353 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1353 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2699, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1354 :
    3 < 1354 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1354 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2677, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1355 :
    3 < 1355 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1355 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2707, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1356 :
    3 < 1356 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1356 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2707, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1357 :
    3 < 1357 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1357 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2707, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1358 :
    3 < 1358 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1358 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2713, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1359 :
    3 < 1359 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1359 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2713, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1360 :
    3 < 1360 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1360 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2713, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1361 :
    3 < 1361 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1361 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2711, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1362 :
    3 < 1362 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1362 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2719, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1363 :
    3 < 1363 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1363 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2719, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1364 :
    3 < 1364 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1364 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2711, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1365 :
    3 < 1365 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1365 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2719, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1366 :
    3 < 1366 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1366 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2719, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1367 :
    3 < 1367 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1367 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2729, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1368 :
    3 < 1368 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1368 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2731, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1369 :
    3 < 1369 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1369 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2731, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1370 :
    3 < 1370 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1370 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2729, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1371 :
    3 < 1371 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1371 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2731, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1372 :
    3 < 1372 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1372 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2731, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1373 :
    3 < 1373 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1373 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2741, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1374 :
    3 < 1374 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1374 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2741, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1375 :
    3 < 1375 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1375 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2719, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1376 :
    3 < 1376 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1376 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2741, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1377 :
    3 < 1377 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1377 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2749, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1378 :
    3 < 1378 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1378 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2749, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1379 :
    3 < 1379 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1379 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2753, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1380 :
    3 < 1380 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1380 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2753, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1381 :
    3 < 1381 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1381 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2749, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1382 :
    3 < 1382 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1382 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2753, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1383 :
    3 < 1383 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1383 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2753, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1384 :
    3 < 1384 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1384 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 2731, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1385 :
    3 < 1385 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1385 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2753, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1386 :
    3 < 1386 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1386 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2767, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1387 :
    3 < 1387 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1387 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2767, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1388 :
    3 < 1388 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1388 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 2753, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1389 :
    3 < 1389 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1389 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2767, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1390 :
    3 < 1390 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1390 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2767, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1391 :
    3 < 1391 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1391 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2777, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1392 :
    3 < 1392 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1392 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2777, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1393 :
    3 < 1393 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1393 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 2749, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1394 :
    3 < 1394 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1394 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2777, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1395 :
    3 < 1395 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1395 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2777, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1396 :
    3 < 1396 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1396 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨61, 2731, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1397 :
    3 < 1397 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1397 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2791, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1398 :
    3 < 1398 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1398 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2791, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1399 :
    3 < 1399 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1399 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2791, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1400 :
    3 < 1400 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1400 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2797, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1401 :
    3 < 1401 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1401 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2797, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1402 :
    3 < 1402 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1402 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2797, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1403 :
    3 < 1403 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1403 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2801, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1404 :
    3 < 1404 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1404 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2803, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1405 :
    3 < 1405 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1405 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2803, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1406 :
    3 < 1406 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1406 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2801, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1407 :
    3 < 1407 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1407 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2803, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1408 :
    3 < 1408 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1408 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2803, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1409 :
    3 < 1409 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1409 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2801, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1410 :
    3 < 1410 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1410 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2803, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1411 :
    3 < 1411 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1411 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2791, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1412 :
    3 < 1412 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1412 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2819, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1413 :
    3 < 1413 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1413 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2819, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1414 :
    3 < 1414 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1414 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2797, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1415 :
    3 < 1415 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1415 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2819, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1416 :
    3 < 1416 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1416 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2819, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1417 :
    3 < 1417 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1417 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2803, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1418 :
    3 < 1418 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1418 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2819, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1419 :
    3 < 1419 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1419 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2833, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1420 :
    3 < 1420 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1420 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2837, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1421 :
    3 < 1421 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1421 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2837, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1422 :
    3 < 1422 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1422 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2837, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1423 :
    3 < 1423 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1423 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2833, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1424 :
    3 < 1424 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1424 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2843, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1425 :
    3 < 1425 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1425 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2843, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1426 :
    3 < 1426 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1426 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨61, 2791, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1427 :
    3 < 1427 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1427 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2851, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1428 :
    3 < 1428 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1428 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2851, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1429 :
    3 < 1429 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1429 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2851, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1430 :
    3 < 1430 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1430 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2843, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1431 :
    3 < 1431 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1431 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2857, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1432 :
    3 < 1432 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1432 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2857, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1433 :
    3 < 1433 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1433 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2861, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1434 :
    3 < 1434 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1434 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2861, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1435 :
    3 < 1435 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1435 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2857, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1436 :
    3 < 1436 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1436 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2861, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1437 :
    3 < 1437 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1437 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2861, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1438 :
    3 < 1438 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1438 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨73, 2803, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1439 :
    3 < 1439 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1439 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2861, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1440 :
    3 < 1440 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1440 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 2857, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1441 :
    3 < 1441 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1441 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2851, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1442 :
    3 < 1442 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1442 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2879, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1443 :
    3 < 1443 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1443 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2879, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1444 :
    3 < 1444 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1444 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2857, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1445 :
    3 < 1445 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1445 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2879, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1446 :
    3 < 1446 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1446 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2887, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1447 :
    3 < 1447 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1447 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2887, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1448 :
    3 < 1448 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1448 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2879, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1449 :
    3 < 1449 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1449 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2887, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1450 :
    3 < 1450 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1450 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2897, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1451 :
    3 < 1451 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1451 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2897, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1452 :
    3 < 1452 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1452 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2897, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1453 :
    3 < 1453 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1453 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2903, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1454 :
    3 < 1454 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1454 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2903, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1455 :
    3 < 1455 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1455 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2903, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1456 :
    3 < 1456 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1456 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨61, 2851, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1457 :
    3 < 1457 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1457 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2909, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1458 :
    3 < 1458 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1458 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2909, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1459 :
    3 < 1459 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1459 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2887, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1460 :
    3 < 1460 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1460 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2909, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1461 :
    3 < 1461 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1461 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2917, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1462 :
    3 < 1462 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1462 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2917, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1463 :
    3 < 1463 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1463 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2909, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1464 :
    3 < 1464 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1464 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2917, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1465 :
    3 < 1465 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1465 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2917, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1466 :
    3 < 1466 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1466 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2927, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1467 :
    3 < 1467 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1467 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2927, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1468 :
    3 < 1468 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1468 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨103, 2833, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1469 :
    3 < 1469 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1469 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2927, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1470 :
    3 < 1470 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1470 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2927, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1471 :
    3 < 1471 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1471 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨151, 2791, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1472 :
    3 < 1472 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1472 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2939, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1473 :
    3 < 1473 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1473 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2939, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1474 :
    3 < 1474 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1474 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2917, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1475 :
    3 < 1475 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1475 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2939, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1476 :
    3 < 1476 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1476 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2939, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1477 :
    3 < 1477 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1477 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 2917, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1478 :
    3 < 1478 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1478 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2939, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1479 :
    3 < 1479 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1479 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2953, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1480 :
    3 < 1480 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1480 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2957, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1481 :
    3 < 1481 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1481 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2957, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1482 :
    3 < 1482 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1482 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2957, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1483 :
    3 < 1483 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1483 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2963, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1484 :
    3 < 1484 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1484 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2963, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1485 :
    3 < 1485 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1485 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2963, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1486 :
    3 < 1486 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1486 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨181, 2791, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1487 :
    3 < 1487 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1487 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2969, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1488 :
    3 < 1488 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1488 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2971, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1489 :
    3 < 1489 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1489 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2971, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1490 :
    3 < 1490 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1490 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2969, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1491 :
    3 < 1491 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1491 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2971, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1492 :
    3 < 1492 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1492 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2971, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1493 :
    3 < 1493 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1493 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2969, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1494 :
    3 < 1494 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1494 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2971, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1495 :
    3 < 1495 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1495 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 2953, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1496 :
    3 < 1496 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1496 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 2969, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1497 :
    3 < 1497 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1497 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 2971, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1498 :
    3 < 1498 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1498 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨193, 2803, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1499 :
    3 < 1499 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1499 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨41, 2957, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1500 :
    3 < 1500 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1500 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2969, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩

private theorem block_1351_1375 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1375) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
  interval_cases n
  · exact exists_1351
  · exact exists_1352
  · exact exists_1353
  · exact exists_1354
  · exact exists_1355
  · exact exists_1356
  · exact exists_1357
  · exact exists_1358
  · exact exists_1359
  · exact exists_1360
  · exact exists_1361
  · exact exists_1362
  · exact exists_1363
  · exact exists_1364
  · exact exists_1365
  · exact exists_1366
  · exact exists_1367
  · exact exists_1368
  · exact exists_1369
  · exact exists_1370
  · exact exists_1371
  · exact exists_1372
  · exact exists_1373
  · exact exists_1374
  · exact exists_1375
private theorem block_1376_1400 (n : ℕ) (hlo : 1376 ≤ n) (hhi : n ≤ 1400) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
  interval_cases n
  · exact exists_1376
  · exact exists_1377
  · exact exists_1378
  · exact exists_1379
  · exact exists_1380
  · exact exists_1381
  · exact exists_1382
  · exact exists_1383
  · exact exists_1384
  · exact exists_1385
  · exact exists_1386
  · exact exists_1387
  · exact exists_1388
  · exact exists_1389
  · exact exists_1390
  · exact exists_1391
  · exact exists_1392
  · exact exists_1393
  · exact exists_1394
  · exact exists_1395
  · exact exists_1396
  · exact exists_1397
  · exact exists_1398
  · exact exists_1399
  · exact exists_1400
private theorem block_1401_1425 (n : ℕ) (hlo : 1401 ≤ n) (hhi : n ≤ 1425) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
  interval_cases n
  · exact exists_1401
  · exact exists_1402
  · exact exists_1403
  · exact exists_1404
  · exact exists_1405
  · exact exists_1406
  · exact exists_1407
  · exact exists_1408
  · exact exists_1409
  · exact exists_1410
  · exact exists_1411
  · exact exists_1412
  · exact exists_1413
  · exact exists_1414
  · exact exists_1415
  · exact exists_1416
  · exact exists_1417
  · exact exists_1418
  · exact exists_1419
  · exact exists_1420
  · exact exists_1421
  · exact exists_1422
  · exact exists_1423
  · exact exists_1424
  · exact exists_1425
private theorem block_1426_1450 (n : ℕ) (hlo : 1426 ≤ n) (hhi : n ≤ 1450) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
  interval_cases n
  · exact exists_1426
  · exact exists_1427
  · exact exists_1428
  · exact exists_1429
  · exact exists_1430
  · exact exists_1431
  · exact exists_1432
  · exact exists_1433
  · exact exists_1434
  · exact exists_1435
  · exact exists_1436
  · exact exists_1437
  · exact exists_1438
  · exact exists_1439
  · exact exists_1440
  · exact exists_1441
  · exact exists_1442
  · exact exists_1443
  · exact exists_1444
  · exact exists_1445
  · exact exists_1446
  · exact exists_1447
  · exact exists_1448
  · exact exists_1449
  · exact exists_1450
private theorem block_1451_1475 (n : ℕ) (hlo : 1451 ≤ n) (hhi : n ≤ 1475) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
  interval_cases n
  · exact exists_1451
  · exact exists_1452
  · exact exists_1453
  · exact exists_1454
  · exact exists_1455
  · exact exists_1456
  · exact exists_1457
  · exact exists_1458
  · exact exists_1459
  · exact exists_1460
  · exact exists_1461
  · exact exists_1462
  · exact exists_1463
  · exact exists_1464
  · exact exists_1465
  · exact exists_1466
  · exact exists_1467
  · exact exists_1468
  · exact exists_1469
  · exact exists_1470
  · exact exists_1471
  · exact exists_1472
  · exact exists_1473
  · exact exists_1474
  · exact exists_1475
private theorem block_1476_1500 (n : ℕ) (hlo : 1476 ≤ n) (hhi : n ≤ 1500) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
  interval_cases n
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
  · exact exists_1496
  · exact exists_1497
  · exact exists_1498
  · exact exists_1499
  · exact exists_1500

private theorem of_range (n : ℕ) (hlo : 1351 ≤ n) (hN : n ≤ 1500) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
  rcases Nat.lt_or_ge n 1376 with h1376 | h1376
  · exact block_1351_1375 n hlo (Nat.lt_succ_iff.mp h1376)
  rcases Nat.lt_or_ge n 1401 with h1401 | h1401
  · exact block_1376_1400 n h1376 (Nat.lt_succ_iff.mp h1401)
  rcases Nat.lt_or_ge n 1426 with h1426 | h1426
  · exact block_1401_1425 n h1401 (Nat.lt_succ_iff.mp h1426)
  rcases Nat.lt_or_ge n 1451 with h1451 | h1451
  · exact block_1426_1450 n h1426 (Nat.lt_succ_iff.mp h1451)
  rcases Nat.lt_or_ge n 1476 with h1476 | h1476
  · exact block_1451_1475 n h1451 (Nat.lt_succ_iff.mp h1476)
  exact block_1476_1500 n h1476 hN

def H1 : Prop := ∀ n : ℕ, 1350 < n → n ≤ 1500 → 3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q)

def H2 : Prop := ∀ n : ℕ, 1500 < n → 3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1351 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a255472_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1500
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a255472_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
