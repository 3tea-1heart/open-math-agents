import OMAReductions.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a232109.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 1533 (cases in [1384, 1533]). -/

namespace OMA.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1384 (hnp : ¬ (3 * 1384 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1384 ∧ (6 * k + 5).Prime ∧ (3 * 1384 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1385 (hnp : ¬ (3 * 1385 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1385 ∧ (6 * k + 5).Prime ∧ (3 * 1385 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1386 (hnp : ¬ (3 * 1386 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1386 ∧ (6 * k + 5).Prime ∧ (3 * 1386 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1387 (hnp : ¬ (3 * 1387 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1387 ∧ (6 * k + 5).Prime ∧ (3 * 1387 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1388 (hnp : ¬ (3 * 1388 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1388 ∧ (6 * k + 5).Prime ∧ (3 * 1388 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1389 (hnp : ¬ (3 * 1389 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1389 ∧ (6 * k + 5).Prime ∧ (3 * 1389 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 (hnp : ¬ (3 * 1390 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1390 ∧ (6 * k + 5).Prime ∧ (3 * 1390 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1391 (hnp : ¬ (3 * 1391 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1391 ∧ (6 * k + 5).Prime ∧ (3 * 1391 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1392 (hnp : ¬ (3 * 1392 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1392 ∧ (6 * k + 5).Prime ∧ (3 * 1392 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1393 (hnp : ¬ (3 * 1393 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1393 ∧ (6 * k + 5).Prime ∧ (3 * 1393 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 (hnp : ¬ (3 * 1394 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1394 ∧ (6 * k + 5).Prime ∧ (3 * 1394 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1395 (hnp : ¬ (3 * 1395 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1395 ∧ (6 * k + 5).Prime ∧ (3 * 1395 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1396 (hnp : ¬ (3 * 1396 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1396 ∧ (6 * k + 5).Prime ∧ (3 * 1396 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1397 (hnp : ¬ (3 * 1397 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1397 ∧ (6 * k + 5).Prime ∧ (3 * 1397 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1398 (hnp : ¬ (3 * 1398 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1398 ∧ (6 * k + 5).Prime ∧ (3 * 1398 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1399 (hnp : ¬ (3 * 1399 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1399 ∧ (6 * k + 5).Prime ∧ (3 * 1399 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 (hnp : ¬ (3 * 1400 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1400 ∧ (6 * k + 5).Prime ∧ (3 * 1400 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1401 (hnp : ¬ (3 * 1401 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1401 ∧ (6 * k + 5).Prime ∧ (3 * 1401 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 (hnp : ¬ (3 * 1402 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1402 ∧ (6 * k + 5).Prime ∧ (3 * 1402 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1403 (hnp : ¬ (3 * 1403 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1403 ∧ (6 * k + 5).Prime ∧ (3 * 1403 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1404 (hnp : ¬ (3 * 1404 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1404 ∧ (6 * k + 5).Prime ∧ (3 * 1404 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1405 (hnp : ¬ (3 * 1405 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1405 ∧ (6 * k + 5).Prime ∧ (3 * 1405 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1406 (hnp : ¬ (3 * 1406 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1406 ∧ (6 * k + 5).Prime ∧ (3 * 1406 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1407 (hnp : ¬ (3 * 1407 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1407 ∧ (6 * k + 5).Prime ∧ (3 * 1407 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 (hnp : ¬ (3 * 1408 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1408 ∧ (6 * k + 5).Prime ∧ (3 * 1408 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1409 (hnp : ¬ (3 * 1409 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1409 ∧ (6 * k + 5).Prime ∧ (3 * 1409 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 (hnp : ¬ (3 * 1410 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1410 ∧ (6 * k + 5).Prime ∧ (3 * 1410 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1411 (hnp : ¬ (3 * 1411 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1411 ∧ (6 * k + 5).Prime ∧ (3 * 1411 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 (hnp : ¬ (3 * 1412 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1412 ∧ (6 * k + 5).Prime ∧ (3 * 1412 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1413 (hnp : ¬ (3 * 1413 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1413 ∧ (6 * k + 5).Prime ∧ (3 * 1413 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1414 (hnp : ¬ (3 * 1414 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1414 ∧ (6 * k + 5).Prime ∧ (3 * 1414 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1415 (hnp : ¬ (3 * 1415 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1415 ∧ (6 * k + 5).Prime ∧ (3 * 1415 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 (hnp : ¬ (3 * 1416 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1416 ∧ (6 * k + 5).Prime ∧ (3 * 1416 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1417 (hnp : ¬ (3 * 1417 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1417 ∧ (6 * k + 5).Prime ∧ (3 * 1417 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1418 (hnp : ¬ (3 * 1418 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1418 ∧ (6 * k + 5).Prime ∧ (3 * 1418 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1419 (hnp : ¬ (3 * 1419 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1419 ∧ (6 * k + 5).Prime ∧ (3 * 1419 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1420 (hnp : ¬ (3 * 1420 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1420 ∧ (6 * k + 5).Prime ∧ (3 * 1420 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1421 (hnp : ¬ (3 * 1421 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1421 ∧ (6 * k + 5).Prime ∧ (3 * 1421 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1422 (hnp : ¬ (3 * 1422 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1422 ∧ (6 * k + 5).Prime ∧ (3 * 1422 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1423 (hnp : ¬ (3 * 1423 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1423 ∧ (6 * k + 5).Prime ∧ (3 * 1423 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1424 (hnp : ¬ (3 * 1424 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1424 ∧ (6 * k + 5).Prime ∧ (3 * 1424 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1425 (hnp : ¬ (3 * 1425 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1425 ∧ (6 * k + 5).Prime ∧ (3 * 1425 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1426 (hnp : ¬ (3 * 1426 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1426 ∧ (6 * k + 5).Prime ∧ (3 * 1426 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1427 (hnp : ¬ (3 * 1427 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1427 ∧ (6 * k + 5).Prime ∧ (3 * 1427 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 (hnp : ¬ (3 * 1428 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1428 ∧ (6 * k + 5).Prime ∧ (3 * 1428 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1429 (hnp : ¬ (3 * 1429 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1429 ∧ (6 * k + 5).Prime ∧ (3 * 1429 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1430 (hnp : ¬ (3 * 1430 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1430 ∧ (6 * k + 5).Prime ∧ (3 * 1430 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1431 (hnp : ¬ (3 * 1431 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1431 ∧ (6 * k + 5).Prime ∧ (3 * 1431 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1432 (hnp : ¬ (3 * 1432 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1432 ∧ (6 * k + 5).Prime ∧ (3 * 1432 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1433 (hnp : ¬ (3 * 1433 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1433 ∧ (6 * k + 5).Prime ∧ (3 * 1433 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1434 (hnp : ¬ (3 * 1434 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1434 ∧ (6 * k + 5).Prime ∧ (3 * 1434 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1435 (hnp : ¬ (3 * 1435 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1435 ∧ (6 * k + 5).Prime ∧ (3 * 1435 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1436 (hnp : ¬ (3 * 1436 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1436 ∧ (6 * k + 5).Prime ∧ (3 * 1436 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1437 (hnp : ¬ (3 * 1437 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1437 ∧ (6 * k + 5).Prime ∧ (3 * 1437 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1438 (hnp : ¬ (3 * 1438 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1438 ∧ (6 * k + 5).Prime ∧ (3 * 1438 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1439 (hnp : ¬ (3 * 1439 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1439 ∧ (6 * k + 5).Prime ∧ (3 * 1439 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 (hnp : ¬ (3 * 1440 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1440 ∧ (6 * k + 5).Prime ∧ (3 * 1440 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1441 (hnp : ¬ (3 * 1441 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1441 ∧ (6 * k + 5).Prime ∧ (3 * 1441 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1442 (hnp : ¬ (3 * 1442 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1442 ∧ (6 * k + 5).Prime ∧ (3 * 1442 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1443 (hnp : ¬ (3 * 1443 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1443 ∧ (6 * k + 5).Prime ∧ (3 * 1443 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1444 (hnp : ¬ (3 * 1444 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1444 ∧ (6 * k + 5).Prime ∧ (3 * 1444 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1445 (hnp : ¬ (3 * 1445 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1445 ∧ (6 * k + 5).Prime ∧ (3 * 1445 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1446 (hnp : ¬ (3 * 1446 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1446 ∧ (6 * k + 5).Prime ∧ (3 * 1446 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1447 (hnp : ¬ (3 * 1447 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1447 ∧ (6 * k + 5).Prime ∧ (3 * 1447 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 (hnp : ¬ (3 * 1448 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1448 ∧ (6 * k + 5).Prime ∧ (3 * 1448 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1449 (hnp : ¬ (3 * 1449 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1449 ∧ (6 * k + 5).Prime ∧ (3 * 1449 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1450 (hnp : ¬ (3 * 1450 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1450 ∧ (6 * k + 5).Prime ∧ (3 * 1450 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1451 (hnp : ¬ (3 * 1451 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1451 ∧ (6 * k + 5).Prime ∧ (3 * 1451 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 (hnp : ¬ (3 * 1452 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1452 ∧ (6 * k + 5).Prime ∧ (3 * 1452 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1453 (hnp : ¬ (3 * 1453 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1453 ∧ (6 * k + 5).Prime ∧ (3 * 1453 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1454 (hnp : ¬ (3 * 1454 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1454 ∧ (6 * k + 5).Prime ∧ (3 * 1454 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1455 (hnp : ¬ (3 * 1455 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1455 ∧ (6 * k + 5).Prime ∧ (3 * 1455 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1456 (hnp : ¬ (3 * 1456 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1456 ∧ (6 * k + 5).Prime ∧ (3 * 1456 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1457 (hnp : ¬ (3 * 1457 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1457 ∧ (6 * k + 5).Prime ∧ (3 * 1457 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1458 (hnp : ¬ (3 * 1458 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1458 ∧ (6 * k + 5).Prime ∧ (3 * 1458 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1459 (hnp : ¬ (3 * 1459 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1459 ∧ (6 * k + 5).Prime ∧ (3 * 1459 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1460 (hnp : ¬ (3 * 1460 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1460 ∧ (6 * k + 5).Prime ∧ (3 * 1460 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1461 (hnp : ¬ (3 * 1461 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1461 ∧ (6 * k + 5).Prime ∧ (3 * 1461 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1462 (hnp : ¬ (3 * 1462 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1462 ∧ (6 * k + 5).Prime ∧ (3 * 1462 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1463 (hnp : ¬ (3 * 1463 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1463 ∧ (6 * k + 5).Prime ∧ (3 * 1463 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1464 (hnp : ¬ (3 * 1464 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1464 ∧ (6 * k + 5).Prime ∧ (3 * 1464 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1465 (hnp : ¬ (3 * 1465 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1465 ∧ (6 * k + 5).Prime ∧ (3 * 1465 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1466 (hnp : ¬ (3 * 1466 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1466 ∧ (6 * k + 5).Prime ∧ (3 * 1466 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1467 (hnp : ¬ (3 * 1467 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1467 ∧ (6 * k + 5).Prime ∧ (3 * 1467 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1468 (hnp : ¬ (3 * 1468 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1468 ∧ (6 * k + 5).Prime ∧ (3 * 1468 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1469 (hnp : ¬ (3 * 1469 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1469 ∧ (6 * k + 5).Prime ∧ (3 * 1469 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1470 (hnp : ¬ (3 * 1470 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1470 ∧ (6 * k + 5).Prime ∧ (3 * 1470 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1471 (hnp : ¬ (3 * 1471 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1471 ∧ (6 * k + 5).Prime ∧ (3 * 1471 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 (hnp : ¬ (3 * 1472 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1472 ∧ (6 * k + 5).Prime ∧ (3 * 1472 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1473 (hnp : ¬ (3 * 1473 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1473 ∧ (6 * k + 5).Prime ∧ (3 * 1473 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1474 (hnp : ¬ (3 * 1474 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1474 ∧ (6 * k + 5).Prime ∧ (3 * 1474 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1475 (hnp : ¬ (3 * 1475 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1475 ∧ (6 * k + 5).Prime ∧ (3 * 1475 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1476 (hnp : ¬ (3 * 1476 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1476 ∧ (6 * k + 5).Prime ∧ (3 * 1476 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1477 (hnp : ¬ (3 * 1477 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1477 ∧ (6 * k + 5).Prime ∧ (3 * 1477 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1478 (hnp : ¬ (3 * 1478 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1478 ∧ (6 * k + 5).Prime ∧ (3 * 1478 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1479 (hnp : ¬ (3 * 1479 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1479 ∧ (6 * k + 5).Prime ∧ (3 * 1479 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1480 (hnp : ¬ (3 * 1480 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1480 ∧ (6 * k + 5).Prime ∧ (3 * 1480 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1481 (hnp : ¬ (3 * 1481 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1481 ∧ (6 * k + 5).Prime ∧ (3 * 1481 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 (hnp : ¬ (3 * 1482 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1482 ∧ (6 * k + 5).Prime ∧ (3 * 1482 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1483 (hnp : ¬ (3 * 1483 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1483 ∧ (6 * k + 5).Prime ∧ (3 * 1483 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1484 (hnp : ¬ (3 * 1484 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1484 ∧ (6 * k + 5).Prime ∧ (3 * 1484 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1485 (hnp : ¬ (3 * 1485 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1485 ∧ (6 * k + 5).Prime ∧ (3 * 1485 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1486 (hnp : ¬ (3 * 1486 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1486 ∧ (6 * k + 5).Prime ∧ (3 * 1486 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1487 (hnp : ¬ (3 * 1487 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1487 ∧ (6 * k + 5).Prime ∧ (3 * 1487 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1488 (hnp : ¬ (3 * 1488 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1488 ∧ (6 * k + 5).Prime ∧ (3 * 1488 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1489 (hnp : ¬ (3 * 1489 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1489 ∧ (6 * k + 5).Prime ∧ (3 * 1489 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1490 (hnp : ¬ (3 * 1490 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1490 ∧ (6 * k + 5).Prime ∧ (3 * 1490 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1491 (hnp : ¬ (3 * 1491 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1491 ∧ (6 * k + 5).Prime ∧ (3 * 1491 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1492 (hnp : ¬ (3 * 1492 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1492 ∧ (6 * k + 5).Prime ∧ (3 * 1492 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1493 (hnp : ¬ (3 * 1493 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1493 ∧ (6 * k + 5).Prime ∧ (3 * 1493 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1494 (hnp : ¬ (3 * 1494 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1494 ∧ (6 * k + 5).Prime ∧ (3 * 1494 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1495 (hnp : ¬ (3 * 1495 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1495 ∧ (6 * k + 5).Prime ∧ (3 * 1495 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1496 (hnp : ¬ (3 * 1496 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1496 ∧ (6 * k + 5).Prime ∧ (3 * 1496 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1497 (hnp : ¬ (3 * 1497 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1497 ∧ (6 * k + 5).Prime ∧ (3 * 1497 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1498 (hnp : ¬ (3 * 1498 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1498 ∧ (6 * k + 5).Prime ∧ (3 * 1498 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1499 (hnp : ¬ (3 * 1499 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1499 ∧ (6 * k + 5).Prime ∧ (3 * 1499 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 (hnp : ¬ (3 * 1500 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1500 ∧ (6 * k + 5).Prime ∧ (3 * 1500 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1501 (hnp : ¬ (3 * 1501 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1501 ∧ (6 * k + 5).Prime ∧ (3 * 1501 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1502 (hnp : ¬ (3 * 1502 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1502 ∧ (6 * k + 5).Prime ∧ (3 * 1502 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1503 (hnp : ¬ (3 * 1503 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1503 ∧ (6 * k + 5).Prime ∧ (3 * 1503 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 (hnp : ¬ (3 * 1504 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1504 ∧ (6 * k + 5).Prime ∧ (3 * 1504 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1505 (hnp : ¬ (3 * 1505 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1505 ∧ (6 * k + 5).Prime ∧ (3 * 1505 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1506 (hnp : ¬ (3 * 1506 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1506 ∧ (6 * k + 5).Prime ∧ (3 * 1506 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1507 (hnp : ¬ (3 * 1507 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1507 ∧ (6 * k + 5).Prime ∧ (3 * 1507 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1508 (hnp : ¬ (3 * 1508 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1508 ∧ (6 * k + 5).Prime ∧ (3 * 1508 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1509 (hnp : ¬ (3 * 1509 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1509 ∧ (6 * k + 5).Prime ∧ (3 * 1509 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 (hnp : ¬ (3 * 1510 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1510 ∧ (6 * k + 5).Prime ∧ (3 * 1510 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1511 (hnp : ¬ (3 * 1511 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1511 ∧ (6 * k + 5).Prime ∧ (3 * 1511 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 (hnp : ¬ (3 * 1512 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1512 ∧ (6 * k + 5).Prime ∧ (3 * 1512 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1513 (hnp : ¬ (3 * 1513 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1513 ∧ (6 * k + 5).Prime ∧ (3 * 1513 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 (hnp : ¬ (3 * 1514 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1514 ∧ (6 * k + 5).Prime ∧ (3 * 1514 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1515 (hnp : ¬ (3 * 1515 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1515 ∧ (6 * k + 5).Prime ∧ (3 * 1515 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 (hnp : ¬ (3 * 1516 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1516 ∧ (6 * k + 5).Prime ∧ (3 * 1516 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1517 (hnp : ¬ (3 * 1517 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1517 ∧ (6 * k + 5).Prime ∧ (3 * 1517 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 (hnp : ¬ (3 * 1518 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1518 ∧ (6 * k + 5).Prime ∧ (3 * 1518 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1519 (hnp : ¬ (3 * 1519 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1519 ∧ (6 * k + 5).Prime ∧ (3 * 1519 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 (hnp : ¬ (3 * 1520 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1520 ∧ (6 * k + 5).Prime ∧ (3 * 1520 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1521 (hnp : ¬ (3 * 1521 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1521 ∧ (6 * k + 5).Prime ∧ (3 * 1521 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 (hnp : ¬ (3 * 1522 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1522 ∧ (6 * k + 5).Prime ∧ (3 * 1522 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1523 (hnp : ¬ (3 * 1523 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1523 ∧ (6 * k + 5).Prime ∧ (3 * 1523 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 (hnp : ¬ (3 * 1524 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1524 ∧ (6 * k + 5).Prime ∧ (3 * 1524 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1525 (hnp : ¬ (3 * 1525 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1525 ∧ (6 * k + 5).Prime ∧ (3 * 1525 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 (hnp : ¬ (3 * 1526 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1526 ∧ (6 * k + 5).Prime ∧ (3 * 1526 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1527 (hnp : ¬ (3 * 1527 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1527 ∧ (6 * k + 5).Prime ∧ (3 * 1527 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1528 (hnp : ¬ (3 * 1528 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1528 ∧ (6 * k + 5).Prime ∧ (3 * 1528 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1529 (hnp : ¬ (3 * 1529 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1529 ∧ (6 * k + 5).Prime ∧ (3 * 1529 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 (hnp : ¬ (3 * 1530 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1530 ∧ (6 * k + 5).Prime ∧ (3 * 1530 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1531 (hnp : ¬ (3 * 1531 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1531 ∧ (6 * k + 5).Prime ∧ (3 * 1531 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 (hnp : ¬ (3 * 1532 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1532 ∧ (6 * k + 5).Prime ∧ (3 * 1532 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1533 (hnp : ¬ (3 * 1533 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1533 ∧ (6 * k + 5).Prime ∧ (3 * 1533 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1384_1408 (m : ℕ) (hlo : 1384 ≤ m) (hhi : m ≤ 1408) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
  · exact exists_1401 h0
  · exact exists_1402 h0
  · exact exists_1403 h0
  · exact exists_1404 h0
  · exact exists_1405 h0
  · exact exists_1406 h0
  · exact exists_1407 h0
  · exact exists_1408 h0
private theorem block_1409_1433 (m : ℕ) (hlo : 1409 ≤ m) (hhi : m ≤ 1433) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
  · exact exists_1426 h0
  · exact exists_1427 h0
  · exact exists_1428 h0
  · exact exists_1429 h0
  · exact exists_1430 h0
  · exact exists_1431 h0
  · exact exists_1432 h0
  · exact exists_1433 h0
private theorem block_1434_1458 (m : ℕ) (hlo : 1434 ≤ m) (hhi : m ≤ 1458) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
  · exact exists_1451 h0
  · exact exists_1452 h0
  · exact exists_1453 h0
  · exact exists_1454 h0
  · exact exists_1455 h0
  · exact exists_1456 h0
  · exact exists_1457 h0
  · exact exists_1458 h0
private theorem block_1459_1483 (m : ℕ) (hlo : 1459 ≤ m) (hhi : m ≤ 1483) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
  · exact exists_1476 h0
  · exact exists_1477 h0
  · exact exists_1478 h0
  · exact exists_1479 h0
  · exact exists_1480 h0
  · exact exists_1481 h0
  · exact exists_1482 h0
  · exact exists_1483 h0
private theorem block_1484_1508 (m : ℕ) (hlo : 1484 ≤ m) (hhi : m ≤ 1508) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
  · exact exists_1501 h0
  · exact exists_1502 h0
  · exact exists_1503 h0
  · exact exists_1504 h0
  · exact exists_1505 h0
  · exact exists_1506 h0
  · exact exists_1507 h0
  · exact exists_1508 h0
private theorem block_1509_1533 (m : ℕ) (hlo : 1509 ≤ m) (hhi : m ≤ 1533) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
  · exact exists_1526 h0
  · exact exists_1527 h0
  · exact exists_1528 h0
  · exact exists_1529 h0
  · exact exists_1530 h0
  · exact exists_1531 h0
  · exact exists_1532 h0
  · exact exists_1533 h0

private theorem of_range (m : ℕ) (hlo : 1384 ≤ m) (hN : m ≤ 1533) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  rcases Nat.lt_or_ge m 1409 with h1409 | h1409
  · exact block_1384_1408 m hlo (Nat.lt_succ_iff.mp h1409) h0
  rcases Nat.lt_or_ge m 1434 with h1434 | h1434
  · exact block_1409_1433 m h1409 (Nat.lt_succ_iff.mp h1434) h0
  rcases Nat.lt_or_ge m 1459 with h1459 | h1459
  · exact block_1434_1458 m h1434 (Nat.lt_succ_iff.mp h1459) h0
  rcases Nat.lt_or_ge m 1484 with h1484 | h1484
  · exact block_1459_1483 m h1459 (Nat.lt_succ_iff.mp h1484) h0
  rcases Nat.lt_or_ge m 1509 with h1509 | h1509
  · exact block_1484_1508 m h1484 (Nat.lt_succ_iff.mp h1509) h0
  exact block_1509_1533 m h1509 hN h0

def H1 : Prop := ∀ m : ℕ, 1383 < m → m ≤ 1533 → ¬ (3 * m + 1).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime

def H2 : Prop := ∀ m : ℕ, 1533 < m → ¬ (3 * m + 1).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 1384 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 1533
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
