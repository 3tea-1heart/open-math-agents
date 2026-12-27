import OMAReductions.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a232109.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 1532 (cases in [1383, 1532]). -/

namespace OMA.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1383 (h1 : ¬ (3 * 1383 + 2).Prime) (h2 : ¬ (3 * 1383 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1383 ∧ (6 * k + 7).Prime ∧ (3 * 1383 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1384 (h1 : ¬ (3 * 1384 + 2).Prime) (h2 : ¬ (3 * 1384 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1384 ∧ (6 * k + 7).Prime ∧ (3 * 1384 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1385 (h1 : ¬ (3 * 1385 + 2).Prime) (h2 : ¬ (3 * 1385 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1385 ∧ (6 * k + 7).Prime ∧ (3 * 1385 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1386 (h1 : ¬ (3 * 1386 + 2).Prime) (h2 : ¬ (3 * 1386 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1386 ∧ (6 * k + 7).Prime ∧ (3 * 1386 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1387 (h1 : ¬ (3 * 1387 + 2).Prime) (h2 : ¬ (3 * 1387 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1387 ∧ (6 * k + 7).Prime ∧ (3 * 1387 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1388 (h1 : ¬ (3 * 1388 + 2).Prime) (h2 : ¬ (3 * 1388 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1388 ∧ (6 * k + 7).Prime ∧ (3 * 1388 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1389 (h1 : ¬ (3 * 1389 + 2).Prime) (h2 : ¬ (3 * 1389 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1389 ∧ (6 * k + 7).Prime ∧ (3 * 1389 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 (h1 : ¬ (3 * 1390 + 2).Prime) (h2 : ¬ (3 * 1390 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1390 ∧ (6 * k + 7).Prime ∧ (3 * 1390 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1391 (h1 : ¬ (3 * 1391 + 2).Prime) (h2 : ¬ (3 * 1391 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1391 ∧ (6 * k + 7).Prime ∧ (3 * 1391 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1392 (h1 : ¬ (3 * 1392 + 2).Prime) (h2 : ¬ (3 * 1392 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1392 ∧ (6 * k + 7).Prime ∧ (3 * 1392 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1393 (h1 : ¬ (3 * 1393 + 2).Prime) (h2 : ¬ (3 * 1393 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1393 ∧ (6 * k + 7).Prime ∧ (3 * 1393 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 (h1 : ¬ (3 * 1394 + 2).Prime) (h2 : ¬ (3 * 1394 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1394 ∧ (6 * k + 7).Prime ∧ (3 * 1394 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1395 (h1 : ¬ (3 * 1395 + 2).Prime) (h2 : ¬ (3 * 1395 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1395 ∧ (6 * k + 7).Prime ∧ (3 * 1395 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1396 (h1 : ¬ (3 * 1396 + 2).Prime) (h2 : ¬ (3 * 1396 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1396 ∧ (6 * k + 7).Prime ∧ (3 * 1396 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1397 (h1 : ¬ (3 * 1397 + 2).Prime) (h2 : ¬ (3 * 1397 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1397 ∧ (6 * k + 7).Prime ∧ (3 * 1397 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1398 (h1 : ¬ (3 * 1398 + 2).Prime) (h2 : ¬ (3 * 1398 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1398 ∧ (6 * k + 7).Prime ∧ (3 * 1398 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1399 (h1 : ¬ (3 * 1399 + 2).Prime) (h2 : ¬ (3 * 1399 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1399 ∧ (6 * k + 7).Prime ∧ (3 * 1399 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 (h1 : ¬ (3 * 1400 + 2).Prime) (h2 : ¬ (3 * 1400 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1400 ∧ (6 * k + 7).Prime ∧ (3 * 1400 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1401 (h1 : ¬ (3 * 1401 + 2).Prime) (h2 : ¬ (3 * 1401 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1401 ∧ (6 * k + 7).Prime ∧ (3 * 1401 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 (h1 : ¬ (3 * 1402 + 2).Prime) (h2 : ¬ (3 * 1402 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1402 ∧ (6 * k + 7).Prime ∧ (3 * 1402 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1403 (h1 : ¬ (3 * 1403 + 2).Prime) (h2 : ¬ (3 * 1403 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1403 ∧ (6 * k + 7).Prime ∧ (3 * 1403 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1404 (h1 : ¬ (3 * 1404 + 2).Prime) (h2 : ¬ (3 * 1404 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1404 ∧ (6 * k + 7).Prime ∧ (3 * 1404 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1405 (h1 : ¬ (3 * 1405 + 2).Prime) (h2 : ¬ (3 * 1405 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1405 ∧ (6 * k + 7).Prime ∧ (3 * 1405 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1406 (h1 : ¬ (3 * 1406 + 2).Prime) (h2 : ¬ (3 * 1406 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1406 ∧ (6 * k + 7).Prime ∧ (3 * 1406 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1407 (h1 : ¬ (3 * 1407 + 2).Prime) (h2 : ¬ (3 * 1407 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1407 ∧ (6 * k + 7).Prime ∧ (3 * 1407 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 (h1 : ¬ (3 * 1408 + 2).Prime) (h2 : ¬ (3 * 1408 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1408 ∧ (6 * k + 7).Prime ∧ (3 * 1408 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1409 (h1 : ¬ (3 * 1409 + 2).Prime) (h2 : ¬ (3 * 1409 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1409 ∧ (6 * k + 7).Prime ∧ (3 * 1409 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1410 (h1 : ¬ (3 * 1410 + 2).Prime) (h2 : ¬ (3 * 1410 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1410 ∧ (6 * k + 7).Prime ∧ (3 * 1410 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1411 (h1 : ¬ (3 * 1411 + 2).Prime) (h2 : ¬ (3 * 1411 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1411 ∧ (6 * k + 7).Prime ∧ (3 * 1411 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 (h1 : ¬ (3 * 1412 + 2).Prime) (h2 : ¬ (3 * 1412 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1412 ∧ (6 * k + 7).Prime ∧ (3 * 1412 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1413 (h1 : ¬ (3 * 1413 + 2).Prime) (h2 : ¬ (3 * 1413 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1413 ∧ (6 * k + 7).Prime ∧ (3 * 1413 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1414 (h1 : ¬ (3 * 1414 + 2).Prime) (h2 : ¬ (3 * 1414 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1414 ∧ (6 * k + 7).Prime ∧ (3 * 1414 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1415 (h1 : ¬ (3 * 1415 + 2).Prime) (h2 : ¬ (3 * 1415 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1415 ∧ (6 * k + 7).Prime ∧ (3 * 1415 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 (h1 : ¬ (3 * 1416 + 2).Prime) (h2 : ¬ (3 * 1416 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1416 ∧ (6 * k + 7).Prime ∧ (3 * 1416 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1417 (h1 : ¬ (3 * 1417 + 2).Prime) (h2 : ¬ (3 * 1417 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1417 ∧ (6 * k + 7).Prime ∧ (3 * 1417 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1418 (h1 : ¬ (3 * 1418 + 2).Prime) (h2 : ¬ (3 * 1418 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1418 ∧ (6 * k + 7).Prime ∧ (3 * 1418 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1419 (h1 : ¬ (3 * 1419 + 2).Prime) (h2 : ¬ (3 * 1419 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1419 ∧ (6 * k + 7).Prime ∧ (3 * 1419 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1420 (h1 : ¬ (3 * 1420 + 2).Prime) (h2 : ¬ (3 * 1420 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1420 ∧ (6 * k + 7).Prime ∧ (3 * 1420 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1421 (h1 : ¬ (3 * 1421 + 2).Prime) (h2 : ¬ (3 * 1421 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1421 ∧ (6 * k + 7).Prime ∧ (3 * 1421 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1422 (h1 : ¬ (3 * 1422 + 2).Prime) (h2 : ¬ (3 * 1422 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1422 ∧ (6 * k + 7).Prime ∧ (3 * 1422 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1423 (h1 : ¬ (3 * 1423 + 2).Prime) (h2 : ¬ (3 * 1423 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1423 ∧ (6 * k + 7).Prime ∧ (3 * 1423 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1424 (h1 : ¬ (3 * 1424 + 2).Prime) (h2 : ¬ (3 * 1424 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1424 ∧ (6 * k + 7).Prime ∧ (3 * 1424 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1425 (h1 : ¬ (3 * 1425 + 2).Prime) (h2 : ¬ (3 * 1425 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1425 ∧ (6 * k + 7).Prime ∧ (3 * 1425 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1426 (h1 : ¬ (3 * 1426 + 2).Prime) (h2 : ¬ (3 * 1426 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1426 ∧ (6 * k + 7).Prime ∧ (3 * 1426 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1427 (h1 : ¬ (3 * 1427 + 2).Prime) (h2 : ¬ (3 * 1427 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1427 ∧ (6 * k + 7).Prime ∧ (3 * 1427 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1428 (h1 : ¬ (3 * 1428 + 2).Prime) (h2 : ¬ (3 * 1428 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1428 ∧ (6 * k + 7).Prime ∧ (3 * 1428 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1429 (h1 : ¬ (3 * 1429 + 2).Prime) (h2 : ¬ (3 * 1429 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1429 ∧ (6 * k + 7).Prime ∧ (3 * 1429 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1430 (h1 : ¬ (3 * 1430 + 2).Prime) (h2 : ¬ (3 * 1430 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1430 ∧ (6 * k + 7).Prime ∧ (3 * 1430 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1431 (h1 : ¬ (3 * 1431 + 2).Prime) (h2 : ¬ (3 * 1431 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1431 ∧ (6 * k + 7).Prime ∧ (3 * 1431 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1432 (h1 : ¬ (3 * 1432 + 2).Prime) (h2 : ¬ (3 * 1432 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1432 ∧ (6 * k + 7).Prime ∧ (3 * 1432 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1433 (h1 : ¬ (3 * 1433 + 2).Prime) (h2 : ¬ (3 * 1433 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1433 ∧ (6 * k + 7).Prime ∧ (3 * 1433 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1434 (h1 : ¬ (3 * 1434 + 2).Prime) (h2 : ¬ (3 * 1434 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1434 ∧ (6 * k + 7).Prime ∧ (3 * 1434 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1435 (h1 : ¬ (3 * 1435 + 2).Prime) (h2 : ¬ (3 * 1435 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1435 ∧ (6 * k + 7).Prime ∧ (3 * 1435 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1436 (h1 : ¬ (3 * 1436 + 2).Prime) (h2 : ¬ (3 * 1436 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1436 ∧ (6 * k + 7).Prime ∧ (3 * 1436 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1437 (h1 : ¬ (3 * 1437 + 2).Prime) (h2 : ¬ (3 * 1437 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1437 ∧ (6 * k + 7).Prime ∧ (3 * 1437 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1438 (h1 : ¬ (3 * 1438 + 2).Prime) (h2 : ¬ (3 * 1438 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1438 ∧ (6 * k + 7).Prime ∧ (3 * 1438 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1439 (h1 : ¬ (3 * 1439 + 2).Prime) (h2 : ¬ (3 * 1439 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1439 ∧ (6 * k + 7).Prime ∧ (3 * 1439 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 (h1 : ¬ (3 * 1440 + 2).Prime) (h2 : ¬ (3 * 1440 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1440 ∧ (6 * k + 7).Prime ∧ (3 * 1440 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1441 (h1 : ¬ (3 * 1441 + 2).Prime) (h2 : ¬ (3 * 1441 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1441 ∧ (6 * k + 7).Prime ∧ (3 * 1441 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨55, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1442 (h1 : ¬ (3 * 1442 + 2).Prime) (h2 : ¬ (3 * 1442 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1442 ∧ (6 * k + 7).Prime ∧ (3 * 1442 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1443 (h1 : ¬ (3 * 1443 + 2).Prime) (h2 : ¬ (3 * 1443 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1443 ∧ (6 * k + 7).Prime ∧ (3 * 1443 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨34, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1444 (h1 : ¬ (3 * 1444 + 2).Prime) (h2 : ¬ (3 * 1444 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1444 ∧ (6 * k + 7).Prime ∧ (3 * 1444 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1445 (h1 : ¬ (3 * 1445 + 2).Prime) (h2 : ¬ (3 * 1445 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1445 ∧ (6 * k + 7).Prime ∧ (3 * 1445 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1446 (h1 : ¬ (3 * 1446 + 2).Prime) (h2 : ¬ (3 * 1446 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1446 ∧ (6 * k + 7).Prime ∧ (3 * 1446 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1447 (h1 : ¬ (3 * 1447 + 2).Prime) (h2 : ¬ (3 * 1447 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1447 ∧ (6 * k + 7).Prime ∧ (3 * 1447 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 (h1 : ¬ (3 * 1448 + 2).Prime) (h2 : ¬ (3 * 1448 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1448 ∧ (6 * k + 7).Prime ∧ (3 * 1448 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1449 (h1 : ¬ (3 * 1449 + 2).Prime) (h2 : ¬ (3 * 1449 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1449 ∧ (6 * k + 7).Prime ∧ (3 * 1449 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1450 (h1 : ¬ (3 * 1450 + 2).Prime) (h2 : ¬ (3 * 1450 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1450 ∧ (6 * k + 7).Prime ∧ (3 * 1450 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1451 (h1 : ¬ (3 * 1451 + 2).Prime) (h2 : ¬ (3 * 1451 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1451 ∧ (6 * k + 7).Prime ∧ (3 * 1451 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 (h1 : ¬ (3 * 1452 + 2).Prime) (h2 : ¬ (3 * 1452 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1452 ∧ (6 * k + 7).Prime ∧ (3 * 1452 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1453 (h1 : ¬ (3 * 1453 + 2).Prime) (h2 : ¬ (3 * 1453 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1453 ∧ (6 * k + 7).Prime ∧ (3 * 1453 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1454 (h1 : ¬ (3 * 1454 + 2).Prime) (h2 : ¬ (3 * 1454 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1454 ∧ (6 * k + 7).Prime ∧ (3 * 1454 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1455 (h1 : ¬ (3 * 1455 + 2).Prime) (h2 : ¬ (3 * 1455 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1455 ∧ (6 * k + 7).Prime ∧ (3 * 1455 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1456 (h1 : ¬ (3 * 1456 + 2).Prime) (h2 : ¬ (3 * 1456 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1456 ∧ (6 * k + 7).Prime ∧ (3 * 1456 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1457 (h1 : ¬ (3 * 1457 + 2).Prime) (h2 : ¬ (3 * 1457 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1457 ∧ (6 * k + 7).Prime ∧ (3 * 1457 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1458 (h1 : ¬ (3 * 1458 + 2).Prime) (h2 : ¬ (3 * 1458 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1458 ∧ (6 * k + 7).Prime ∧ (3 * 1458 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1459 (h1 : ¬ (3 * 1459 + 2).Prime) (h2 : ¬ (3 * 1459 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1459 ∧ (6 * k + 7).Prime ∧ (3 * 1459 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1460 (h1 : ¬ (3 * 1460 + 2).Prime) (h2 : ¬ (3 * 1460 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1460 ∧ (6 * k + 7).Prime ∧ (3 * 1460 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1461 (h1 : ¬ (3 * 1461 + 2).Prime) (h2 : ¬ (3 * 1461 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1461 ∧ (6 * k + 7).Prime ∧ (3 * 1461 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1462 (h1 : ¬ (3 * 1462 + 2).Prime) (h2 : ¬ (3 * 1462 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1462 ∧ (6 * k + 7).Prime ∧ (3 * 1462 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1463 (h1 : ¬ (3 * 1463 + 2).Prime) (h2 : ¬ (3 * 1463 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1463 ∧ (6 * k + 7).Prime ∧ (3 * 1463 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1464 (h1 : ¬ (3 * 1464 + 2).Prime) (h2 : ¬ (3 * 1464 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1464 ∧ (6 * k + 7).Prime ∧ (3 * 1464 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1465 (h1 : ¬ (3 * 1465 + 2).Prime) (h2 : ¬ (3 * 1465 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1465 ∧ (6 * k + 7).Prime ∧ (3 * 1465 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1466 (h1 : ¬ (3 * 1466 + 2).Prime) (h2 : ¬ (3 * 1466 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1466 ∧ (6 * k + 7).Prime ∧ (3 * 1466 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1467 (h1 : ¬ (3 * 1467 + 2).Prime) (h2 : ¬ (3 * 1467 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1467 ∧ (6 * k + 7).Prime ∧ (3 * 1467 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1468 (h1 : ¬ (3 * 1468 + 2).Prime) (h2 : ¬ (3 * 1468 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1468 ∧ (6 * k + 7).Prime ∧ (3 * 1468 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1469 (h1 : ¬ (3 * 1469 + 2).Prime) (h2 : ¬ (3 * 1469 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1469 ∧ (6 * k + 7).Prime ∧ (3 * 1469 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1470 (h1 : ¬ (3 * 1470 + 2).Prime) (h2 : ¬ (3 * 1470 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1470 ∧ (6 * k + 7).Prime ∧ (3 * 1470 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1471 (h1 : ¬ (3 * 1471 + 2).Prime) (h2 : ¬ (3 * 1471 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1471 ∧ (6 * k + 7).Prime ∧ (3 * 1471 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 (h1 : ¬ (3 * 1472 + 2).Prime) (h2 : ¬ (3 * 1472 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1472 ∧ (6 * k + 7).Prime ∧ (3 * 1472 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1473 (h1 : ¬ (3 * 1473 + 2).Prime) (h2 : ¬ (3 * 1473 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1473 ∧ (6 * k + 7).Prime ∧ (3 * 1473 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1474 (h1 : ¬ (3 * 1474 + 2).Prime) (h2 : ¬ (3 * 1474 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1474 ∧ (6 * k + 7).Prime ∧ (3 * 1474 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1475 (h1 : ¬ (3 * 1475 + 2).Prime) (h2 : ¬ (3 * 1475 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1475 ∧ (6 * k + 7).Prime ∧ (3 * 1475 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1476 (h1 : ¬ (3 * 1476 + 2).Prime) (h2 : ¬ (3 * 1476 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1476 ∧ (6 * k + 7).Prime ∧ (3 * 1476 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1477 (h1 : ¬ (3 * 1477 + 2).Prime) (h2 : ¬ (3 * 1477 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1477 ∧ (6 * k + 7).Prime ∧ (3 * 1477 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1478 (h1 : ¬ (3 * 1478 + 2).Prime) (h2 : ¬ (3 * 1478 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1478 ∧ (6 * k + 7).Prime ∧ (3 * 1478 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1479 (h1 : ¬ (3 * 1479 + 2).Prime) (h2 : ¬ (3 * 1479 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1479 ∧ (6 * k + 7).Prime ∧ (3 * 1479 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1480 (h1 : ¬ (3 * 1480 + 2).Prime) (h2 : ¬ (3 * 1480 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1480 ∧ (6 * k + 7).Prime ∧ (3 * 1480 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1481 (h1 : ¬ (3 * 1481 + 2).Prime) (h2 : ¬ (3 * 1481 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1481 ∧ (6 * k + 7).Prime ∧ (3 * 1481 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 (h1 : ¬ (3 * 1482 + 2).Prime) (h2 : ¬ (3 * 1482 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1482 ∧ (6 * k + 7).Prime ∧ (3 * 1482 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1483 (h1 : ¬ (3 * 1483 + 2).Prime) (h2 : ¬ (3 * 1483 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1483 ∧ (6 * k + 7).Prime ∧ (3 * 1483 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1484 (h1 : ¬ (3 * 1484 + 2).Prime) (h2 : ¬ (3 * 1484 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1484 ∧ (6 * k + 7).Prime ∧ (3 * 1484 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1485 (h1 : ¬ (3 * 1485 + 2).Prime) (h2 : ¬ (3 * 1485 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1485 ∧ (6 * k + 7).Prime ∧ (3 * 1485 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1486 (h1 : ¬ (3 * 1486 + 2).Prime) (h2 : ¬ (3 * 1486 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1486 ∧ (6 * k + 7).Prime ∧ (3 * 1486 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1487 (h1 : ¬ (3 * 1487 + 2).Prime) (h2 : ¬ (3 * 1487 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1487 ∧ (6 * k + 7).Prime ∧ (3 * 1487 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1488 (h1 : ¬ (3 * 1488 + 2).Prime) (h2 : ¬ (3 * 1488 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1488 ∧ (6 * k + 7).Prime ∧ (3 * 1488 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1489 (h1 : ¬ (3 * 1489 + 2).Prime) (h2 : ¬ (3 * 1489 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1489 ∧ (6 * k + 7).Prime ∧ (3 * 1489 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1490 (h1 : ¬ (3 * 1490 + 2).Prime) (h2 : ¬ (3 * 1490 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1490 ∧ (6 * k + 7).Prime ∧ (3 * 1490 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1491 (h1 : ¬ (3 * 1491 + 2).Prime) (h2 : ¬ (3 * 1491 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1491 ∧ (6 * k + 7).Prime ∧ (3 * 1491 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1492 (h1 : ¬ (3 * 1492 + 2).Prime) (h2 : ¬ (3 * 1492 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1492 ∧ (6 * k + 7).Prime ∧ (3 * 1492 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1493 (h1 : ¬ (3 * 1493 + 2).Prime) (h2 : ¬ (3 * 1493 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1493 ∧ (6 * k + 7).Prime ∧ (3 * 1493 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1494 (h1 : ¬ (3 * 1494 + 2).Prime) (h2 : ¬ (3 * 1494 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1494 ∧ (6 * k + 7).Prime ∧ (3 * 1494 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1495 (h1 : ¬ (3 * 1495 + 2).Prime) (h2 : ¬ (3 * 1495 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1495 ∧ (6 * k + 7).Prime ∧ (3 * 1495 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1496 (h1 : ¬ (3 * 1496 + 2).Prime) (h2 : ¬ (3 * 1496 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1496 ∧ (6 * k + 7).Prime ∧ (3 * 1496 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1497 (h1 : ¬ (3 * 1497 + 2).Prime) (h2 : ¬ (3 * 1497 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1497 ∧ (6 * k + 7).Prime ∧ (3 * 1497 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1498 (h1 : ¬ (3 * 1498 + 2).Prime) (h2 : ¬ (3 * 1498 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1498 ∧ (6 * k + 7).Prime ∧ (3 * 1498 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1499 (h1 : ¬ (3 * 1499 + 2).Prime) (h2 : ¬ (3 * 1499 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1499 ∧ (6 * k + 7).Prime ∧ (3 * 1499 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 (h1 : ¬ (3 * 1500 + 2).Prime) (h2 : ¬ (3 * 1500 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1500 ∧ (6 * k + 7).Prime ∧ (3 * 1500 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1501 (h1 : ¬ (3 * 1501 + 2).Prime) (h2 : ¬ (3 * 1501 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1501 ∧ (6 * k + 7).Prime ∧ (3 * 1501 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨62, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1502 (h1 : ¬ (3 * 1502 + 2).Prime) (h2 : ¬ (3 * 1502 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1502 ∧ (6 * k + 7).Prime ∧ (3 * 1502 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1503 (h1 : ¬ (3 * 1503 + 2).Prime) (h2 : ¬ (3 * 1503 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1503 ∧ (6 * k + 7).Prime ∧ (3 * 1503 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 (h1 : ¬ (3 * 1504 + 2).Prime) (h2 : ¬ (3 * 1504 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1504 ∧ (6 * k + 7).Prime ∧ (3 * 1504 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1505 (h1 : ¬ (3 * 1505 + 2).Prime) (h2 : ¬ (3 * 1505 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1505 ∧ (6 * k + 7).Prime ∧ (3 * 1505 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1506 (h1 : ¬ (3 * 1506 + 2).Prime) (h2 : ¬ (3 * 1506 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1506 ∧ (6 * k + 7).Prime ∧ (3 * 1506 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1507 (h1 : ¬ (3 * 1507 + 2).Prime) (h2 : ¬ (3 * 1507 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1507 ∧ (6 * k + 7).Prime ∧ (3 * 1507 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1508 (h1 : ¬ (3 * 1508 + 2).Prime) (h2 : ¬ (3 * 1508 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1508 ∧ (6 * k + 7).Prime ∧ (3 * 1508 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1509 (h1 : ¬ (3 * 1509 + 2).Prime) (h2 : ¬ (3 * 1509 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1509 ∧ (6 * k + 7).Prime ∧ (3 * 1509 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 (h1 : ¬ (3 * 1510 + 2).Prime) (h2 : ¬ (3 * 1510 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1510 ∧ (6 * k + 7).Prime ∧ (3 * 1510 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1511 (h1 : ¬ (3 * 1511 + 2).Prime) (h2 : ¬ (3 * 1511 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1511 ∧ (6 * k + 7).Prime ∧ (3 * 1511 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨95, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 (h1 : ¬ (3 * 1512 + 2).Prime) (h2 : ¬ (3 * 1512 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1512 ∧ (6 * k + 7).Prime ∧ (3 * 1512 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1513 (h1 : ¬ (3 * 1513 + 2).Prime) (h2 : ¬ (3 * 1513 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1513 ∧ (6 * k + 7).Prime ∧ (3 * 1513 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 (h1 : ¬ (3 * 1514 + 2).Prime) (h2 : ¬ (3 * 1514 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1514 ∧ (6 * k + 7).Prime ∧ (3 * 1514 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1515 (h1 : ¬ (3 * 1515 + 2).Prime) (h2 : ¬ (3 * 1515 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1515 ∧ (6 * k + 7).Prime ∧ (3 * 1515 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1516 (h1 : ¬ (3 * 1516 + 2).Prime) (h2 : ¬ (3 * 1516 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1516 ∧ (6 * k + 7).Prime ∧ (3 * 1516 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1517 (h1 : ¬ (3 * 1517 + 2).Prime) (h2 : ¬ (3 * 1517 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1517 ∧ (6 * k + 7).Prime ∧ (3 * 1517 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 (h1 : ¬ (3 * 1518 + 2).Prime) (h2 : ¬ (3 * 1518 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1518 ∧ (6 * k + 7).Prime ∧ (3 * 1518 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1519 (h1 : ¬ (3 * 1519 + 2).Prime) (h2 : ¬ (3 * 1519 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1519 ∧ (6 * k + 7).Prime ∧ (3 * 1519 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 (h1 : ¬ (3 * 1520 + 2).Prime) (h2 : ¬ (3 * 1520 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1520 ∧ (6 * k + 7).Prime ∧ (3 * 1520 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1521 (h1 : ¬ (3 * 1521 + 2).Prime) (h2 : ¬ (3 * 1521 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1521 ∧ (6 * k + 7).Prime ∧ (3 * 1521 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 (h1 : ¬ (3 * 1522 + 2).Prime) (h2 : ¬ (3 * 1522 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1522 ∧ (6 * k + 7).Prime ∧ (3 * 1522 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1523 (h1 : ¬ (3 * 1523 + 2).Prime) (h2 : ¬ (3 * 1523 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1523 ∧ (6 * k + 7).Prime ∧ (3 * 1523 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 (h1 : ¬ (3 * 1524 + 2).Prime) (h2 : ¬ (3 * 1524 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1524 ∧ (6 * k + 7).Prime ∧ (3 * 1524 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1525 (h1 : ¬ (3 * 1525 + 2).Prime) (h2 : ¬ (3 * 1525 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1525 ∧ (6 * k + 7).Prime ∧ (3 * 1525 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 (h1 : ¬ (3 * 1526 + 2).Prime) (h2 : ¬ (3 * 1526 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1526 ∧ (6 * k + 7).Prime ∧ (3 * 1526 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1527 (h1 : ¬ (3 * 1527 + 2).Prime) (h2 : ¬ (3 * 1527 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1527 ∧ (6 * k + 7).Prime ∧ (3 * 1527 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1528 (h1 : ¬ (3 * 1528 + 2).Prime) (h2 : ¬ (3 * 1528 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1528 ∧ (6 * k + 7).Prime ∧ (3 * 1528 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1529 (h1 : ¬ (3 * 1529 + 2).Prime) (h2 : ¬ (3 * 1529 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1529 ∧ (6 * k + 7).Prime ∧ (3 * 1529 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 (h1 : ¬ (3 * 1530 + 2).Prime) (h2 : ¬ (3 * 1530 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1530 ∧ (6 * k + 7).Prime ∧ (3 * 1530 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1531 (h1 : ¬ (3 * 1531 + 2).Prime) (h2 : ¬ (3 * 1531 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1531 ∧ (6 * k + 7).Prime ∧ (3 * 1531 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 (h1 : ¬ (3 * 1532 + 2).Prime) (h2 : ¬ (3 * 1532 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1532 ∧ (6 * k + 7).Prime ∧ (3 * 1532 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1383_1407 (m : ℕ) (hlo : 1383 ≤ m) (hhi : m ≤ 1407) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_1383 h0 h1
  · exact exists_1384 h0 h1
  · exact exists_1385 h0 h1
  · exact exists_1386 h0 h1
  · exact exists_1387 h0 h1
  · exact exists_1388 h0 h1
  · exact exists_1389 h0 h1
  · exact exists_1390 h0 h1
  · exact exists_1391 h0 h1
  · exact exists_1392 h0 h1
  · exact exists_1393 h0 h1
  · exact exists_1394 h0 h1
  · exact exists_1395 h0 h1
  · exact exists_1396 h0 h1
  · exact exists_1397 h0 h1
  · exact exists_1398 h0 h1
  · exact exists_1399 h0 h1
  · exact exists_1400 h0 h1
  · exact exists_1401 h0 h1
  · exact exists_1402 h0 h1
  · exact exists_1403 h0 h1
  · exact exists_1404 h0 h1
  · exact exists_1405 h0 h1
  · exact exists_1406 h0 h1
  · exact exists_1407 h0 h1
private theorem block_1408_1432 (m : ℕ) (hlo : 1408 ≤ m) (hhi : m ≤ 1432) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_1408 h0 h1
  · exact exists_1409 h0 h1
  · exact exists_1410 h0 h1
  · exact exists_1411 h0 h1
  · exact exists_1412 h0 h1
  · exact exists_1413 h0 h1
  · exact exists_1414 h0 h1
  · exact exists_1415 h0 h1
  · exact exists_1416 h0 h1
  · exact exists_1417 h0 h1
  · exact exists_1418 h0 h1
  · exact exists_1419 h0 h1
  · exact exists_1420 h0 h1
  · exact exists_1421 h0 h1
  · exact exists_1422 h0 h1
  · exact exists_1423 h0 h1
  · exact exists_1424 h0 h1
  · exact exists_1425 h0 h1
  · exact exists_1426 h0 h1
  · exact exists_1427 h0 h1
  · exact exists_1428 h0 h1
  · exact exists_1429 h0 h1
  · exact exists_1430 h0 h1
  · exact exists_1431 h0 h1
  · exact exists_1432 h0 h1
private theorem block_1433_1457 (m : ℕ) (hlo : 1433 ≤ m) (hhi : m ≤ 1457) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_1433 h0 h1
  · exact exists_1434 h0 h1
  · exact exists_1435 h0 h1
  · exact exists_1436 h0 h1
  · exact exists_1437 h0 h1
  · exact exists_1438 h0 h1
  · exact exists_1439 h0 h1
  · exact exists_1440 h0 h1
  · exact exists_1441 h0 h1
  · exact exists_1442 h0 h1
  · exact exists_1443 h0 h1
  · exact exists_1444 h0 h1
  · exact exists_1445 h0 h1
  · exact exists_1446 h0 h1
  · exact exists_1447 h0 h1
  · exact exists_1448 h0 h1
  · exact exists_1449 h0 h1
  · exact exists_1450 h0 h1
  · exact exists_1451 h0 h1
  · exact exists_1452 h0 h1
  · exact exists_1453 h0 h1
  · exact exists_1454 h0 h1
  · exact exists_1455 h0 h1
  · exact exists_1456 h0 h1
  · exact exists_1457 h0 h1
private theorem block_1458_1482 (m : ℕ) (hlo : 1458 ≤ m) (hhi : m ≤ 1482) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_1458 h0 h1
  · exact exists_1459 h0 h1
  · exact exists_1460 h0 h1
  · exact exists_1461 h0 h1
  · exact exists_1462 h0 h1
  · exact exists_1463 h0 h1
  · exact exists_1464 h0 h1
  · exact exists_1465 h0 h1
  · exact exists_1466 h0 h1
  · exact exists_1467 h0 h1
  · exact exists_1468 h0 h1
  · exact exists_1469 h0 h1
  · exact exists_1470 h0 h1
  · exact exists_1471 h0 h1
  · exact exists_1472 h0 h1
  · exact exists_1473 h0 h1
  · exact exists_1474 h0 h1
  · exact exists_1475 h0 h1
  · exact exists_1476 h0 h1
  · exact exists_1477 h0 h1
  · exact exists_1478 h0 h1
  · exact exists_1479 h0 h1
  · exact exists_1480 h0 h1
  · exact exists_1481 h0 h1
  · exact exists_1482 h0 h1
private theorem block_1483_1507 (m : ℕ) (hlo : 1483 ≤ m) (hhi : m ≤ 1507) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_1483 h0 h1
  · exact exists_1484 h0 h1
  · exact exists_1485 h0 h1
  · exact exists_1486 h0 h1
  · exact exists_1487 h0 h1
  · exact exists_1488 h0 h1
  · exact exists_1489 h0 h1
  · exact exists_1490 h0 h1
  · exact exists_1491 h0 h1
  · exact exists_1492 h0 h1
  · exact exists_1493 h0 h1
  · exact exists_1494 h0 h1
  · exact exists_1495 h0 h1
  · exact exists_1496 h0 h1
  · exact exists_1497 h0 h1
  · exact exists_1498 h0 h1
  · exact exists_1499 h0 h1
  · exact exists_1500 h0 h1
  · exact exists_1501 h0 h1
  · exact exists_1502 h0 h1
  · exact exists_1503 h0 h1
  · exact exists_1504 h0 h1
  · exact exists_1505 h0 h1
  · exact exists_1506 h0 h1
  · exact exists_1507 h0 h1
private theorem block_1508_1532 (m : ℕ) (hlo : 1508 ≤ m) (hhi : m ≤ 1532) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_1508 h0 h1
  · exact exists_1509 h0 h1
  · exact exists_1510 h0 h1
  · exact exists_1511 h0 h1
  · exact exists_1512 h0 h1
  · exact exists_1513 h0 h1
  · exact exists_1514 h0 h1
  · exact exists_1515 h0 h1
  · exact exists_1516 h0 h1
  · exact exists_1517 h0 h1
  · exact exists_1518 h0 h1
  · exact exists_1519 h0 h1
  · exact exists_1520 h0 h1
  · exact exists_1521 h0 h1
  · exact exists_1522 h0 h1
  · exact exists_1523 h0 h1
  · exact exists_1524 h0 h1
  · exact exists_1525 h0 h1
  · exact exists_1526 h0 h1
  · exact exists_1527 h0 h1
  · exact exists_1528 h0 h1
  · exact exists_1529 h0 h1
  · exact exists_1530 h0 h1
  · exact exists_1531 h0 h1
  · exact exists_1532 h0 h1

private theorem of_range (m : ℕ) (hlo : 1383 ≤ m) (hN : m ≤ 1532) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  rcases Nat.lt_or_ge m 1408 with h1408 | h1408
  · exact block_1383_1407 m hlo (Nat.lt_succ_iff.mp h1408) h0 h1
  rcases Nat.lt_or_ge m 1433 with h1433 | h1433
  · exact block_1408_1432 m h1408 (Nat.lt_succ_iff.mp h1433) h0 h1
  rcases Nat.lt_or_ge m 1458 with h1458 | h1458
  · exact block_1433_1457 m h1433 (Nat.lt_succ_iff.mp h1458) h0 h1
  rcases Nat.lt_or_ge m 1483 with h1483 | h1483
  · exact block_1458_1482 m h1458 (Nat.lt_succ_iff.mp h1483) h0 h1
  rcases Nat.lt_or_ge m 1508 with h1508 | h1508
  · exact block_1483_1507 m h1483 (Nat.lt_succ_iff.mp h1508) h0 h1
  exact block_1508_1532 m h1508 hN h0 h1

def H1 : Prop := ∀ m : ℕ, 1382 < m → m ≤ 1532 → ¬ (3 * m + 2).Prime → ¬ (3 * m + 5).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime

def H2 : Prop := ∀ m : ℕ, 1532 < m → ¬ (3 * m + 2).Prime → ¬ (3 * m + 5).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1
  have hl : 1383 ≤ m := by omega
  exact of_range m hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0 a1
  by_cases hle : m ≤ 1532
  · exact h1 m hlo hle a0 a1
  · exact h2 m (by omega) a0 a1

end OMA.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
