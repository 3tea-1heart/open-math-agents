import OMAReductions.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a219842.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1521 (cases in [1372, 1521]). -/

namespace OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1372 (hup : 1372 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1372 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨10, 1362, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1373 (hup : 1373 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1373 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1370, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 (hup : 1374 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1374 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1369, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1375 (hup : 1375 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1375 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1374, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1376 (hup : 1376 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1376 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1371, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1377 (hup : 1377 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1377 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1376, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1378 (hup : 1378 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1378 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1374, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1379 (hup : 1379 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1379 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1380 (hup : 1380 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1380 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1377, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1381 (hup : 1381 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1381 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1378, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 (hup : 1382 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1382 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1380, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1383 (hup : 1383 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1383 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1378, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1384 (hup : 1384 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1384 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1383, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1385 (hup : 1385 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1385 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1382, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1386 (hup : 1386 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1386 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1382, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1387 (hup : 1387 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1387 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1381, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1388 (hup : 1388 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1388 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1385, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1389 (hup : 1389 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1389 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1388, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 (hup : 1390 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1390 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 1381, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1391 (hup : 1391 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1391 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1392 (hup : 1392 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1392 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1386, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1393 (hup : 1393 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1393 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 (hup : 1394 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1394 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1392, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1395 (hup : 1395 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1395 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1394, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1396 (hup : 1396 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1396 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1395, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1397 (hup : 1397 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1397 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1395, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1398 (hup : 1398 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1398 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1393, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1399 (hup : 1399 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1399 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1398, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 (hup : 1400 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1400 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1394, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1401 (hup : 1401 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1401 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1400, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 (hup : 1402 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1402 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1403 (hup : 1403 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1403 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨15, 1388, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1404 (hup : 1404 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1404 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 1397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1405 (hup : 1405 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1405 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨10, 1395, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1406 (hup : 1406 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1406 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1403, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1407 (hup : 1407 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1407 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨10, 1397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 (hup : 1408 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1408 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1405, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1409 (hup : 1409 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1409 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨11, 1398, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 (hup : 1410 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1410 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1409, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1411 (hup : 1411 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1411 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1407, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 (hup : 1412 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1412 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1410, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1413 (hup : 1413 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1413 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1410, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1414 (hup : 1414 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1414 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1411, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1415 (hup : 1415 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1415 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1413, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 (hup : 1416 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1416 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1414, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1417 (hup : 1417 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1417 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1416, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1418 (hup : 1418 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1418 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨14, 1404, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1419 (hup : 1419 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1419 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1418, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1420 (hup : 1420 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1420 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1416, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1421 (hup : 1421 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1421 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1415, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1422 (hup : 1422 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1422 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1423 (hup : 1423 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1423 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1424 (hup : 1424 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1424 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1422, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1425 (hup : 1425 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1425 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1426 (hup : 1426 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1426 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1425, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1427 (hup : 1427 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1427 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1425, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 (hup : 1428 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1428 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1424, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1429 (hup : 1429 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1429 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1428, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1430 (hup : 1430 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1430 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1431 (hup : 1431 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1431 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1430, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1432 (hup : 1432 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1432 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨21, 1411, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1433 (hup : 1433 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1433 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1430, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1434 (hup : 1434 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1434 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1428, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1435 (hup : 1435 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1435 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 1428, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1436 (hup : 1436 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1436 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1434, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1437 (hup : 1437 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1437 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1435, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1438 (hup : 1438 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1438 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨19, 1419, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1439 (hup : 1439 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1439 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1437, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 (hup : 1440 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1440 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1439, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1441 (hup : 1441 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1441 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1438, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1442 (hup : 1442 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1442 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨35, 1407, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1443 (hup : 1443 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1443 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1440, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1444 (hup : 1444 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1444 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1443, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1445 (hup : 1445 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1445 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1440, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1446 (hup : 1446 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1446 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1441, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1447 (hup : 1447 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1447 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1441, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 (hup : 1448 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1448 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1443, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1449 (hup : 1449 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1449 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1448, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1450 (hup : 1450 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1450 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 1441, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1451 (hup : 1451 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1451 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1448, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 (hup : 1452 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1452 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1451, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1453 (hup : 1453 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1453 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1449, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1454 (hup : 1454 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1454 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1451, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1455 (hup : 1455 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1455 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1454, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1456 (hup : 1456 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1456 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1453, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1457 (hup : 1457 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1457 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1455, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1458 (hup : 1458 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1458 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1455, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1459 (hup : 1459 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1459 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1458, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1460 (hup : 1460 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1460 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1455, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1461 (hup : 1461 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1461 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1457, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1462 (hup : 1462 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1462 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨15, 1447, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1463 (hup : 1463 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1463 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1460, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1464 (hup : 1464 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1464 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1463, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1465 (hup : 1465 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1465 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1461, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1466 (hup : 1466 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1466 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1464, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1467 (hup : 1467 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1467 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1465, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1468 (hup : 1468 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1468 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 1459, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1469 (hup : 1469 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1469 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1470 (hup : 1470 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1470 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1469, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1471 (hup : 1471 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1471 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1465, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 (hup : 1472 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1472 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1470, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1473 (hup : 1473 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1473 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1470, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1474 (hup : 1474 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1474 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 1465, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1475 (hup : 1475 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1475 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 1467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1476 (hup : 1476 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1476 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1474, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1477 (hup : 1477 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1477 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1476, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1478 (hup : 1478 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1478 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1473, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1479 (hup : 1479 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1479 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1478, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1480 (hup : 1480 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1480 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1477, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1481 (hup : 1481 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1481 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 1472, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 (hup : 1482 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1482 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1481, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1483 (hup : 1483 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1483 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1479, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1484 (hup : 1484 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1484 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1481, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1485 (hup : 1485 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1485 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1484, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1486 (hup : 1486 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1486 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1485, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1487 (hup : 1487 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1487 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1482, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1488 (hup : 1488 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1488 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1483, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1489 (hup : 1489 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1489 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 1482, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1490 (hup : 1490 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1490 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1488, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1491 (hup : 1491 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1491 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1488, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1492 (hup : 1492 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1492 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨10, 1482, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1493 (hup : 1493 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1493 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1490, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1494 (hup : 1494 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1494 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1489, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1495 (hup : 1495 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1495 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1483, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1496 (hup : 1496 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1496 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1490, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1497 (hup : 1497 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1497 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1495, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1498 (hup : 1498 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1498 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1495, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1499 (hup : 1499 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1499 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 1491, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 (hup : 1500 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1500 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1501 (hup : 1501 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1501 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1500, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1502 (hup : 1502 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1502 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨11, 1491, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1503 (hup : 1503 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1503 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1500, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 (hup : 1504 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1504 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1501, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1505 (hup : 1505 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1505 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1502, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1506 (hup : 1506 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1506 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1505, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1507 (hup : 1507 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1507 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1501, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1508 (hup : 1508 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1508 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1509 (hup : 1509 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1509 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1507, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 (hup : 1510 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1510 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1509, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1511 (hup : 1511 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1511 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1509, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 (hup : 1512 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1512 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1513 (hup : 1513 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1513 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1509, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 (hup : 1514 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1514 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1515 (hup : 1515 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1515 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1513, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 (hup : 1516 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1516 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1512, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1517 (hup : 1517 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1517 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1512, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 (hup : 1518 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1518 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1515, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1519 (hup : 1519 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1519 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1518, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 (hup : 1520 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1520 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1518, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1521 (hup : 1521 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1521 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1520, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1372_1396 (n : ℕ) (hlo : 1372 ≤ n) (hhi : n ≤ 1396) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_1372 h0
  · exact exists_1373 h0
  · exact exists_1374 h0
  · exact exists_1375 h0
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
private theorem block_1397_1421 (n : ℕ) (hlo : 1397 ≤ n) (hhi : n ≤ 1421) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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
private theorem block_1422_1446 (n : ℕ) (hlo : 1422 ≤ n) (hhi : n ≤ 1446) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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
private theorem block_1447_1471 (n : ℕ) (hlo : 1447 ≤ n) (hhi : n ≤ 1471) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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
private theorem block_1472_1496 (n : ℕ) (hlo : 1472 ≤ n) (hhi : n ≤ 1496) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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
private theorem block_1497_1521 (n : ℕ) (hlo : 1497 ≤ n) (hhi : n ≤ 1521) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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

private theorem of_range (n : ℕ) (hlo : 1372 ≤ n) (hN : n ≤ 1521) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  rcases Nat.lt_or_ge n 1397 with h1397 | h1397
  · exact block_1372_1396 n hlo (Nat.lt_succ_iff.mp h1397) h0
  rcases Nat.lt_or_ge n 1422 with h1422 | h1422
  · exact block_1397_1421 n h1397 (Nat.lt_succ_iff.mp h1422) h0
  rcases Nat.lt_or_ge n 1447 with h1447 | h1447
  · exact block_1422_1446 n h1422 (Nat.lt_succ_iff.mp h1447) h0
  rcases Nat.lt_or_ge n 1472 with h1472 | h1472
  · exact block_1447_1471 n h1447 (Nat.lt_succ_iff.mp h1472) h0
  rcases Nat.lt_or_ge n 1497 with h1497 | h1497
  · exact block_1472_1496 n h1472 (Nat.lt_succ_iff.mp h1497) h0
  exact block_1497_1521 n h1497 hN h0

def H1 : Prop := ∀ n : ℕ, 1371 < n → n ≤ 1521 → n ≤ 100000000 → ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

def H2 : Prop := ∀ n : ℕ, 1521 < n → n ≤ 100000000 → ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1372 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1521
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
