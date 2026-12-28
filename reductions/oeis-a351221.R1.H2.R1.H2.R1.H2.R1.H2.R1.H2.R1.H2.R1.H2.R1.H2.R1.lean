import OMAReductions.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a351221.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1500 (cases in [1351, 1500]). -/

namespace OMA.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1351 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1351 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 5, 35, by norm_num, by norm_num⟩
private theorem exists_1352 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1352 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 47, 939, by norm_num, by norm_num⟩
private theorem exists_1353 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1353 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 29, by norm_num, by norm_num⟩
private theorem exists_1354 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1354 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 25, by norm_num, by norm_num⟩
private theorem exists_1355 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1355 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 9, 25, by norm_num, by norm_num⟩
private theorem exists_1356 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1356 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 11, 5, by norm_num, by norm_num⟩
private theorem exists_1357 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1357 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 11, 5, by norm_num, by norm_num⟩
private theorem exists_1358 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1358 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 31, 239, by norm_num, by norm_num⟩
private theorem exists_1359 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1359 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 35, 210, by norm_num, by norm_num⟩
private theorem exists_1360 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1360 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 4, 36, by norm_num, by norm_num⟩
private theorem exists_1361 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1361 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 10, 19, by norm_num, by norm_num⟩
private theorem exists_1362 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1362 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 10, 19, by norm_num, by norm_num⟩
private theorem exists_1363 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1363 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 19, 91, 3974, by norm_num, by norm_num⟩
private theorem exists_1364 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1364 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 7, 159, 1204, by norm_num, by norm_num⟩
private theorem exists_1365 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1365 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 0, 311, 5797, by norm_num, by norm_num⟩
private theorem exists_1366 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1366 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 29, 924, by norm_num, by norm_num⟩
private theorem exists_1367 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1367 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 32, by norm_num, by norm_num⟩
private theorem exists_1368 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1368 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 7, 32, by norm_num, by norm_num⟩
private theorem exists_1369 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1369 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 37, by norm_num, by norm_num⟩
private theorem exists_1370 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1370 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 37, by norm_num, by norm_num⟩
private theorem exists_1371 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1371 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 1, 37, by norm_num, by norm_num⟩
private theorem exists_1372 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1372 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 6, 34, by norm_num, by norm_num⟩
private theorem exists_1373 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1373 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 6, 34, by norm_num, by norm_num⟩
private theorem exists_1374 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1374 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 31, 241, by norm_num, by norm_num⟩
private theorem exists_1375 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1375 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 5, 29, 981, by norm_num, by norm_num⟩
private theorem exists_1376 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1376 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 4, 39, 157, by norm_num, by norm_num⟩
private theorem exists_1377 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1377 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 37, by norm_num, by norm_num⟩
private theorem exists_1378 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1378 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 2, 37, by norm_num, by norm_num⟩
private theorem exists_1379 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1379 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 8, 159, 1169, by norm_num, by norm_num⟩
private theorem exists_1380 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1380 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 11, 7, by norm_num, by norm_num⟩
private theorem exists_1381 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1381 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 11, 7, by norm_num, by norm_num⟩
private theorem exists_1382 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1382 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 11, 263, 6672, by norm_num, by norm_num⟩
private theorem exists_1383 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1383 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 5, 23, by norm_num, by norm_num⟩
private theorem exists_1384 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1384 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨20, 0, 4071, 145283, by norm_num, by norm_num⟩
private theorem exists_1385 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1385 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 8, 12, by norm_num, by norm_num⟩
private theorem exists_1386 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1386 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 6, 21, by norm_num, by norm_num⟩
private theorem exists_1387 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1387 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 3, 36, by norm_num, by norm_num⟩
private theorem exists_1388 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1388 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 10, 18, by norm_num, by norm_num⟩
private theorem exists_1389 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1389 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 23, 277, by norm_num, by norm_num⟩
private theorem exists_1390 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1390 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 23, 277, by norm_num, by norm_num⟩
private theorem exists_1391 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1391 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 6, 7, 205, by norm_num, by norm_num⟩
private theorem exists_1392 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1392 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 10, 23, 51, by norm_num, by norm_num⟩
private theorem exists_1393 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1393 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 14, 416, 9185, by norm_num, by norm_num⟩
private theorem exists_1394 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1394 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 6, 31, 113, by norm_num, by norm_num⟩
private theorem exists_1395 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1395 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 11, 8, by norm_num, by norm_num⟩
private theorem exists_1396 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1396 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 37, by norm_num, by norm_num⟩
private theorem exists_1397 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1397 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 3, 37, by norm_num, by norm_num⟩
private theorem exists_1398 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1398 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨11, 29, 217, 43262, by norm_num, by norm_num⟩
private theorem exists_1399 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1399 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 11, 2, by norm_num, by norm_num⟩
private theorem exists_1400 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1400 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 10, 20, by norm_num, by norm_num⟩
private theorem exists_1401 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1401 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 10, 20, by norm_num, by norm_num⟩
private theorem exists_1402 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1402 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 2, 951, by norm_num, by norm_num⟩
private theorem exists_1403 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1403 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 3, 155, 1422, by norm_num, by norm_num⟩
private theorem exists_1404 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1404 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 11, 3, by norm_num, by norm_num⟩
private theorem exists_1405 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1405 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 26, by norm_num, by norm_num⟩
private theorem exists_1406 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1406 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 9, 26, by norm_num, by norm_num⟩
private theorem exists_1407 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1407 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨12, 31, 143, 57540, by norm_num, by norm_num⟩
private theorem exists_1408 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1408 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 0, 447, 8737, by norm_num, by norm_num⟩
private theorem exists_1409 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1409 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 4, 89, 564, by norm_num, by norm_num⟩
private theorem exists_1410 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1410 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 8, 13, by norm_num, by norm_num⟩
private theorem exists_1411 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1411 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 11, 4, by norm_num, by norm_num⟩
private theorem exists_1412 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1412 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 30, by norm_num, by norm_num⟩
private theorem exists_1413 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1413 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 8, 30, by norm_num, by norm_num⟩
private theorem exists_1414 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1414 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 5, 35, by norm_num, by norm_num⟩
private theorem exists_1415 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1415 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 83, 678, by norm_num, by norm_num⟩
private theorem exists_1416 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1416 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 0, 2, 1016, by norm_num, by norm_num⟩
private theorem exists_1417 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1417 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 8, 29, by norm_num, by norm_num⟩
private theorem exists_1418 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1418 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 9, 25, by norm_num, by norm_num⟩
private theorem exists_1419 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1419 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨22, 3, 4571, 255694, by norm_num, by norm_num⟩
private theorem exists_1420 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1420 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 11, 5, by norm_num, by norm_num⟩
private theorem exists_1421 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1421 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 36, by norm_num, by norm_num⟩
private theorem exists_1422 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1422 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 5, 36, by norm_num, by norm_num⟩
private theorem exists_1423 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1423 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 3, 7, 300, by norm_num, by norm_num⟩
private theorem exists_1424 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1424 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 4, 36, by norm_num, by norm_num⟩
private theorem exists_1425 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1425 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 10, 19, by norm_num, by norm_num⟩
private theorem exists_1426 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1426 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 7, 113, 4552, by norm_num, by norm_num⟩
private theorem exists_1427 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1427 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 5, 39, 128, by norm_num, by norm_num⟩
private theorem exists_1428 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1428 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 0, 83, 685, by norm_num, by norm_num⟩
private theorem exists_1429 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1429 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 6, 22, by norm_num, by norm_num⟩
private theorem exists_1430 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1430 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 5, 24, by norm_num, by norm_num⟩
private theorem exists_1431 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1431 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 11, 10, by norm_num, by norm_num⟩
private theorem exists_1432 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1432 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 33, by norm_num, by norm_num⟩
private theorem exists_1433 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1433 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 4, 37, by norm_num, by norm_num⟩
private theorem exists_1434 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1434 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 4, 37, by norm_num, by norm_num⟩
private theorem exists_1435 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1435 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 13, 215, 7224, by norm_num, by norm_num⟩
private theorem exists_1436 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1436 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 6, 34, by norm_num, by norm_num⟩
private theorem exists_1437 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1437 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 8, 14, by norm_num, by norm_num⟩
private theorem exists_1438 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1438 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 5, 11, 274, by norm_num, by norm_num⟩
private theorem exists_1439 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1439 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 10, 23, 192, by norm_num, by norm_num⟩
private theorem exists_1440 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1440 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 35, 222, by norm_num, by norm_num⟩
private theorem exists_1441 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1441 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 6, 35, by norm_num, by norm_num⟩
private theorem exists_1442 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1442 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 6, 35, by norm_num, by norm_num⟩
private theorem exists_1443 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1443 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 8, 367, 4199, by norm_num, by norm_num⟩
private theorem exists_1444 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1444 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 38, by norm_num, by norm_num⟩
private theorem exists_1445 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1445 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 38, by norm_num, by norm_num⟩
private theorem exists_1446 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1446 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 1, 38, by norm_num, by norm_num⟩
private theorem exists_1447 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1447 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨22, 42, 4407, 270149, by norm_num, by norm_num⟩
private theorem exists_1448 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1448 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 10, 22, 212, by norm_num, by norm_num⟩
private theorem exists_1449 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1449 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 4, 80, 735, by norm_num, by norm_num⟩
private theorem exists_1450 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1450 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 7, 93, 4662, by norm_num, by norm_num⟩
private theorem exists_1451 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1451 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 7, 51, 2386, by norm_num, by norm_num⟩
private theorem exists_1452 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1452 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 38, by norm_num, by norm_num⟩
private theorem exists_1453 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1453 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 2, 38, by norm_num, by norm_num⟩
private theorem exists_1454 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1454 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 14, 359, 3747, by norm_num, by norm_num⟩
private theorem exists_1455 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1455 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 27, 725, 2179, by norm_num, by norm_num⟩
private theorem exists_1456 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1456 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨14, 46, 671, 34447, by norm_num, by norm_num⟩
private theorem exists_1457 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1457 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 0, 151, 1589, by norm_num, by norm_num⟩
private theorem exists_1458 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1458 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 27, by norm_num, by norm_num⟩
private theorem exists_1459 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1459 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 9, 27, by norm_num, by norm_num⟩
private theorem exists_1460 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1460 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 3, 37, by norm_num, by norm_num⟩
private theorem exists_1461 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1461 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 46, 922, by norm_num, by norm_num⟩
private theorem exists_1462 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1462 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 9, 2, by norm_num, by norm_num⟩
private theorem exists_1463 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1463 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 4, 159, 4340, by norm_num, by norm_num⟩
private theorem exists_1464 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1464 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 10, 20, by norm_num, by norm_num⟩
private theorem exists_1465 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1465 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 11, 230, 2992, by norm_num, by norm_num⟩
private theorem exists_1466 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1466 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 2, 27, by norm_num, by norm_num⟩
private theorem exists_1467 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1467 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 9, 3, by norm_num, by norm_num⟩
private theorem exists_1468 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1468 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 35, 226, by norm_num, by norm_num⟩
private theorem exists_1469 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1469 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 9, 26, by norm_num, by norm_num⟩
private theorem exists_1470 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1470 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨10, 28, 775, 22861, by norm_num, by norm_num⟩
private theorem exists_1471 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1471 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 38, by norm_num, by norm_num⟩
private theorem exists_1472 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1472 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 3, 38, by norm_num, by norm_num⟩
private theorem exists_1473 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1473 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 31, by norm_num, by norm_num⟩
private theorem exists_1474 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1474 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 8, 31, by norm_num, by norm_num⟩
private theorem exists_1475 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1475 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 11, 12, by norm_num, by norm_num⟩
private theorem exists_1476 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1476 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 11, 12, by norm_num, by norm_num⟩
private theorem exists_1477 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1477 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 2, 47, 8295, by norm_num, by norm_num⟩
private theorem exists_1478 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1478 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 7, 307, by norm_num, by norm_num⟩
private theorem exists_1479 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1479 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 5, 25, by norm_num, by norm_num⟩
private theorem exists_1480 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1480 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 6, 2, 1016, by norm_num, by norm_num⟩
private theorem exists_1481 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1481 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 4, 1039, by norm_num, by norm_num⟩
private theorem exists_1482 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1482 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 92, 429, by norm_num, by norm_num⟩
private theorem exists_1483 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1483 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 9, 5, by norm_num, by norm_num⟩
private theorem exists_1484 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1484 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 10, 22, by norm_num, by norm_num⟩
private theorem exists_1485 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1485 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 10, 22, by norm_num, by norm_num⟩
private theorem exists_1486 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1486 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 39, 189, by norm_num, by norm_num⟩
private theorem exists_1487 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1487 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 5, 43, 6, by norm_num, by norm_num⟩
private theorem exists_1488 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1488 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 5, 43, 10, by norm_num, by norm_num⟩
private theorem exists_1489 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1489 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 86, 576, by norm_num, by norm_num⟩
private theorem exists_1490 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1490 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 3, 253, 2662, by norm_num, by norm_num⟩
private theorem exists_1491 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1491 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 2, 367, 4487, by norm_num, by norm_num⟩
private theorem exists_1492 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1492 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 3, 27, 274, by norm_num, by norm_num⟩
private theorem exists_1493 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1493 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 9, 250, 2678, by norm_num, by norm_num⟩
private theorem exists_1494 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1494 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 37, by norm_num, by norm_num⟩
private theorem exists_1495 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1495 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 5, 37, by norm_num, by norm_num⟩
private theorem exists_1496 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1496 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 7, 33, by norm_num, by norm_num⟩
private theorem exists_1497 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1497 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 4, 37, by norm_num, by norm_num⟩
private theorem exists_1498 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1498 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 5, 26, 1029, by norm_num, by norm_num⟩
private theorem exists_1499 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1499 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 34, by norm_num, by norm_num⟩
private theorem exists_1500 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1500 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 11, 13, by norm_num, by norm_num⟩

private theorem block_1351_1375 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1375) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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

def H1 : Prop := ∀ n : ℕ, 1350 < n → n ≤ 1500 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2

def H2 : Prop := ∀ n : ℕ, 1500 < n → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1351 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1500
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
