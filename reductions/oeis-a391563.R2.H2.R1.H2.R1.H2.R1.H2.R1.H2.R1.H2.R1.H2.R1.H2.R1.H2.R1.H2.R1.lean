import OMAReductions.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a391563.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1520 (cases in [1371, 1520]). -/

namespace OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1371 (hc1 : Odd 1371) (hc2 : ¬ (1371 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1371 :=
  by exact ⟨1279, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_1372 (hc1 : Odd 1372) (hc2 : ¬ (1372 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1372 :=
  by exact absurd hc1 (by decide)
private theorem exists_1373 (hc1 : Odd 1373) (hc2 : ¬ (1373 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1373 :=
  by exact ⟨1297, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_1374 (hc1 : Odd 1374) (hc2 : ¬ (1374 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1374 :=
  by exact absurd hc1 (by decide)
private theorem exists_1375 (hc1 : Odd 1375) (hc2 : ¬ (1375 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1375 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1376 (hc1 : Odd 1376) (hc2 : ¬ (1376 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1376 :=
  by exact absurd hc1 (by decide)
private theorem exists_1377 (hc1 : Odd 1377) (hc2 : ¬ (1377 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1377 :=
  by exact ⟨1303, 47, by norm_num, by norm_num, by decide⟩
private theorem exists_1378 (hc1 : Odd 1378) (hc2 : ¬ (1378 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1378 :=
  by exact absurd hc1 (by decide)
private theorem exists_1379 (hc1 : Odd 1379) (hc2 : ¬ (1379 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1379 :=
  by exact ⟨1303, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_1380 (hc1 : Odd 1380) (hc2 : ¬ (1380 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1380 :=
  by exact absurd hc1 (by decide)
private theorem exists_1381 (hc1 : Odd 1381) (hc2 : ¬ (1381 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1381 :=
  by exact ⟨1289, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_1382 (hc1 : Odd 1382) (hc2 : ¬ (1382 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1382 :=
  by exact absurd hc1 (by decide)
private theorem exists_1383 (hc1 : Odd 1383) (hc2 : ¬ (1383 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1383 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1384 (hc1 : Odd 1384) (hc2 : ¬ (1384 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1384 :=
  by exact absurd hc1 (by decide)
private theorem exists_1385 (hc1 : Odd 1385) (hc2 : ¬ (1385 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1385 :=
  by exact ⟨1063, 223, by norm_num, by norm_num, by decide⟩
private theorem exists_1386 (hc1 : Odd 1386) (hc2 : ¬ (1386 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1386 :=
  by exact absurd hc1 (by decide)
private theorem exists_1387 (hc1 : Odd 1387) (hc2 : ¬ (1387 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1387 :=
  by exact ⟨1373, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_1388 (hc1 : Odd 1388) (hc2 : ¬ (1388 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1388 :=
  by exact absurd hc1 (by decide)
private theorem exists_1389 (hc1 : Odd 1389) (hc2 : ¬ (1389 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1389 :=
  by exact ⟨1297, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_1390 (hc1 : Odd 1390) (hc2 : ¬ (1390 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1390 :=
  by exact absurd hc1 (by decide)
private theorem exists_1391 (hc1 : Odd 1391) (hc2 : ¬ (1391 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1391 :=
  by exact ⟨1279, 211, by norm_num, by norm_num, by decide⟩
private theorem exists_1392 (hc1 : Odd 1392) (hc2 : ¬ (1392 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1392 :=
  by exact absurd hc1 (by decide)
private theorem exists_1393 (hc1 : Odd 1393) (hc2 : ¬ (1393 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1393 :=
  by exact ⟨1361, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1394 (hc1 : Odd 1394) (hc2 : ¬ (1394 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1394 :=
  by exact absurd hc1 (by decide)
private theorem exists_1395 (hc1 : Odd 1395) (hc2 : ¬ (1395 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1395 :=
  by exact ⟨1303, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_1396 (hc1 : Odd 1396) (hc2 : ¬ (1396 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1396 :=
  by exact absurd hc1 (by decide)
private theorem exists_1397 (hc1 : Odd 1397) (hc2 : ¬ (1397 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1397 :=
  by exact ⟨1381, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1398 (hc1 : Odd 1398) (hc2 : ¬ (1398 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1398 :=
  by exact absurd hc1 (by decide)
private theorem exists_1399 (hc1 : Odd 1399) (hc2 : ¬ (1399 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1399 :=
  by exact ⟨1367, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1400 (hc1 : Odd 1400) (hc2 : ¬ (1400 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1400 :=
  by exact absurd hc1 (by decide)
private theorem exists_1401 (hc1 : Odd 1401) (hc2 : ¬ (1401 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1401 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1402 (hc1 : Odd 1402) (hc2 : ¬ (1402 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1402 :=
  by exact absurd hc1 (by decide)
private theorem exists_1403 (hc1 : Odd 1403) (hc2 : ¬ (1403 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1403 :=
  by exact ⟨1327, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_1404 (hc1 : Odd 1404) (hc2 : ¬ (1404 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1404 :=
  by exact absurd hc1 (by decide)
private theorem exists_1405 (hc1 : Odd 1405) (hc2 : ¬ (1405 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1405 :=
  by exact ⟨1373, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1406 (hc1 : Odd 1406) (hc2 : ¬ (1406 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1406 :=
  by exact absurd hc1 (by decide)
private theorem exists_1407 (hc1 : Odd 1407) (hc2 : ¬ (1407 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1407 :=
  by exact ⟨1373, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1408 (hc1 : Odd 1408) (hc2 : ¬ (1408 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1408 :=
  by exact absurd hc1 (by decide)
private theorem exists_1409 (hc1 : Odd 1409) (hc2 : ¬ (1409 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1409 :=
  by exact ⟨1297, 211, by norm_num, by norm_num, by decide⟩
private theorem exists_1410 (hc1 : Odd 1410) (hc2 : ¬ (1410 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1410 :=
  by exact absurd hc1 (by decide)
private theorem exists_1411 (hc1 : Odd 1411) (hc2 : ¬ (1411 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1411 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1412 (hc1 : Odd 1412) (hc2 : ¬ (1412 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1412 :=
  by exact absurd hc1 (by decide)
private theorem exists_1413 (hc1 : Odd 1413) (hc2 : ¬ (1413 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1413 :=
  by exact ⟨1381, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1414 (hc1 : Odd 1414) (hc2 : ¬ (1414 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1414 :=
  by exact absurd hc1 (by decide)
private theorem exists_1415 (hc1 : Odd 1415) (hc2 : ¬ (1415 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1415 :=
  by exact ⟨1381, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1416 (hc1 : Odd 1416) (hc2 : ¬ (1416 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1416 :=
  by exact absurd hc1 (by decide)
private theorem exists_1417 (hc1 : Odd 1417) (hc2 : ¬ (1417 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1417 :=
  by exact ⟨1319, 89, by norm_num, by norm_num, by decide⟩
private theorem exists_1418 (hc1 : Odd 1418) (hc2 : ¬ (1418 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1418 :=
  by exact absurd hc1 (by decide)
private theorem exists_1419 (hc1 : Odd 1419) (hc2 : ¬ (1419 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1419 :=
  by exact ⟨1327, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_1420 (hc1 : Odd 1420) (hc2 : ¬ (1420 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1420 :=
  by exact absurd hc1 (by decide)
private theorem exists_1421 (hc1 : Odd 1421) (hc2 : ¬ (1421 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1421 :=
  by exact ⟨499, 229, by norm_num, by norm_num, by decide⟩
private theorem exists_1422 (hc1 : Odd 1422) (hc2 : ¬ (1422 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1422 :=
  by exact absurd hc1 (by decide)
private theorem exists_1423 (hc1 : Odd 1423) (hc2 : ¬ (1423 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1423 :=
  by exact ⟨1409, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_1424 (hc1 : Odd 1424) (hc2 : ¬ (1424 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1424 :=
  by exact absurd hc1 (by decide)
private theorem exists_1425 (hc1 : Odd 1425) (hc2 : ¬ (1425 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1425 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1426 (hc1 : Odd 1426) (hc2 : ¬ (1426 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1426 :=
  by exact absurd hc1 (by decide)
private theorem exists_1427 (hc1 : Odd 1427) (hc2 : ¬ (1427 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1427 :=
  by exact ⟨523, 409, by norm_num, by norm_num, by decide⟩
private theorem exists_1428 (hc1 : Odd 1428) (hc2 : ¬ (1428 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1428 :=
  by exact absurd hc1 (by decide)
private theorem exists_1429 (hc1 : Odd 1429) (hc2 : ¬ (1429 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1429 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1430 (hc1 : Odd 1430) (hc2 : ¬ (1430 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1430 :=
  by exact absurd hc1 (by decide)
private theorem exists_1431 (hc1 : Odd 1431) (hc2 : ¬ (1431 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1431 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1432 (hc1 : Odd 1432) (hc2 : ¬ (1432 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1432 :=
  by exact absurd hc1 (by decide)
private theorem exists_1433 (hc1 : Odd 1433) (hc2 : ¬ (1433 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1433 :=
  by exact ⟨1399, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1434 (hc1 : Odd 1434) (hc2 : ¬ (1434 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1434 :=
  by exact absurd hc1 (by decide)
private theorem exists_1435 (hc1 : Odd 1435) (hc2 : ¬ (1435 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1435 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1436 (hc1 : Odd 1436) (hc2 : ¬ (1436 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1436 :=
  by exact absurd hc1 (by decide)
private theorem exists_1437 (hc1 : Odd 1437) (hc2 : ¬ (1437 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1437 :=
  by exact ⟨1423, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_1438 (hc1 : Odd 1438) (hc2 : ¬ (1438 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1438 :=
  by exact absurd hc1 (by decide)
private theorem exists_1439 (hc1 : Odd 1439) (hc2 : ¬ (1439 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1439 :=
  by exact ⟨1423, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1440 (hc1 : Odd 1440) (hc2 : ¬ (1440 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1440 :=
  by exact absurd hc1 (by decide)
private theorem exists_1441 (hc1 : Odd 1441) (hc2 : ¬ (1441 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1441 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1442 (hc1 : Odd 1442) (hc2 : ¬ (1442 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1442 :=
  by exact absurd hc1 (by decide)
private theorem exists_1443 (hc1 : Odd 1443) (hc2 : ¬ (1443 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1443 :=
  by exact ⟨1429, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_1444 (hc1 : Odd 1444) (hc2 : ¬ (1444 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1444 :=
  by exact absurd hc1 (by decide)
private theorem exists_1445 (hc1 : Odd 1445) (hc2 : ¬ (1445 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1445 :=
  by exact ⟨1429, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1446 (hc1 : Odd 1446) (hc2 : ¬ (1446 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1446 :=
  by exact absurd hc1 (by decide)
private theorem exists_1447 (hc1 : Odd 1447) (hc2 : ¬ (1447 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1447 :=
  by exact ⟨1433, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_1448 (hc1 : Odd 1448) (hc2 : ¬ (1448 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1448 :=
  by exact absurd hc1 (by decide)
private theorem exists_1449 (hc1 : Odd 1449) (hc2 : ¬ (1449 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1449 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1450 (hc1 : Odd 1450) (hc2 : ¬ (1450 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1450 :=
  by exact absurd hc1 (by decide)
private theorem exists_1451 (hc1 : Odd 1451) (hc2 : ¬ (1451 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1451 :=
  by exact ⟨1129, 223, by norm_num, by norm_num, by decide⟩
private theorem exists_1452 (hc1 : Odd 1452) (hc2 : ¬ (1452 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1452 :=
  by exact absurd hc1 (by decide)
private theorem exists_1453 (hc1 : Odd 1453) (hc2 : ¬ (1453 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1453 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1454 (hc1 : Odd 1454) (hc2 : ¬ (1454 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1454 :=
  by exact absurd hc1 (by decide)
private theorem exists_1455 (hc1 : Odd 1455) (hc2 : ¬ (1455 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1455 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1456 (hc1 : Odd 1456) (hc2 : ¬ (1456 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1456 :=
  by exact absurd hc1 (by decide)
private theorem exists_1457 (hc1 : Odd 1457) (hc2 : ¬ (1457 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1457 :=
  by exact ⟨1423, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1458 (hc1 : Odd 1458) (hc2 : ¬ (1458 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1458 :=
  by exact absurd hc1 (by decide)
private theorem exists_1459 (hc1 : Odd 1459) (hc2 : ¬ (1459 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1459 :=
  by exact ⟨1427, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1460 (hc1 : Odd 1460) (hc2 : ¬ (1460 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1460 :=
  by exact absurd hc1 (by decide)
private theorem exists_1461 (hc1 : Odd 1461) (hc2 : ¬ (1461 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1461 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1462 (hc1 : Odd 1462) (hc2 : ¬ (1462 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1462 :=
  by exact absurd hc1 (by decide)
private theorem exists_1463 (hc1 : Odd 1463) (hc2 : ¬ (1463 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1463 :=
  by exact ⟨1429, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1464 (hc1 : Odd 1464) (hc2 : ¬ (1464 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1464 :=
  by exact absurd hc1 (by decide)
private theorem exists_1465 (hc1 : Odd 1465) (hc2 : ¬ (1465 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1465 :=
  by exact ⟨1433, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1466 (hc1 : Odd 1466) (hc2 : ¬ (1466 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1466 :=
  by exact absurd hc1 (by decide)
private theorem exists_1467 (hc1 : Odd 1467) (hc2 : ¬ (1467 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1467 :=
  by exact ⟨1453, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_1468 (hc1 : Odd 1468) (hc2 : ¬ (1468 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1468 :=
  by exact absurd hc1 (by decide)
private theorem exists_1469 (hc1 : Odd 1469) (hc2 : ¬ (1469 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1469 :=
  by exact ⟨1453, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1470 (hc1 : Odd 1470) (hc2 : ¬ (1470 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1470 :=
  by exact absurd hc1 (by decide)
private theorem exists_1471 (hc1 : Odd 1471) (hc2 : ¬ (1471 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1471 :=
  by exact ⟨1439, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1472 (hc1 : Odd 1472) (hc2 : ¬ (1472 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1472 :=
  by exact absurd hc1 (by decide)
private theorem exists_1473 (hc1 : Odd 1473) (hc2 : ¬ (1473 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1473 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1474 (hc1 : Odd 1474) (hc2 : ¬ (1474 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1474 :=
  by exact absurd hc1 (by decide)
private theorem exists_1475 (hc1 : Odd 1475) (hc2 : ¬ (1475 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1475 :=
  by exact ⟨1459, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1476 (hc1 : Odd 1476) (hc2 : ¬ (1476 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1476 :=
  by exact absurd hc1 (by decide)
private theorem exists_1477 (hc1 : Odd 1477) (hc2 : ¬ (1477 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1477 :=
  by exact ⟨1439, 83, by norm_num, by norm_num, by decide⟩
private theorem exists_1478 (hc1 : Odd 1478) (hc2 : ¬ (1478 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1478 :=
  by exact absurd hc1 (by decide)
private theorem exists_1479 (hc1 : Odd 1479) (hc2 : ¬ (1479 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1479 :=
  by exact ⟨1447, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1480 (hc1 : Odd 1480) (hc2 : ¬ (1480 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1480 :=
  by exact absurd hc1 (by decide)
private theorem exists_1481 (hc1 : Odd 1481) (hc2 : ¬ (1481 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1481 :=
  by exact ⟨1447, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1482 (hc1 : Odd 1482) (hc2 : ¬ (1482 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1482 :=
  by exact absurd hc1 (by decide)
private theorem exists_1483 (hc1 : Odd 1483) (hc2 : ¬ (1483 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1483 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1484 (hc1 : Odd 1484) (hc2 : ¬ (1484 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1484 :=
  by exact absurd hc1 (by decide)
private theorem exists_1485 (hc1 : Odd 1485) (hc2 : ¬ (1485 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1485 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1486 (hc1 : Odd 1486) (hc2 : ¬ (1486 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1486 :=
  by exact absurd hc1 (by decide)
private theorem exists_1487 (hc1 : Odd 1487) (hc2 : ¬ (1487 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1487 :=
  by exact ⟨1453, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1488 (hc1 : Odd 1488) (hc2 : ¬ (1488 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1488 :=
  by exact absurd hc1 (by decide)
private theorem exists_1489 (hc1 : Odd 1489) (hc2 : ¬ (1489 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1489 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1490 (hc1 : Odd 1490) (hc2 : ¬ (1490 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1490 :=
  by exact absurd hc1 (by decide)
private theorem exists_1491 (hc1 : Odd 1491) (hc2 : ¬ (1491 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1491 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1492 (hc1 : Odd 1492) (hc2 : ¬ (1492 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1492 :=
  by exact absurd hc1 (by decide)
private theorem exists_1493 (hc1 : Odd 1493) (hc2 : ¬ (1493 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1493 :=
  by exact ⟨1459, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1494 (hc1 : Odd 1494) (hc2 : ¬ (1494 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1494 :=
  by exact absurd hc1 (by decide)
private theorem exists_1495 (hc1 : Odd 1495) (hc2 : ¬ (1495 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1495 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1496 (hc1 : Odd 1496) (hc2 : ¬ (1496 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1496 :=
  by exact absurd hc1 (by decide)
private theorem exists_1497 (hc1 : Odd 1497) (hc2 : ¬ (1497 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1497 :=
  by exact ⟨1483, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_1498 (hc1 : Odd 1498) (hc2 : ¬ (1498 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1498 :=
  by exact absurd hc1 (by decide)
private theorem exists_1499 (hc1 : Odd 1499) (hc2 : ¬ (1499 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1499 :=
  by exact ⟨1483, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1500 (hc1 : Odd 1500) (hc2 : ¬ (1500 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1500 :=
  by exact absurd hc1 (by decide)
private theorem exists_1501 (hc1 : Odd 1501) (hc2 : ¬ (1501 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1501 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1502 (hc1 : Odd 1502) (hc2 : ¬ (1502 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1502 :=
  by exact absurd hc1 (by decide)
private theorem exists_1503 (hc1 : Odd 1503) (hc2 : ¬ (1503 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1503 :=
  by exact ⟨1471, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1504 (hc1 : Odd 1504) (hc2 : ¬ (1504 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1504 :=
  by exact absurd hc1 (by decide)
private theorem exists_1505 (hc1 : Odd 1505) (hc2 : ¬ (1505 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1505 :=
  by exact ⟨1471, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1506 (hc1 : Odd 1506) (hc2 : ¬ (1506 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1506 :=
  by exact absurd hc1 (by decide)
private theorem exists_1507 (hc1 : Odd 1507) (hc2 : ¬ (1507 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1507 :=
  by exact ⟨1493, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_1508 (hc1 : Odd 1508) (hc2 : ¬ (1508 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1508 :=
  by exact absurd hc1 (by decide)
private theorem exists_1509 (hc1 : Odd 1509) (hc2 : ¬ (1509 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1509 :=
  by exact ⟨1493, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1510 (hc1 : Odd 1510) (hc2 : ¬ (1510 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1510 :=
  by exact absurd hc1 (by decide)
private theorem exists_1511 (hc1 : Odd 1511) (hc2 : ¬ (1511 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1511 :=
  by exact ⟨1399, 211, by norm_num, by norm_num, by decide⟩
private theorem exists_1512 (hc1 : Odd 1512) (hc2 : ¬ (1512 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1512 :=
  by exact absurd hc1 (by decide)
private theorem exists_1513 (hc1 : Odd 1513) (hc2 : ¬ (1513 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1513 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1514 (hc1 : Odd 1514) (hc2 : ¬ (1514 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1514 :=
  by exact absurd hc1 (by decide)
private theorem exists_1515 (hc1 : Odd 1515) (hc2 : ¬ (1515 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1515 :=
  by exact ⟨1483, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1516 (hc1 : Odd 1516) (hc2 : ¬ (1516 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1516 :=
  by exact absurd hc1 (by decide)
private theorem exists_1517 (hc1 : Odd 1517) (hc2 : ¬ (1517 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1517 :=
  by exact ⟨1483, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1518 (hc1 : Odd 1518) (hc2 : ¬ (1518 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1518 :=
  by exact absurd hc1 (by decide)
private theorem exists_1519 (hc1 : Odd 1519) (hc2 : ¬ (1519 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1519 :=
  by exact ⟨1487, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1520 (hc1 : Odd 1520) (hc2 : ¬ (1520 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1520 :=
  by exact absurd hc1 (by decide)

private theorem block_1371_1395 (n : ℕ) (hlo : 1371 ≤ n) (hhi : n ≤ 1395) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1371 h0 h1
  · exact exists_1372 h0 h1
  · exact exists_1373 h0 h1
  · exact exists_1374 h0 h1
  · exact exists_1375 h0 h1
  · exact exists_1376 h0 h1
  · exact exists_1377 h0 h1
  · exact exists_1378 h0 h1
  · exact exists_1379 h0 h1
  · exact exists_1380 h0 h1
  · exact exists_1381 h0 h1
  · exact exists_1382 h0 h1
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
private theorem block_1396_1420 (n : ℕ) (hlo : 1396 ≤ n) (hhi : n ≤ 1420) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
private theorem block_1421_1445 (n : ℕ) (hlo : 1421 ≤ n) (hhi : n ≤ 1445) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
private theorem block_1446_1470 (n : ℕ) (hlo : 1446 ≤ n) (hhi : n ≤ 1470) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
private theorem block_1471_1495 (n : ℕ) (hlo : 1471 ≤ n) (hhi : n ≤ 1495) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
private theorem block_1496_1520 (n : ℕ) (hlo : 1496 ≤ n) (hhi : n ≤ 1520) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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

private theorem of_range (n : ℕ) (hlo : 1371 ≤ n) (hN : n ≤ 1520) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  rcases Nat.lt_or_ge n 1396 with h1396 | h1396
  · exact block_1371_1395 n hlo (Nat.lt_succ_iff.mp h1396) h0 h1
  rcases Nat.lt_or_ge n 1421 with h1421 | h1421
  · exact block_1396_1420 n h1396 (Nat.lt_succ_iff.mp h1421) h0 h1
  rcases Nat.lt_or_ge n 1446 with h1446 | h1446
  · exact block_1421_1445 n h1421 (Nat.lt_succ_iff.mp h1446) h0 h1
  rcases Nat.lt_or_ge n 1471 with h1471 | h1471
  · exact block_1446_1470 n h1446 (Nat.lt_succ_iff.mp h1471) h0 h1
  rcases Nat.lt_or_ge n 1496 with h1496 | h1496
  · exact block_1471_1495 n h1471 (Nat.lt_succ_iff.mp h1496) h0 h1
  exact block_1496_1520 n h1496 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 1370 < n → n ≤ 1520 → Odd n → ¬ (n - 2).Prime → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

def H2 : Prop := ∀ n : ℕ, 1520 < n → Odd n → ¬ (n - 2).Prime → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 1371 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1520
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
