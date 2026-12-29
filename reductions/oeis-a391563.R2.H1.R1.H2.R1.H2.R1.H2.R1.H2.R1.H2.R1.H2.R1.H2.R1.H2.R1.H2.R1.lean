import OMAReductions.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a391563.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1520 (cases in [1371, 1520]). -/

namespace OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1371 (hc1 : Even 1371) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1371 :=
  by exact absurd hc1 (by decide)
private theorem exists_1372 (hc1 : Even 1372) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1372 :=
  by exact ⟨1367, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1373 (hc1 : Even 1373) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1373 :=
  by exact absurd hc1 (by decide)
private theorem exists_1374 (hc1 : Even 1374) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1374 :=
  by exact ⟨1367, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1375 (hc1 : Even 1375) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1375 :=
  by exact absurd hc1 (by decide)
private theorem exists_1376 (hc1 : Even 1376) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1376 :=
  by exact ⟨1373, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1377 (hc1 : Even 1377) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1377 :=
  by exact absurd hc1 (by decide)
private theorem exists_1378 (hc1 : Even 1378) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1378 :=
  by exact ⟨1373, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1379 (hc1 : Even 1379) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1379 :=
  by exact absurd hc1 (by decide)
private theorem exists_1380 (hc1 : Even 1380) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1380 :=
  by exact ⟨1373, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1381 (hc1 : Even 1381) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1381 :=
  by exact absurd hc1 (by decide)
private theorem exists_1382 (hc1 : Even 1382) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1382 :=
  by exact ⟨1291, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_1383 (hc1 : Even 1383) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1383 :=
  by exact absurd hc1 (by decide)
private theorem exists_1384 (hc1 : Even 1384) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1384 :=
  by exact ⟨1381, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1385 (hc1 : Even 1385) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1385 :=
  by exact absurd hc1 (by decide)
private theorem exists_1386 (hc1 : Even 1386) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1386 :=
  by exact ⟨1381, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1387 (hc1 : Even 1387) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1387 :=
  by exact absurd hc1 (by decide)
private theorem exists_1388 (hc1 : Even 1388) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1388 :=
  by exact ⟨1381, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1389 (hc1 : Even 1389) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1389 :=
  by exact absurd hc1 (by decide)
private theorem exists_1390 (hc1 : Even 1390) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1390 :=
  by exact ⟨1319, 17, by norm_num, by norm_num, by decide⟩
private theorem exists_1391 (hc1 : Even 1391) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1391 :=
  by exact absurd hc1 (by decide)
private theorem exists_1392 (hc1 : Even 1392) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1392 :=
  by exact ⟨1381, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1393 (hc1 : Even 1393) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1393 :=
  by exact absurd hc1 (by decide)
private theorem exists_1394 (hc1 : Even 1394) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1394 :=
  by exact ⟨1303, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_1395 (hc1 : Even 1395) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1395 :=
  by exact absurd hc1 (by decide)
private theorem exists_1396 (hc1 : Even 1396) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1396 :=
  by exact ⟨1361, 53, by norm_num, by norm_num, by decide⟩
private theorem exists_1397 (hc1 : Even 1397) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1397 :=
  by exact absurd hc1 (by decide)
private theorem exists_1398 (hc1 : Even 1398) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1398 :=
  by exact ⟨1367, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_1399 (hc1 : Even 1399) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1399 :=
  by exact absurd hc1 (by decide)
private theorem exists_1400 (hc1 : Even 1400) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1400 :=
  by exact ⟨1327, 37, by norm_num, by norm_num, by decide⟩
private theorem exists_1401 (hc1 : Even 1401) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1401 :=
  by exact absurd hc1 (by decide)
private theorem exists_1402 (hc1 : Even 1402) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1402 :=
  by exact ⟨1399, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1403 (hc1 : Even 1403) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1403 :=
  by exact absurd hc1 (by decide)
private theorem exists_1404 (hc1 : Even 1404) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1404 :=
  by exact ⟨1399, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1405 (hc1 : Even 1405) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1405 :=
  by exact absurd hc1 (by decide)
private theorem exists_1406 (hc1 : Even 1406) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1406 :=
  by exact ⟨1399, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1407 (hc1 : Even 1407) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1407 :=
  by exact absurd hc1 (by decide)
private theorem exists_1408 (hc1 : Even 1408) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1408 :=
  by exact ⟨1373, 53, by norm_num, by norm_num, by decide⟩
private theorem exists_1409 (hc1 : Even 1409) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1409 :=
  by exact absurd hc1 (by decide)
private theorem exists_1410 (hc1 : Even 1410) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1410 :=
  by exact ⟨1399, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1411 (hc1 : Even 1411) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1411 :=
  by exact absurd hc1 (by decide)
private theorem exists_1412 (hc1 : Even 1412) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1412 :=
  by exact ⟨1409, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1413 (hc1 : Even 1413) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1413 :=
  by exact absurd hc1 (by decide)
private theorem exists_1414 (hc1 : Even 1414) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1414 :=
  by exact ⟨1409, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1415 (hc1 : Even 1415) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1415 :=
  by exact absurd hc1 (by decide)
private theorem exists_1416 (hc1 : Even 1416) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1416 :=
  by exact ⟨1409, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1417 (hc1 : Even 1417) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1417 :=
  by exact absurd hc1 (by decide)
private theorem exists_1418 (hc1 : Even 1418) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1418 :=
  by exact ⟨1327, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_1419 (hc1 : Even 1419) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1419 :=
  by exact absurd hc1 (by decide)
private theorem exists_1420 (hc1 : Even 1420) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1420 :=
  by exact ⟨1409, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1421 (hc1 : Even 1421) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1421 :=
  by exact absurd hc1 (by decide)
private theorem exists_1422 (hc1 : Even 1422) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1422 :=
  by exact ⟨1409, 31, by norm_num, by norm_num, by decide⟩
private theorem exists_1423 (hc1 : Even 1423) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1423 :=
  by exact absurd hc1 (by decide)
private theorem exists_1424 (hc1 : Even 1424) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1424 :=
  by exact ⟨1327, 79, by norm_num, by norm_num, by decide⟩
private theorem exists_1425 (hc1 : Even 1425) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1425 :=
  by exact absurd hc1 (by decide)
private theorem exists_1426 (hc1 : Even 1426) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1426 :=
  by exact ⟨1423, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1427 (hc1 : Even 1427) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1427 :=
  by exact absurd hc1 (by decide)
private theorem exists_1428 (hc1 : Even 1428) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1428 :=
  by exact ⟨1423, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1429 (hc1 : Even 1429) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1429 :=
  by exact absurd hc1 (by decide)
private theorem exists_1430 (hc1 : Even 1430) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1430 :=
  by exact ⟨1427, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1431 (hc1 : Even 1431) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1431 :=
  by exact absurd hc1 (by decide)
private theorem exists_1432 (hc1 : Even 1432) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1432 :=
  by exact ⟨1429, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1433 (hc1 : Even 1433) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1433 :=
  by exact absurd hc1 (by decide)
private theorem exists_1434 (hc1 : Even 1434) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1434 :=
  by exact ⟨1429, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1435 (hc1 : Even 1435) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1435 :=
  by exact absurd hc1 (by decide)
private theorem exists_1436 (hc1 : Even 1436) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1436 :=
  by exact ⟨1433, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1437 (hc1 : Even 1437) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1437 :=
  by exact absurd hc1 (by decide)
private theorem exists_1438 (hc1 : Even 1438) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1438 :=
  by exact ⟨1433, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1439 (hc1 : Even 1439) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1439 :=
  by exact absurd hc1 (by decide)
private theorem exists_1440 (hc1 : Even 1440) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1440 :=
  by exact ⟨1433, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1441 (hc1 : Even 1441) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1441 :=
  by exact absurd hc1 (by decide)
private theorem exists_1442 (hc1 : Even 1442) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1442 :=
  by exact ⟨1439, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1443 (hc1 : Even 1443) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1443 :=
  by exact absurd hc1 (by decide)
private theorem exists_1444 (hc1 : Even 1444) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1444 :=
  by exact ⟨1439, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1445 (hc1 : Even 1445) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1445 :=
  by exact absurd hc1 (by decide)
private theorem exists_1446 (hc1 : Even 1446) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1446 :=
  by exact ⟨1439, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1447 (hc1 : Even 1447) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1447 :=
  by exact absurd hc1 (by decide)
private theorem exists_1448 (hc1 : Even 1448) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1448 :=
  by exact ⟨547, 109, by norm_num, by norm_num, by decide⟩
private theorem exists_1449 (hc1 : Even 1449) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1449 :=
  by exact absurd hc1 (by decide)
private theorem exists_1450 (hc1 : Even 1450) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1450 :=
  by exact ⟨1447, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1451 (hc1 : Even 1451) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1451 :=
  by exact absurd hc1 (by decide)
private theorem exists_1452 (hc1 : Even 1452) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1452 :=
  by exact ⟨1447, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1453 (hc1 : Even 1453) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1453 :=
  by exact absurd hc1 (by decide)
private theorem exists_1454 (hc1 : Even 1454) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1454 :=
  by exact ⟨1451, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1455 (hc1 : Even 1455) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1455 :=
  by exact absurd hc1 (by decide)
private theorem exists_1456 (hc1 : Even 1456) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1456 :=
  by exact ⟨1453, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1457 (hc1 : Even 1457) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1457 :=
  by exact absurd hc1 (by decide)
private theorem exists_1458 (hc1 : Even 1458) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1458 :=
  by exact ⟨1453, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1459 (hc1 : Even 1459) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1459 :=
  by exact absurd hc1 (by decide)
private theorem exists_1460 (hc1 : Even 1460) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1460 :=
  by exact ⟨1453, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1461 (hc1 : Even 1461) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1461 :=
  by exact absurd hc1 (by decide)
private theorem exists_1462 (hc1 : Even 1462) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1462 :=
  by exact ⟨1459, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1463 (hc1 : Even 1463) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1463 :=
  by exact absurd hc1 (by decide)
private theorem exists_1464 (hc1 : Even 1464) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1464 :=
  by exact ⟨1459, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1465 (hc1 : Even 1465) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1465 :=
  by exact absurd hc1 (by decide)
private theorem exists_1466 (hc1 : Even 1466) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1466 :=
  by exact ⟨1459, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1467 (hc1 : Even 1467) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1467 :=
  by exact absurd hc1 (by decide)
private theorem exists_1468 (hc1 : Even 1468) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1468 :=
  by exact ⟨1433, 53, by norm_num, by norm_num, by decide⟩
private theorem exists_1469 (hc1 : Even 1469) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1469 :=
  by exact absurd hc1 (by decide)
private theorem exists_1470 (hc1 : Even 1470) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1470 :=
  by exact ⟨1459, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1471 (hc1 : Even 1471) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1471 :=
  by exact absurd hc1 (by decide)
private theorem exists_1472 (hc1 : Even 1472) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1472 :=
  by exact ⟨1381, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_1473 (hc1 : Even 1473) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1473 :=
  by exact absurd hc1 (by decide)
private theorem exists_1474 (hc1 : Even 1474) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1474 :=
  by exact ⟨1471, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1475 (hc1 : Even 1475) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1475 :=
  by exact absurd hc1 (by decide)
private theorem exists_1476 (hc1 : Even 1476) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1476 :=
  by exact ⟨1471, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1477 (hc1 : Even 1477) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1477 :=
  by exact absurd hc1 (by decide)
private theorem exists_1478 (hc1 : Even 1478) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1478 :=
  by exact ⟨1471, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1479 (hc1 : Even 1479) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1479 :=
  by exact absurd hc1 (by decide)
private theorem exists_1480 (hc1 : Even 1480) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1480 :=
  by exact ⟨1409, 17, by norm_num, by norm_num, by decide⟩
private theorem exists_1481 (hc1 : Even 1481) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1481 :=
  by exact absurd hc1 (by decide)
private theorem exists_1482 (hc1 : Even 1482) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1482 :=
  by exact ⟨1471, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1483 (hc1 : Even 1483) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1483 :=
  by exact absurd hc1 (by decide)
private theorem exists_1484 (hc1 : Even 1484) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1484 :=
  by exact ⟨1481, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1485 (hc1 : Even 1485) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1485 :=
  by exact absurd hc1 (by decide)
private theorem exists_1486 (hc1 : Even 1486) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1486 :=
  by exact ⟨1483, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1487 (hc1 : Even 1487) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1487 :=
  by exact absurd hc1 (by decide)
private theorem exists_1488 (hc1 : Even 1488) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1488 :=
  by exact ⟨1483, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1489 (hc1 : Even 1489) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1489 :=
  by exact absurd hc1 (by decide)
private theorem exists_1490 (hc1 : Even 1490) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1490 :=
  by exact ⟨1487, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1491 (hc1 : Even 1491) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1491 :=
  by exact absurd hc1 (by decide)
private theorem exists_1492 (hc1 : Even 1492) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1492 :=
  by exact ⟨1489, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1493 (hc1 : Even 1493) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1493 :=
  by exact absurd hc1 (by decide)
private theorem exists_1494 (hc1 : Even 1494) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1494 :=
  by exact ⟨1489, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1495 (hc1 : Even 1495) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1495 :=
  by exact absurd hc1 (by decide)
private theorem exists_1496 (hc1 : Even 1496) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1496 :=
  by exact ⟨1493, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1497 (hc1 : Even 1497) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1497 :=
  by exact absurd hc1 (by decide)
private theorem exists_1498 (hc1 : Even 1498) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1498 :=
  by exact ⟨1493, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1499 (hc1 : Even 1499) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1499 :=
  by exact absurd hc1 (by decide)
private theorem exists_1500 (hc1 : Even 1500) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1500 :=
  by exact ⟨1493, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1501 (hc1 : Even 1501) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1501 :=
  by exact absurd hc1 (by decide)
private theorem exists_1502 (hc1 : Even 1502) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1502 :=
  by exact ⟨1499, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1503 (hc1 : Even 1503) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1503 :=
  by exact absurd hc1 (by decide)
private theorem exists_1504 (hc1 : Even 1504) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1504 :=
  by exact ⟨1499, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1505 (hc1 : Even 1505) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1505 :=
  by exact absurd hc1 (by decide)
private theorem exists_1506 (hc1 : Even 1506) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1506 :=
  by exact ⟨1499, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1507 (hc1 : Even 1507) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1507 :=
  by exact absurd hc1 (by decide)
private theorem exists_1508 (hc1 : Even 1508) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1508 :=
  by exact ⟨1471, 73, by norm_num, by norm_num, by decide⟩
private theorem exists_1509 (hc1 : Even 1509) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1509 :=
  by exact absurd hc1 (by decide)
private theorem exists_1510 (hc1 : Even 1510) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1510 :=
  by exact ⟨1499, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1511 (hc1 : Even 1511) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1511 :=
  by exact absurd hc1 (by decide)
private theorem exists_1512 (hc1 : Even 1512) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1512 :=
  by exact ⟨1481, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_1513 (hc1 : Even 1513) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1513 :=
  by exact absurd hc1 (by decide)
private theorem exists_1514 (hc1 : Even 1514) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1514 :=
  by exact ⟨1511, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1515 (hc1 : Even 1515) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1515 :=
  by exact absurd hc1 (by decide)
private theorem exists_1516 (hc1 : Even 1516) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1516 :=
  by exact ⟨1511, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1517 (hc1 : Even 1517) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1517 :=
  by exact absurd hc1 (by decide)
private theorem exists_1518 (hc1 : Even 1518) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1518 :=
  by exact ⟨1511, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1519 (hc1 : Even 1519) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1519 :=
  by exact absurd hc1 (by decide)
private theorem exists_1520 (hc1 : Even 1520) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1520 :=
  by exact ⟨1489, 13, by norm_num, by norm_num, by decide⟩

private theorem block_1371_1395 (n : ℕ) (hlo : 1371 ≤ n) (hhi : n ≤ 1395) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1371 h0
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
private theorem block_1396_1420 (n : ℕ) (hlo : 1396 ≤ n) (hhi : n ≤ 1420) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
private theorem block_1421_1445 (n : ℕ) (hlo : 1421 ≤ n) (hhi : n ≤ 1445) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
private theorem block_1446_1470 (n : ℕ) (hlo : 1446 ≤ n) (hhi : n ≤ 1470) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
private theorem block_1471_1495 (n : ℕ) (hlo : 1471 ≤ n) (hhi : n ≤ 1495) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
private theorem block_1496_1520 (n : ℕ) (hlo : 1496 ≤ n) (hhi : n ≤ 1520) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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

private theorem of_range (n : ℕ) (hlo : 1371 ≤ n) (hN : n ≤ 1520) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  rcases Nat.lt_or_ge n 1396 with h1396 | h1396
  · exact block_1371_1395 n hlo (Nat.lt_succ_iff.mp h1396) h0
  rcases Nat.lt_or_ge n 1421 with h1421 | h1421
  · exact block_1396_1420 n h1396 (Nat.lt_succ_iff.mp h1421) h0
  rcases Nat.lt_or_ge n 1446 with h1446 | h1446
  · exact block_1421_1445 n h1421 (Nat.lt_succ_iff.mp h1446) h0
  rcases Nat.lt_or_ge n 1471 with h1471 | h1471
  · exact block_1446_1470 n h1446 (Nat.lt_succ_iff.mp h1471) h0
  rcases Nat.lt_or_ge n 1496 with h1496 | h1496
  · exact block_1471_1495 n h1471 (Nat.lt_succ_iff.mp h1496) h0
  exact block_1496_1520 n h1496 hN h0

def H1 : Prop := ∀ n : ℕ, 1370 < n → n ≤ 1520 → Even n → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

def H2 : Prop := ∀ n : ℕ, 1520 < n → Even n → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1371 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1520
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
