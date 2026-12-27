import OMAReductions.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306513.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1550 (cases in [1401, 1550]). -/

namespace OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1401 (ho : Odd 1401) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1401 + 2 :=
  ⟨3, 2801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 (ho : Odd 1402) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1402 + 2 :=
  absurd ho (by decide)
private theorem exists_1403 (ho : Odd 1403) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1403 + 2 :=
  ⟨5, 2803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1404 (ho : Odd 1404) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1404 + 2 :=
  absurd ho (by decide)
private theorem exists_1405 (ho : Odd 1405) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1405 + 2 :=
  ⟨11, 2801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1406 (ho : Odd 1406) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1406 + 2 :=
  absurd ho (by decide)
private theorem exists_1407 (ho : Odd 1407) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1407 + 2 :=
  ⟨13, 2803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 (ho : Odd 1408) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1408 + 2 :=
  absurd ho (by decide)
private theorem exists_1409 (ho : Odd 1409) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1409 + 2 :=
  ⟨17, 2803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 (ho : Odd 1410) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1410 + 2 :=
  absurd ho (by decide)
private theorem exists_1411 (ho : Odd 1411) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1411 + 2 :=
  ⟨5, 2819, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 (ho : Odd 1412) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1412 + 2 :=
  absurd ho (by decide)
private theorem exists_1413 (ho : Odd 1413) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1413 + 2 :=
  ⟨31, 2797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1414 (ho : Odd 1414) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1414 + 2 :=
  absurd ho (by decide)
private theorem exists_1415 (ho : Odd 1415) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1415 + 2 :=
  ⟨13, 2819, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 (ho : Odd 1416) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1416 + 2 :=
  absurd ho (by decide)
private theorem exists_1417 (ho : Odd 1417) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1417 + 2 :=
  ⟨3, 2833, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1418 (ho : Odd 1418) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1418 + 2 :=
  absurd ho (by decide)
private theorem exists_1419 (ho : Odd 1419) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1419 + 2 :=
  ⟨3, 2837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1420 (ho : Odd 1420) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1420 + 2 :=
  absurd ho (by decide)
private theorem exists_1421 (ho : Odd 1421) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1421 + 2 :=
  ⟨7, 2837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1422 (ho : Odd 1422) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1422 + 2 :=
  absurd ho (by decide)
private theorem exists_1423 (ho : Odd 1423) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1423 + 2 :=
  ⟨5, 2843, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1424 (ho : Odd 1424) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1424 + 2 :=
  absurd ho (by decide)
private theorem exists_1425 (ho : Odd 1425) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1425 + 2 :=
  ⟨19, 2833, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1426 (ho : Odd 1426) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1426 + 2 :=
  absurd ho (by decide)
private theorem exists_1427 (ho : Odd 1427) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1427 + 2 :=
  ⟨5, 2851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 (ho : Odd 1428) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1428 + 2 :=
  absurd ho (by decide)
private theorem exists_1429 (ho : Odd 1429) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1429 + 2 :=
  ⟨3, 2857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1430 (ho : Odd 1430) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1430 + 2 :=
  absurd ho (by decide)
private theorem exists_1431 (ho : Odd 1431) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1431 + 2 :=
  ⟨3, 2861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1432 (ho : Odd 1432) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1432 + 2 :=
  absurd ho (by decide)
private theorem exists_1433 (ho : Odd 1433) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1433 + 2 :=
  ⟨7, 2861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1434 (ho : Odd 1434) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1434 + 2 :=
  absurd ho (by decide)
private theorem exists_1435 (ho : Odd 1435) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1435 + 2 :=
  ⟨11, 2861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1436 (ho : Odd 1436) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1436 + 2 :=
  absurd ho (by decide)
private theorem exists_1437 (ho : Odd 1437) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1437 + 2 :=
  ⟨19, 2857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1438 (ho : Odd 1438) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1438 + 2 :=
  absurd ho (by decide)
private theorem exists_1439 (ho : Odd 1439) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1439 + 2 :=
  ⟨19, 2861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 (ho : Odd 1440) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1440 + 2 :=
  absurd ho (by decide)
private theorem exists_1441 (ho : Odd 1441) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1441 + 2 :=
  ⟨5, 2879, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1442 (ho : Odd 1442) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1442 + 2 :=
  absurd ho (by decide)
private theorem exists_1443 (ho : Odd 1443) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1443 + 2 :=
  ⟨31, 2857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1444 (ho : Odd 1444) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1444 + 2 :=
  absurd ho (by decide)
private theorem exists_1445 (ho : Odd 1445) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1445 + 2 :=
  ⟨5, 2887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1446 (ho : Odd 1446) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1446 + 2 :=
  absurd ho (by decide)
private theorem exists_1447 (ho : Odd 1447) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1447 + 2 :=
  ⟨17, 2879, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 (ho : Odd 1448) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1448 + 2 :=
  absurd ho (by decide)
private theorem exists_1449 (ho : Odd 1449) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1449 + 2 :=
  ⟨3, 2897, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1450 (ho : Odd 1450) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1450 + 2 :=
  absurd ho (by decide)
private theorem exists_1451 (ho : Odd 1451) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1451 + 2 :=
  ⟨7, 2897, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 (ho : Odd 1452) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1452 + 2 :=
  absurd ho (by decide)
private theorem exists_1453 (ho : Odd 1453) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1453 + 2 :=
  ⟨5, 2903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1454 (ho : Odd 1454) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1454 + 2 :=
  absurd ho (by decide)
private theorem exists_1455 (ho : Odd 1455) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1455 + 2 :=
  ⟨3, 2909, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1456 (ho : Odd 1456) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1456 + 2 :=
  absurd ho (by decide)
private theorem exists_1457 (ho : Odd 1457) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1457 + 2 :=
  ⟨7, 2909, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1458 (ho : Odd 1458) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1458 + 2 :=
  absurd ho (by decide)
private theorem exists_1459 (ho : Odd 1459) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1459 + 2 :=
  ⟨3, 2917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1460 (ho : Odd 1460) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1460 + 2 :=
  absurd ho (by decide)
private theorem exists_1461 (ho : Odd 1461) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1461 + 2 :=
  ⟨7, 2917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1462 (ho : Odd 1462) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1462 + 2 :=
  absurd ho (by decide)
private theorem exists_1463 (ho : Odd 1463) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1463 + 2 :=
  ⟨11, 2917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1464 (ho : Odd 1464) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1464 + 2 :=
  absurd ho (by decide)
private theorem exists_1465 (ho : Odd 1465) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1465 + 2 :=
  ⟨5, 2927, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1466 (ho : Odd 1466) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1466 + 2 :=
  absurd ho (by decide)
private theorem exists_1467 (ho : Odd 1467) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1467 + 2 :=
  ⟨19, 2917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1468 (ho : Odd 1468) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1468 + 2 :=
  absurd ho (by decide)
private theorem exists_1469 (ho : Odd 1469) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1469 + 2 :=
  ⟨13, 2927, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1470 (ho : Odd 1470) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1470 + 2 :=
  absurd ho (by decide)
private theorem exists_1471 (ho : Odd 1471) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1471 + 2 :=
  ⟨5, 2939, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 (ho : Odd 1472) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1472 + 2 :=
  absurd ho (by decide)
private theorem exists_1473 (ho : Odd 1473) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1473 + 2 :=
  ⟨31, 2917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1474 (ho : Odd 1474) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1474 + 2 :=
  absurd ho (by decide)
private theorem exists_1475 (ho : Odd 1475) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1475 + 2 :=
  ⟨13, 2939, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1476 (ho : Odd 1476) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1476 + 2 :=
  absurd ho (by decide)
private theorem exists_1477 (ho : Odd 1477) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1477 + 2 :=
  ⟨3, 2953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1478 (ho : Odd 1478) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1478 + 2 :=
  absurd ho (by decide)
private theorem exists_1479 (ho : Odd 1479) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1479 + 2 :=
  ⟨3, 2957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1480 (ho : Odd 1480) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1480 + 2 :=
  absurd ho (by decide)
private theorem exists_1481 (ho : Odd 1481) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1481 + 2 :=
  ⟨7, 2957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 (ho : Odd 1482) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1482 + 2 :=
  absurd ho (by decide)
private theorem exists_1483 (ho : Odd 1483) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1483 + 2 :=
  ⟨5, 2963, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1484 (ho : Odd 1484) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1484 + 2 :=
  absurd ho (by decide)
private theorem exists_1485 (ho : Odd 1485) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1485 + 2 :=
  ⟨3, 2969, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1486 (ho : Odd 1486) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1486 + 2 :=
  absurd ho (by decide)
private theorem exists_1487 (ho : Odd 1487) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1487 + 2 :=
  ⟨5, 2971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1488 (ho : Odd 1488) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1488 + 2 :=
  absurd ho (by decide)
private theorem exists_1489 (ho : Odd 1489) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1489 + 2 :=
  ⟨11, 2969, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1490 (ho : Odd 1490) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1490 + 2 :=
  absurd ho (by decide)
private theorem exists_1491 (ho : Odd 1491) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1491 + 2 :=
  ⟨13, 2971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1492 (ho : Odd 1492) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1492 + 2 :=
  absurd ho (by decide)
private theorem exists_1493 (ho : Odd 1493) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1493 + 2 :=
  ⟨17, 2971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1494 (ho : Odd 1494) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1494 + 2 :=
  absurd ho (by decide)
private theorem exists_1495 (ho : Odd 1495) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1495 + 2 :=
  ⟨23, 2969, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1496 (ho : Odd 1496) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1496 + 2 :=
  absurd ho (by decide)
private theorem exists_1497 (ho : Odd 1497) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1497 + 2 :=
  ⟨43, 2953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1498 (ho : Odd 1498) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1498 + 2 :=
  absurd ho (by decide)
private theorem exists_1499 (ho : Odd 1499) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1499 + 2 :=
  ⟨29, 2971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 (ho : Odd 1500) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1500 + 2 :=
  absurd ho (by decide)
private theorem exists_1501 (ho : Odd 1501) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1501 + 2 :=
  ⟨3, 3001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1502 (ho : Odd 1502) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1502 + 2 :=
  absurd ho (by decide)
private theorem exists_1503 (ho : Odd 1503) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1503 + 2 :=
  ⟨7, 3001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 (ho : Odd 1504) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1504 + 2 :=
  absurd ho (by decide)
private theorem exists_1505 (ho : Odd 1505) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1505 + 2 :=
  ⟨11, 3001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1506 (ho : Odd 1506) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1506 + 2 :=
  absurd ho (by decide)
private theorem exists_1507 (ho : Odd 1507) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1507 + 2 :=
  ⟨5, 3011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1508 (ho : Odd 1508) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1508 + 2 :=
  absurd ho (by decide)
private theorem exists_1509 (ho : Odd 1509) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1509 + 2 :=
  ⟨19, 3001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 (ho : Odd 1510) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1510 + 2 :=
  absurd ho (by decide)
private theorem exists_1511 (ho : Odd 1511) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1511 + 2 :=
  ⟨5, 3019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 (ho : Odd 1512) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1512 + 2 :=
  absurd ho (by decide)
private theorem exists_1513 (ho : Odd 1513) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1513 + 2 :=
  ⟨5, 3023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 (ho : Odd 1514) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1514 + 2 :=
  absurd ho (by decide)
private theorem exists_1515 (ho : Odd 1515) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1515 + 2 :=
  ⟨13, 3019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 (ho : Odd 1516) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1516 + 2 :=
  absurd ho (by decide)
private theorem exists_1517 (ho : Odd 1517) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1517 + 2 :=
  ⟨13, 3023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 (ho : Odd 1518) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1518 + 2 :=
  absurd ho (by decide)
private theorem exists_1519 (ho : Odd 1519) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1519 + 2 :=
  ⟨3, 3037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 (ho : Odd 1520) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1520 + 2 :=
  absurd ho (by decide)
private theorem exists_1521 (ho : Odd 1521) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1521 + 2 :=
  ⟨3, 3041, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 (ho : Odd 1522) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1522 + 2 :=
  absurd ho (by decide)
private theorem exists_1523 (ho : Odd 1523) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1523 + 2 :=
  ⟨7, 3041, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 (ho : Odd 1524) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1524 + 2 :=
  absurd ho (by decide)
private theorem exists_1525 (ho : Odd 1525) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1525 + 2 :=
  ⟨3, 3049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 (ho : Odd 1526) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1526 + 2 :=
  absurd ho (by decide)
private theorem exists_1527 (ho : Odd 1527) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1527 + 2 :=
  ⟨7, 3049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1528 (ho : Odd 1528) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1528 + 2 :=
  absurd ho (by decide)
private theorem exists_1529 (ho : Odd 1529) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1529 + 2 :=
  ⟨11, 3049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 (ho : Odd 1530) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1530 + 2 :=
  absurd ho (by decide)
private theorem exists_1531 (ho : Odd 1531) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1531 + 2 :=
  ⟨3, 3061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 (ho : Odd 1532) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1532 + 2 :=
  absurd ho (by decide)
private theorem exists_1533 (ho : Odd 1533) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1533 + 2 :=
  ⟨7, 3061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1534 (ho : Odd 1534) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1534 + 2 :=
  absurd ho (by decide)
private theorem exists_1535 (ho : Odd 1535) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1535 + 2 :=
  ⟨5, 3067, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1536 (ho : Odd 1536) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1536 + 2 :=
  absurd ho (by decide)
private theorem exists_1537 (ho : Odd 1537) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1537 + 2 :=
  ⟨53, 3023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1538 (ho : Odd 1538) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1538 + 2 :=
  absurd ho (by decide)
private theorem exists_1539 (ho : Odd 1539) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1539 + 2 :=
  ⟨13, 3067, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1540 (ho : Odd 1540) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1540 + 2 :=
  absurd ho (by decide)
private theorem exists_1541 (ho : Odd 1541) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1541 + 2 :=
  ⟨5, 3079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1542 (ho : Odd 1542) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1542 + 2 :=
  absurd ho (by decide)
private theorem exists_1543 (ho : Odd 1543) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1543 + 2 :=
  ⟨5, 3083, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 (ho : Odd 1544) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1544 + 2 :=
  absurd ho (by decide)
private theorem exists_1545 (ho : Odd 1545) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1545 + 2 :=
  ⟨3, 3089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1546 (ho : Odd 1546) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1546 + 2 :=
  absurd ho (by decide)
private theorem exists_1547 (ho : Odd 1547) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1547 + 2 :=
  ⟨7, 3089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1548 (ho : Odd 1548) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1548 + 2 :=
  absurd ho (by decide)
private theorem exists_1549 (ho : Odd 1549) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1549 + 2 :=
  ⟨11, 3089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1550 (ho : Odd 1550) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1550 + 2 :=
  absurd ho (by decide)

private theorem block_1401_1425 (n : ℕ) (hlo : 1401 ≤ n) (hhi : n ≤ 1425) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_1426_1450 (n : ℕ) (hlo : 1426 ≤ n) (hhi : n ≤ 1450) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_1451_1475 (n : ℕ) (hlo : 1451 ≤ n) (hhi : n ≤ 1475) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_1476_1500 (n : ℕ) (hlo : 1476 ≤ n) (hhi : n ≤ 1500) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_1501_1525 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1525) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_1526_1550 (n : ℕ) (hlo : 1526 ≤ n) (hhi : n ≤ 1550) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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

private theorem of_range (n : ℕ) (hlo : 1401 ≤ n) (hN : n ≤ 1550) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  rcases Nat.lt_or_ge n 1426 with h1426 | h1426
  · exact block_1401_1425 n hlo (Nat.lt_succ_iff.mp h1426) h0
  rcases Nat.lt_or_ge n 1451 with h1451 | h1451
  · exact block_1426_1450 n h1426 (Nat.lt_succ_iff.mp h1451) h0
  rcases Nat.lt_or_ge n 1476 with h1476 | h1476
  · exact block_1451_1475 n h1451 (Nat.lt_succ_iff.mp h1476) h0
  rcases Nat.lt_or_ge n 1501 with h1501 | h1501
  · exact block_1476_1500 n h1476 (Nat.lt_succ_iff.mp h1501) h0
  rcases Nat.lt_or_ge n 1526 with h1526 | h1526
  · exact block_1501_1525 n h1501 (Nat.lt_succ_iff.mp h1526) h0
  exact block_1526_1550 n h1526 hN h0

def H1 : Prop := ∀ n : ℕ, 1400 < n → n ≤ 1550 → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2

def H2 : Prop := ∀ n : ℕ, 1550 < n → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1401 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1550
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
