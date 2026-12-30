import OMAReductions.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a064915.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 1580 (cases in [1431, 1580]). -/

namespace OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1431 (hd : (¬ 5 ∣ 1431)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1431 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1432 (hd : (¬ 5 ∣ 1432)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1432 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1433 (hd : (¬ 5 ∣ 1433)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1433 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1434 (hd : (¬ 5 ∣ 1434)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1434 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1435 (hd : (¬ 5 ∣ 1435)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1435 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1436 (hd : (¬ 5 ∣ 1436)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1436 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1437 (hd : (¬ 5 ∣ 1437)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1437 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1438 (hd : (¬ 5 ∣ 1438)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1438 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1439 (hd : (¬ 5 ∣ 1439)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1439 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1440 (hd : (¬ 5 ∣ 1440)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1440 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1441 (hd : (¬ 5 ∣ 1441)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1441 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1442 (hd : (¬ 5 ∣ 1442)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1442 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1443 (hd : (¬ 5 ∣ 1443)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1443 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1444 (hd : (¬ 5 ∣ 1444)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1444 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1445 (hd : (¬ 5 ∣ 1445)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1445 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1446 (hd : (¬ 5 ∣ 1446)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1446 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1447 (hd : (¬ 5 ∣ 1447)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1447 - q * 25).Prime :=
  ⟨31, by norm_num, by norm_num⟩
private theorem exists_1448 (hd : (¬ 5 ∣ 1448)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1448 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1449 (hd : (¬ 5 ∣ 1449)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1449 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1450 (hd : (¬ 5 ∣ 1450)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1450 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1451 (hd : (¬ 5 ∣ 1451)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1451 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1452 (hd : (¬ 5 ∣ 1452)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1452 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1453 (hd : (¬ 5 ∣ 1453)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1453 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1454 (hd : (¬ 5 ∣ 1454)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1454 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1455 (hd : (¬ 5 ∣ 1455)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1455 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1456 (hd : (¬ 5 ∣ 1456)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1456 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1457 (hd : (¬ 5 ∣ 1457)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1457 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1458 (hd : (¬ 5 ∣ 1458)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1458 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1459 (hd : (¬ 5 ∣ 1459)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1459 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1460 (hd : (¬ 5 ∣ 1460)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1460 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1461 (hd : (¬ 5 ∣ 1461)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1461 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1462 (hd : (¬ 5 ∣ 1462)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1462 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1463 (hd : (¬ 5 ∣ 1463)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1463 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1464 (hd : (¬ 5 ∣ 1464)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1464 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1465 (hd : (¬ 5 ∣ 1465)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1465 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1466 (hd : (¬ 5 ∣ 1466)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1466 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1467 (hd : (¬ 5 ∣ 1467)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1467 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1468 (hd : (¬ 5 ∣ 1468)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1468 - q * 25).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_1469 (hd : (¬ 5 ∣ 1469)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1469 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1470 (hd : (¬ 5 ∣ 1470)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1470 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1471 (hd : (¬ 5 ∣ 1471)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1471 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1472 (hd : (¬ 5 ∣ 1472)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1472 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1473 (hd : (¬ 5 ∣ 1473)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1473 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1474 (hd : (¬ 5 ∣ 1474)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1474 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1475 (hd : (¬ 5 ∣ 1475)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1475 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1476 (hd : (¬ 5 ∣ 1476)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1476 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1477 (hd : (¬ 5 ∣ 1477)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1477 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1478 (hd : (¬ 5 ∣ 1478)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1478 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1479 (hd : (¬ 5 ∣ 1479)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1479 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1480 (hd : (¬ 5 ∣ 1480)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1480 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1481 (hd : (¬ 5 ∣ 1481)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1481 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1482 (hd : (¬ 5 ∣ 1482)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1482 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1483 (hd : (¬ 5 ∣ 1483)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1483 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1484 (hd : (¬ 5 ∣ 1484)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1484 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1485 (hd : (¬ 5 ∣ 1485)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1485 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1486 (hd : (¬ 5 ∣ 1486)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1486 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1487 (hd : (¬ 5 ∣ 1487)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1487 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1488 (hd : (¬ 5 ∣ 1488)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1488 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1489 (hd : (¬ 5 ∣ 1489)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1489 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1490 (hd : (¬ 5 ∣ 1490)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1490 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1491 (hd : (¬ 5 ∣ 1491)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1491 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1492 (hd : (¬ 5 ∣ 1492)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1492 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1493 (hd : (¬ 5 ∣ 1493)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1493 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1494 (hd : (¬ 5 ∣ 1494)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1494 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1495 (hd : (¬ 5 ∣ 1495)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1495 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1496 (hd : (¬ 5 ∣ 1496)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1496 - q * 25).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1497 (hd : (¬ 5 ∣ 1497)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1497 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1498 (hd : (¬ 5 ∣ 1498)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1498 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1499 (hd : (¬ 5 ∣ 1499)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1499 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1500 (hd : (¬ 5 ∣ 1500)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1500 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1501 (hd : (¬ 5 ∣ 1501)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1501 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1502 (hd : (¬ 5 ∣ 1502)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1502 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1503 (hd : (¬ 5 ∣ 1503)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1503 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1504 (hd : (¬ 5 ∣ 1504)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1504 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1505 (hd : (¬ 5 ∣ 1505)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1505 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1506 (hd : (¬ 5 ∣ 1506)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1506 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1507 (hd : (¬ 5 ∣ 1507)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1507 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1508 (hd : (¬ 5 ∣ 1508)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1508 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1509 (hd : (¬ 5 ∣ 1509)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1509 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1510 (hd : (¬ 5 ∣ 1510)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1510 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1511 (hd : (¬ 5 ∣ 1511)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1511 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1512 (hd : (¬ 5 ∣ 1512)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1512 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1513 (hd : (¬ 5 ∣ 1513)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1513 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1514 (hd : (¬ 5 ∣ 1514)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1514 - q * 25).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1515 (hd : (¬ 5 ∣ 1515)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1515 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1516 (hd : (¬ 5 ∣ 1516)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1516 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1517 (hd : (¬ 5 ∣ 1517)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1517 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1518 (hd : (¬ 5 ∣ 1518)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1518 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1519 (hd : (¬ 5 ∣ 1519)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1519 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1520 (hd : (¬ 5 ∣ 1520)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1520 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1521 (hd : (¬ 5 ∣ 1521)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1521 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1522 (hd : (¬ 5 ∣ 1522)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1522 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1523 (hd : (¬ 5 ∣ 1523)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1523 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1524 (hd : (¬ 5 ∣ 1524)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1524 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1525 (hd : (¬ 5 ∣ 1525)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1525 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1526 (hd : (¬ 5 ∣ 1526)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1526 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1527 (hd : (¬ 5 ∣ 1527)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1527 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1528 (hd : (¬ 5 ∣ 1528)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1528 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1529 (hd : (¬ 5 ∣ 1529)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1529 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1530 (hd : (¬ 5 ∣ 1530)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1530 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1531 (hd : (¬ 5 ∣ 1531)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1531 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1532 (hd : (¬ 5 ∣ 1532)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1532 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1533 (hd : (¬ 5 ∣ 1533)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1533 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1534 (hd : (¬ 5 ∣ 1534)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1534 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1535 (hd : (¬ 5 ∣ 1535)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1535 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1536 (hd : (¬ 5 ∣ 1536)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1536 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1537 (hd : (¬ 5 ∣ 1537)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1537 - q * 25).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1538 (hd : (¬ 5 ∣ 1538)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1538 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1539 (hd : (¬ 5 ∣ 1539)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1539 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1540 (hd : (¬ 5 ∣ 1540)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1540 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1541 (hd : (¬ 5 ∣ 1541)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1541 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1542 (hd : (¬ 5 ∣ 1542)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1542 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1543 (hd : (¬ 5 ∣ 1543)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1543 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1544 (hd : (¬ 5 ∣ 1544)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1544 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1545 (hd : (¬ 5 ∣ 1545)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1545 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1546 (hd : (¬ 5 ∣ 1546)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1546 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1547 (hd : (¬ 5 ∣ 1547)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1547 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1548 (hd : (¬ 5 ∣ 1548)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1548 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1549 (hd : (¬ 5 ∣ 1549)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1549 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1550 (hd : (¬ 5 ∣ 1550)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1550 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1551 (hd : (¬ 5 ∣ 1551)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1551 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1552 (hd : (¬ 5 ∣ 1552)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1552 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1553 (hd : (¬ 5 ∣ 1553)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1553 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1554 (hd : (¬ 5 ∣ 1554)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1554 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1555 (hd : (¬ 5 ∣ 1555)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1555 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1556 (hd : (¬ 5 ∣ 1556)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1556 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1557 (hd : (¬ 5 ∣ 1557)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1557 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1558 (hd : (¬ 5 ∣ 1558)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1558 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1559 (hd : (¬ 5 ∣ 1559)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1559 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1560 (hd : (¬ 5 ∣ 1560)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1560 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1561 (hd : (¬ 5 ∣ 1561)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1561 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1562 (hd : (¬ 5 ∣ 1562)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1562 - q * 25).Prime :=
  ⟨29, by norm_num, by norm_num⟩
private theorem exists_1563 (hd : (¬ 5 ∣ 1563)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1563 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1564 (hd : (¬ 5 ∣ 1564)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1564 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1565 (hd : (¬ 5 ∣ 1565)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1565 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1566 (hd : (¬ 5 ∣ 1566)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1566 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1567 (hd : (¬ 5 ∣ 1567)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1567 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1568 (hd : (¬ 5 ∣ 1568)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1568 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1569 (hd : (¬ 5 ∣ 1569)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1569 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1570 (hd : (¬ 5 ∣ 1570)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1570 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1571 (hd : (¬ 5 ∣ 1571)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1571 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1572 (hd : (¬ 5 ∣ 1572)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1572 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1573 (hd : (¬ 5 ∣ 1573)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1573 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1574 (hd : (¬ 5 ∣ 1574)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1574 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1575 (hd : (¬ 5 ∣ 1575)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1575 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1576 (hd : (¬ 5 ∣ 1576)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1576 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1577 (hd : (¬ 5 ∣ 1577)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1577 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1578 (hd : (¬ 5 ∣ 1578)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1578 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1579 (hd : (¬ 5 ∣ 1579)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1579 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1580 (hd : (¬ 5 ∣ 1580)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1580 - q * 25).Prime :=
  absurd hd (by norm_num)

private theorem block_1431_1455 (m : ℕ) (hlo : 1431 ≤ m) (hhi : m ≤ 1455) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_1451 h0
  · exact exists_1452 h0
  · exact exists_1453 h0
  · exact exists_1454 h0
  · exact exists_1455 h0
private theorem block_1456_1480 (m : ℕ) (hlo : 1456 ≤ m) (hhi : m ≤ 1480) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_1476 h0
  · exact exists_1477 h0
  · exact exists_1478 h0
  · exact exists_1479 h0
  · exact exists_1480 h0
private theorem block_1481_1505 (m : ℕ) (hlo : 1481 ≤ m) (hhi : m ≤ 1505) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_1501 h0
  · exact exists_1502 h0
  · exact exists_1503 h0
  · exact exists_1504 h0
  · exact exists_1505 h0
private theorem block_1506_1530 (m : ℕ) (hlo : 1506 ≤ m) (hhi : m ≤ 1530) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_1526 h0
  · exact exists_1527 h0
  · exact exists_1528 h0
  · exact exists_1529 h0
  · exact exists_1530 h0
private theorem block_1531_1555 (m : ℕ) (hlo : 1531 ≤ m) (hhi : m ≤ 1555) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_1551 h0
  · exact exists_1552 h0
  · exact exists_1553 h0
  · exact exists_1554 h0
  · exact exists_1555 h0
private theorem block_1556_1580 (m : ℕ) (hlo : 1556 ≤ m) (hhi : m ≤ 1580) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_1576 h0
  · exact exists_1577 h0
  · exact exists_1578 h0
  · exact exists_1579 h0
  · exact exists_1580 h0

private theorem of_range (m : ℕ) (hlo : 1431 ≤ m) (hN : m ≤ 1580) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  rcases Nat.lt_or_ge m 1456 with h1456 | h1456
  · exact block_1431_1455 m hlo (Nat.lt_succ_iff.mp h1456) h0
  rcases Nat.lt_or_ge m 1481 with h1481 | h1481
  · exact block_1456_1480 m h1456 (Nat.lt_succ_iff.mp h1481) h0
  rcases Nat.lt_or_ge m 1506 with h1506 | h1506
  · exact block_1481_1505 m h1481 (Nat.lt_succ_iff.mp h1506) h0
  rcases Nat.lt_or_ge m 1531 with h1531 | h1531
  · exact block_1506_1530 m h1506 (Nat.lt_succ_iff.mp h1531) h0
  rcases Nat.lt_or_ge m 1556 with h1556 | h1556
  · exact block_1531_1555 m h1531 (Nat.lt_succ_iff.mp h1556) h0
  exact block_1556_1580 m h1556 hN h0

def H1 : Prop := ∀ m : ℕ, 1430 < m → m ≤ 1580 → (¬ 5 ∣ m) → ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

def H2 : Prop := ∀ m : ℕ, 1580 < m → (¬ 5 ∣ m) → ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 1431 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 1580
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
