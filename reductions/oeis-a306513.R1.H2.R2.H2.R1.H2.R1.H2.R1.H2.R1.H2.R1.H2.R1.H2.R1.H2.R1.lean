import OMAReductions.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306513.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1550 (cases in [1401, 1550]). -/

namespace OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1401 (he : Even 1401) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1401 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1401 + 2 ∧ (p ≠ q ∨ (1401 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1402 (he : Even 1402) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1402 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1402 + 2 ∧ (p ≠ q ∨ (1402 + 1).Prime)) :=
  Or.inl ⟨3, 2803, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1403 (he : Even 1403) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1403 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1403 + 2 ∧ (p ≠ q ∨ (1403 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1404 (he : Even 1404) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1404 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1404 + 2 ∧ (p ≠ q ∨ (1404 + 1).Prime)) :=
  Or.inl ⟨7, 2803, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1405 (he : Even 1405) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1405 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1405 + 2 ∧ (p ≠ q ∨ (1405 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1406 (he : Even 1406) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1406 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1406 + 2 ∧ (p ≠ q ∨ (1406 + 1).Prime)) :=
  Or.inl ⟨11, 2803, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1407 (he : Even 1407) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1407 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1407 + 2 ∧ (p ≠ q ∨ (1407 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1408 (he : Even 1408) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1408 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1408 + 2 ∧ (p ≠ q ∨ (1408 + 1).Prime)) :=
  Or.inl ⟨17, 2801, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1409 (he : Even 1409) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1409 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1409 + 2 ∧ (p ≠ q ∨ (1409 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1410 (he : Even 1410) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1410 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1410 + 2 ∧ (p ≠ q ∨ (1410 + 1).Prime)) :=
  Or.inl ⟨3, 2819, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1411 (he : Even 1411) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1411 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1411 + 2 ∧ (p ≠ q ∨ (1411 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1412 (he : Even 1412) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1412 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1412 + 2 ∧ (p ≠ q ∨ (1412 + 1).Prime)) :=
  Or.inl ⟨7, 2819, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1413 (he : Even 1413) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1413 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1413 + 2 ∧ (p ≠ q ∨ (1413 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1414 (he : Even 1414) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1414 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1414 + 2 ∧ (p ≠ q ∨ (1414 + 1).Prime)) :=
  Or.inl ⟨11, 2819, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1415 (he : Even 1415) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1415 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1415 + 2 ∧ (p ≠ q ∨ (1415 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1416 (he : Even 1416) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1416 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1416 + 2 ∧ (p ≠ q ∨ (1416 + 1).Prime)) :=
  Or.inl ⟨31, 2803, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1417 (he : Even 1417) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1417 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1417 + 2 ∧ (p ≠ q ∨ (1417 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1418 (he : Even 1418) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1418 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1418 + 2 ∧ (p ≠ q ∨ (1418 + 1).Prime)) :=
  Or.inl ⟨5, 2833, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1419 (he : Even 1419) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1419 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1419 + 2 ∧ (p ≠ q ∨ (1419 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1420 (he : Even 1420) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1420 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1420 + 2 ∧ (p ≠ q ∨ (1420 + 1).Prime)) :=
  Or.inl ⟨5, 2837, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1421 (he : Even 1421) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1421 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1421 + 2 ∧ (p ≠ q ∨ (1421 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1422 (he : Even 1422) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1422 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1422 + 2 ∧ (p ≠ q ∨ (1422 + 1).Prime)) :=
  Or.inl ⟨3, 2843, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1423 (he : Even 1423) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1423 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1423 + 2 ∧ (p ≠ q ∨ (1423 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1424 (he : Even 1424) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1424 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1424 + 2 ∧ (p ≠ q ∨ (1424 + 1).Prime)) :=
  Or.inl ⟨7, 2843, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1425 (he : Even 1425) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1425 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1425 + 2 ∧ (p ≠ q ∨ (1425 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1426 (he : Even 1426) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1426 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1426 + 2 ∧ (p ≠ q ∨ (1426 + 1).Prime)) :=
  Or.inl ⟨3, 2851, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1427 (he : Even 1427) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1427 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1427 + 2 ∧ (p ≠ q ∨ (1427 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1428 (he : Even 1428) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1428 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1428 + 2 ∧ (p ≠ q ∨ (1428 + 1).Prime)) :=
  Or.inl ⟨7, 2851, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1429 (he : Even 1429) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1429 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1429 + 2 ∧ (p ≠ q ∨ (1429 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1430 (he : Even 1430) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1430 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1430 + 2 ∧ (p ≠ q ∨ (1430 + 1).Prime)) :=
  Or.inl ⟨5, 2857, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1431 (he : Even 1431) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1431 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1431 + 2 ∧ (p ≠ q ∨ (1431 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1432 (he : Even 1432) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1432 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1432 + 2 ∧ (p ≠ q ∨ (1432 + 1).Prime)) :=
  Or.inl ⟨5, 2861, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1433 (he : Even 1433) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1433 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1433 + 2 ∧ (p ≠ q ∨ (1433 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1434 (he : Even 1434) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1434 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1434 + 2 ∧ (p ≠ q ∨ (1434 + 1).Prime)) :=
  Or.inl ⟨13, 2857, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1435 (he : Even 1435) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1435 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1435 + 2 ∧ (p ≠ q ∨ (1435 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1436 (he : Even 1436) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1436 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1436 + 2 ∧ (p ≠ q ∨ (1436 + 1).Prime)) :=
  Or.inl ⟨13, 2861, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1437 (he : Even 1437) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1437 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1437 + 2 ∧ (p ≠ q ∨ (1437 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1438 (he : Even 1438) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1438 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1438 + 2 ∧ (p ≠ q ∨ (1438 + 1).Prime)) :=
  Or.inl ⟨17, 2861, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1439 (he : Even 1439) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1439 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1439 + 2 ∧ (p ≠ q ∨ (1439 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1440 (he : Even 1440) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1440 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1440 + 2 ∧ (p ≠ q ∨ (1440 + 1).Prime)) :=
  Or.inl ⟨3, 2879, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1441 (he : Even 1441) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1441 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1441 + 2 ∧ (p ≠ q ∨ (1441 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1442 (he : Even 1442) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1442 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1442 + 2 ∧ (p ≠ q ∨ (1442 + 1).Prime)) :=
  Or.inl ⟨7, 2879, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1443 (he : Even 1443) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1443 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1443 + 2 ∧ (p ≠ q ∨ (1443 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1444 (he : Even 1444) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1444 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1444 + 2 ∧ (p ≠ q ∨ (1444 + 1).Prime)) :=
  Or.inl ⟨3, 2887, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1445 (he : Even 1445) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1445 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1445 + 2 ∧ (p ≠ q ∨ (1445 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1446 (he : Even 1446) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1446 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1446 + 2 ∧ (p ≠ q ∨ (1446 + 1).Prime)) :=
  Or.inl ⟨7, 2887, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1447 (he : Even 1447) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1447 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1447 + 2 ∧ (p ≠ q ∨ (1447 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1448 (he : Even 1448) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1448 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1448 + 2 ∧ (p ≠ q ∨ (1448 + 1).Prime)) :=
  Or.inl ⟨11, 2887, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1449 (he : Even 1449) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1449 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1449 + 2 ∧ (p ≠ q ∨ (1449 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1450 (he : Even 1450) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1450 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1450 + 2 ∧ (p ≠ q ∨ (1450 + 1).Prime)) :=
  Or.inl ⟨5, 2897, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1451 (he : Even 1451) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1451 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1451 + 2 ∧ (p ≠ q ∨ (1451 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1452 (he : Even 1452) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1452 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1452 + 2 ∧ (p ≠ q ∨ (1452 + 1).Prime)) :=
  Or.inl ⟨3, 2903, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1453 (he : Even 1453) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1453 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1453 + 2 ∧ (p ≠ q ∨ (1453 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1454 (he : Even 1454) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1454 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1454 + 2 ∧ (p ≠ q ∨ (1454 + 1).Prime)) :=
  Or.inl ⟨7, 2903, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1455 (he : Even 1455) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1455 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1455 + 2 ∧ (p ≠ q ∨ (1455 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1456 (he : Even 1456) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1456 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1456 + 2 ∧ (p ≠ q ∨ (1456 + 1).Prime)) :=
  Or.inl ⟨5, 2909, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1457 (he : Even 1457) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1457 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1457 + 2 ∧ (p ≠ q ∨ (1457 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1458 (he : Even 1458) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1458 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1458 + 2 ∧ (p ≠ q ∨ (1458 + 1).Prime)) :=
  Or.inl ⟨31, 2887, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1459 (he : Even 1459) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1459 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1459 + 2 ∧ (p ≠ q ∨ (1459 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1460 (he : Even 1460) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1460 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1460 + 2 ∧ (p ≠ q ∨ (1460 + 1).Prime)) :=
  Or.inl ⟨5, 2917, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1461 (he : Even 1461) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1461 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1461 + 2 ∧ (p ≠ q ∨ (1461 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1462 (he : Even 1462) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1462 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1462 + 2 ∧ (p ≠ q ∨ (1462 + 1).Prime)) :=
  Or.inl ⟨17, 2909, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1463 (he : Even 1463) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1463 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1463 + 2 ∧ (p ≠ q ∨ (1463 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1464 (he : Even 1464) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1464 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1464 + 2 ∧ (p ≠ q ∨ (1464 + 1).Prime)) :=
  Or.inl ⟨3, 2927, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1465 (he : Even 1465) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1465 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1465 + 2 ∧ (p ≠ q ∨ (1465 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1466 (he : Even 1466) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1466 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1466 + 2 ∧ (p ≠ q ∨ (1466 + 1).Prime)) :=
  Or.inl ⟨7, 2927, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1467 (he : Even 1467) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1467 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1467 + 2 ∧ (p ≠ q ∨ (1467 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1468 (he : Even 1468) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1468 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1468 + 2 ∧ (p ≠ q ∨ (1468 + 1).Prime)) :=
  Or.inl ⟨11, 2927, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1469 (he : Even 1469) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1469 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1469 + 2 ∧ (p ≠ q ∨ (1469 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1470 (he : Even 1470) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1470 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1470 + 2 ∧ (p ≠ q ∨ (1470 + 1).Prime)) :=
  Or.inl ⟨3, 2939, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1471 (he : Even 1471) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1471 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1471 + 2 ∧ (p ≠ q ∨ (1471 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1472 (he : Even 1472) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1472 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1472 + 2 ∧ (p ≠ q ∨ (1472 + 1).Prime)) :=
  Or.inl ⟨7, 2939, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1473 (he : Even 1473) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1473 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1473 + 2 ∧ (p ≠ q ∨ (1473 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1474 (he : Even 1474) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1474 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1474 + 2 ∧ (p ≠ q ∨ (1474 + 1).Prime)) :=
  Or.inl ⟨11, 2939, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1475 (he : Even 1475) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1475 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1475 + 2 ∧ (p ≠ q ∨ (1475 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1476 (he : Even 1476) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1476 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1476 + 2 ∧ (p ≠ q ∨ (1476 + 1).Prime)) :=
  Or.inl ⟨37, 2917, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1477 (he : Even 1477) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1477 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1477 + 2 ∧ (p ≠ q ∨ (1477 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1478 (he : Even 1478) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1478 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1478 + 2 ∧ (p ≠ q ∨ (1478 + 1).Prime)) :=
  Or.inl ⟨5, 2953, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1479 (he : Even 1479) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1479 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1479 + 2 ∧ (p ≠ q ∨ (1479 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1480 (he : Even 1480) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1480 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1480 + 2 ∧ (p ≠ q ∨ (1480 + 1).Prime)) :=
  Or.inl ⟨5, 2957, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1481 (he : Even 1481) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1481 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1481 + 2 ∧ (p ≠ q ∨ (1481 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1482 (he : Even 1482) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1482 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1482 + 2 ∧ (p ≠ q ∨ (1482 + 1).Prime)) :=
  Or.inl ⟨3, 2963, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1483 (he : Even 1483) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1483 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1483 + 2 ∧ (p ≠ q ∨ (1483 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1484 (he : Even 1484) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1484 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1484 + 2 ∧ (p ≠ q ∨ (1484 + 1).Prime)) :=
  Or.inl ⟨7, 2963, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1485 (he : Even 1485) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1485 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1485 + 2 ∧ (p ≠ q ∨ (1485 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1486 (he : Even 1486) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1486 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1486 + 2 ∧ (p ≠ q ∨ (1486 + 1).Prime)) :=
  Or.inl ⟨3, 2971, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1487 (he : Even 1487) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1487 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1487 + 2 ∧ (p ≠ q ∨ (1487 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1488 (he : Even 1488) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1488 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1488 + 2 ∧ (p ≠ q ∨ (1488 + 1).Prime)) :=
  Or.inl ⟨7, 2971, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1489 (he : Even 1489) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1489 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1489 + 2 ∧ (p ≠ q ∨ (1489 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1490 (he : Even 1490) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1490 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1490 + 2 ∧ (p ≠ q ∨ (1490 + 1).Prime)) :=
  Or.inl ⟨11, 2971, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1491 (he : Even 1491) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1491 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1491 + 2 ∧ (p ≠ q ∨ (1491 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1492 (he : Even 1492) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1492 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1492 + 2 ∧ (p ≠ q ∨ (1492 + 1).Prime)) :=
  Or.inl ⟨17, 2969, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1493 (he : Even 1493) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1493 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1493 + 2 ∧ (p ≠ q ∨ (1493 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1494 (he : Even 1494) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1494 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1494 + 2 ∧ (p ≠ q ∨ (1494 + 1).Prime)) :=
  Or.inl ⟨19, 2971, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1495 (he : Even 1495) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1495 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1495 + 2 ∧ (p ≠ q ∨ (1495 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1496 (he : Even 1496) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1496 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1496 + 2 ∧ (p ≠ q ∨ (1496 + 1).Prime)) :=
  Or.inl ⟨23, 2971, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1497 (he : Even 1497) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1497 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1497 + 2 ∧ (p ≠ q ∨ (1497 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1498 (he : Even 1498) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1498 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1498 + 2 ∧ (p ≠ q ∨ (1498 + 1).Prime)) :=
  Or.inl ⟨29, 2969, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1499 (he : Even 1499) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1499 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1499 + 2 ∧ (p ≠ q ∨ (1499 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1500 (he : Even 1500) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1500 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1500 + 2 ∧ (p ≠ q ∨ (1500 + 1).Prime)) :=
  Or.inl ⟨3, 2999, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1501 (he : Even 1501) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1501 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1501 + 2 ∧ (p ≠ q ∨ (1501 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1502 (he : Even 1502) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1502 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1502 + 2 ∧ (p ≠ q ∨ (1502 + 1).Prime)) :=
  Or.inl ⟨5, 3001, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1503 (he : Even 1503) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1503 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1503 + 2 ∧ (p ≠ q ∨ (1503 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1504 (he : Even 1504) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1504 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1504 + 2 ∧ (p ≠ q ∨ (1504 + 1).Prime)) :=
  Or.inl ⟨11, 2999, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1505 (he : Even 1505) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1505 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1505 + 2 ∧ (p ≠ q ∨ (1505 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1506 (he : Even 1506) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1506 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1506 + 2 ∧ (p ≠ q ∨ (1506 + 1).Prime)) :=
  Or.inl ⟨3, 3011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1507 (he : Even 1507) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1507 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1507 + 2 ∧ (p ≠ q ∨ (1507 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1508 (he : Even 1508) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1508 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1508 + 2 ∧ (p ≠ q ∨ (1508 + 1).Prime)) :=
  Or.inl ⟨7, 3011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1509 (he : Even 1509) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1509 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1509 + 2 ∧ (p ≠ q ∨ (1509 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1510 (he : Even 1510) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1510 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1510 + 2 ∧ (p ≠ q ∨ (1510 + 1).Prime)) :=
  Or.inl ⟨3, 3019, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1511 (he : Even 1511) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1511 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1511 + 2 ∧ (p ≠ q ∨ (1511 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1512 (he : Even 1512) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1512 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1512 + 2 ∧ (p ≠ q ∨ (1512 + 1).Prime)) :=
  Or.inl ⟨3, 3023, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1513 (he : Even 1513) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1513 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1513 + 2 ∧ (p ≠ q ∨ (1513 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1514 (he : Even 1514) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1514 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1514 + 2 ∧ (p ≠ q ∨ (1514 + 1).Prime)) :=
  Or.inl ⟨7, 3023, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1515 (he : Even 1515) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1515 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1515 + 2 ∧ (p ≠ q ∨ (1515 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1516 (he : Even 1516) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1516 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1516 + 2 ∧ (p ≠ q ∨ (1516 + 1).Prime)) :=
  Or.inl ⟨11, 3023, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1517 (he : Even 1517) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1517 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1517 + 2 ∧ (p ≠ q ∨ (1517 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1518 (he : Even 1518) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1518 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1518 + 2 ∧ (p ≠ q ∨ (1518 + 1).Prime)) :=
  Or.inl ⟨19, 3019, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1519 (he : Even 1519) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1519 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1519 + 2 ∧ (p ≠ q ∨ (1519 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1520 (he : Even 1520) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1520 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1520 + 2 ∧ (p ≠ q ∨ (1520 + 1).Prime)) :=
  Or.inl ⟨5, 3037, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1521 (he : Even 1521) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1521 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1521 + 2 ∧ (p ≠ q ∨ (1521 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1522 (he : Even 1522) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1522 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1522 + 2 ∧ (p ≠ q ∨ (1522 + 1).Prime)) :=
  Or.inl ⟨5, 3041, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1523 (he : Even 1523) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1523 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1523 + 2 ∧ (p ≠ q ∨ (1523 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1524 (he : Even 1524) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1524 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1524 + 2 ∧ (p ≠ q ∨ (1524 + 1).Prime)) :=
  Or.inl ⟨13, 3037, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1525 (he : Even 1525) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1525 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1525 + 2 ∧ (p ≠ q ∨ (1525 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1526 (he : Even 1526) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1526 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1526 + 2 ∧ (p ≠ q ∨ (1526 + 1).Prime)) :=
  Or.inl ⟨5, 3049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1527 (he : Even 1527) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1527 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1527 + 2 ∧ (p ≠ q ∨ (1527 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1528 (he : Even 1528) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1528 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1528 + 2 ∧ (p ≠ q ∨ (1528 + 1).Prime)) :=
  Or.inl ⟨17, 3041, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1529 (he : Even 1529) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1529 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1529 + 2 ∧ (p ≠ q ∨ (1529 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1530 (he : Even 1530) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1530 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1530 + 2 ∧ (p ≠ q ∨ (1530 + 1).Prime)) :=
  Or.inl ⟨13, 3049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1531 (he : Even 1531) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1531 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1531 + 2 ∧ (p ≠ q ∨ (1531 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1532 (he : Even 1532) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1532 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1532 + 2 ∧ (p ≠ q ∨ (1532 + 1).Prime)) :=
  Or.inl ⟨5, 3061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1533 (he : Even 1533) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1533 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1533 + 2 ∧ (p ≠ q ∨ (1533 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1534 (he : Even 1534) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1534 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1534 + 2 ∧ (p ≠ q ∨ (1534 + 1).Prime)) :=
  Or.inl ⟨3, 3067, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1535 (he : Even 1535) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1535 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1535 + 2 ∧ (p ≠ q ∨ (1535 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1536 (he : Even 1536) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1536 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1536 + 2 ∧ (p ≠ q ∨ (1536 + 1).Prime)) :=
  Or.inl ⟨7, 3067, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1537 (he : Even 1537) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1537 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1537 + 2 ∧ (p ≠ q ∨ (1537 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1538 (he : Even 1538) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1538 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1538 + 2 ∧ (p ≠ q ∨ (1538 + 1).Prime)) :=
  Or.inl ⟨11, 3067, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1539 (he : Even 1539) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1539 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1539 + 2 ∧ (p ≠ q ∨ (1539 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1540 (he : Even 1540) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1540 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1540 + 2 ∧ (p ≠ q ∨ (1540 + 1).Prime)) :=
  Or.inl ⟨3, 3079, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1541 (he : Even 1541) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1541 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1541 + 2 ∧ (p ≠ q ∨ (1541 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1542 (he : Even 1542) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1542 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1542 + 2 ∧ (p ≠ q ∨ (1542 + 1).Prime)) :=
  Or.inl ⟨3, 3083, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1543 (he : Even 1543) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1543 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1543 + 2 ∧ (p ≠ q ∨ (1543 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1544 (he : Even 1544) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1544 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1544 + 2 ∧ (p ≠ q ∨ (1544 + 1).Prime)) :=
  Or.inl ⟨7, 3083, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1545 (he : Even 1545) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1545 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1545 + 2 ∧ (p ≠ q ∨ (1545 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1546 (he : Even 1546) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1546 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1546 + 2 ∧ (p ≠ q ∨ (1546 + 1).Prime)) :=
  Or.inl ⟨5, 3089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1547 (he : Even 1547) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1547 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1547 + 2 ∧ (p ≠ q ∨ (1547 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1548 (he : Even 1548) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1548 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1548 + 2 ∧ (p ≠ q ∨ (1548 + 1).Prime)) :=
  Or.inl ⟨19, 3079, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1549 (he : Even 1549) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1549 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1549 + 2 ∧ (p ≠ q ∨ (1549 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1550 (he : Even 1550) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1550 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1550 + 2 ∧ (p ≠ q ∨ (1550 + 1).Prime)) :=
  Or.inl ⟨13, 3089, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1401_1425 (n : ℕ) (hlo : 1401 ≤ n) (hhi : n ≤ 1425) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_1426_1450 (n : ℕ) (hlo : 1426 ≤ n) (hhi : n ≤ 1450) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_1451_1475 (n : ℕ) (hlo : 1451 ≤ n) (hhi : n ≤ 1475) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_1476_1500 (n : ℕ) (hlo : 1476 ≤ n) (hhi : n ≤ 1500) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_1501_1525 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1525) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_1526_1550 (n : ℕ) (hlo : 1526 ≤ n) (hhi : n ≤ 1550) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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

private theorem of_range (n : ℕ) (hlo : 1401 ≤ n) (hN : n ≤ 1550) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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

def H1 : Prop := ∀ n : ℕ, 1400 < n → n ≤ 1550 → Even n → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime))

def H2 : Prop := ∀ n : ℕ, 1550 < n → Even n → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime))

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1401 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1550
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
