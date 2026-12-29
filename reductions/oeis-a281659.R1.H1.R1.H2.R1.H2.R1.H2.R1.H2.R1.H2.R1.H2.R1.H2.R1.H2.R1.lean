import OMAReductions.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a281659.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at core = 1435 (cases in [1286, 1435]). -/

namespace OMA.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a281659

private theorem exists_1286 (hp1 : Odd 1286) (hp2 : Squarefree 1286) (hp3 : (∀ first second : ℕ, 1286 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1286) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1287 (hp1 : Odd 1287) (hp2 : Squarefree 1287) (hp3 : (∀ first second : ℕ, 1287 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1287) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1288 (hp1 : Odd 1288) (hp2 : Squarefree 1288) (hp3 : (∀ first second : ℕ, 1288 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1288) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1289 (hp1 : Odd 1289) (hp2 : Squarefree 1289) (hp3 : (∀ first second : ℕ, 1289 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1289) x y z w :=
  by exact ⟨9, 45, 5, 55, ⟨423, by decide⟩, by decide⟩
private theorem exists_1290 (hp1 : Odd 1290) (hp2 : Squarefree 1290) (hp3 : (∀ first second : ℕ, 1290 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1290) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1291 (hp1 : Odd 1291) (hp2 : Squarefree 1291) (hp3 : (∀ first second : ℕ, 1291 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1291) x y z w :=
  by exact ⟨5, 7, 61, 37, ⟨395, by decide⟩, by decide⟩
private theorem exists_1292 (hp1 : Odd 1292) (hp2 : Squarefree 1292) (hp3 : (∀ first second : ℕ, 1292 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1292) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1293 (hp1 : Odd 1293) (hp2 : Squarefree 1293) (hp3 : (∀ first second : ℕ, 1293 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1293) x y z w :=
  by exact ⟨0, 64, 20, 26, ⟨328, by decide⟩, by decide⟩
private theorem exists_1294 (hp1 : Odd 1294) (hp2 : Squarefree 1294) (hp3 : (∀ first second : ℕ, 1294 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1294) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1295 (hp1 : Odd 1295) (hp2 : Squarefree 1295) (hp3 : (∀ first second : ℕ, 1295 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1295) x y z w :=
  by exact ⟨1, 43, 9, 57, ⟨433, by decide⟩, by decide⟩
private theorem exists_1296 (hp1 : Odd 1296) (hp2 : Squarefree 1296) (hp3 : (∀ first second : ℕ, 1296 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1296) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1297 (hp1 : Odd 1297) (hp2 : Squarefree 1297) (hp3 : (∀ first second : ℕ, 1297 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1297) x y z w :=
  by exact ⟨5, 43, 55, 17, ⟨341, by decide⟩, by decide⟩
private theorem exists_1298 (hp1 : Odd 1298) (hp2 : Squarefree 1298) (hp3 : (∀ first second : ℕ, 1298 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1298) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1299 (hp1 : Odd 1299) (hp2 : Squarefree 1299) (hp3 : (∀ first second : ℕ, 1299 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1299) x y z w :=
  by exact ⟨10, 46, 48, 26, ⟨350, by decide⟩, by decide⟩
private theorem exists_1300 (hp1 : Odd 1300) (hp2 : Squarefree 1300) (hp3 : (∀ first second : ℕ, 1300 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1300) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1301 (hp1 : Odd 1301) (hp2 : Squarefree 1301) (hp3 : (∀ first second : ℕ, 1301 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1301) x y z w :=
  by exact ⟨0, 48, 20, 50, ⟨408, by decide⟩, by decide⟩
private theorem exists_1302 (hp1 : Odd 1302) (hp2 : Squarefree 1302) (hp3 : (∀ first second : ℕ, 1302 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1302) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1303 (hp1 : Odd 1303) (hp2 : Squarefree 1303) (hp3 : (∀ first second : ℕ, 1303 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1303) x y z w :=
  by exact ⟨10, 4, 70, 14, ⟨358, by decide⟩, by decide⟩
private theorem exists_1304 (hp1 : Odd 1304) (hp2 : Squarefree 1304) (hp3 : (∀ first second : ℕ, 1304 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1304) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1305 (hp1 : Odd 1305) (hp2 : Squarefree 1305) (hp3 : (∀ first second : ℕ, 1305 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1305) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1306 (hp1 : Odd 1306) (hp2 : Squarefree 1306) (hp3 : (∀ first second : ℕ, 1306 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1306) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1307 (hp1 : Odd 1307) (hp2 : Squarefree 1307) (hp3 : (∀ first second : ℕ, 1307 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1307) x y z w :=
  by exact ⟨2, 2, 48, 54, ⟨442, by decide⟩, by decide⟩
private theorem exists_1308 (hp1 : Odd 1308) (hp2 : Squarefree 1308) (hp3 : (∀ first second : ℕ, 1308 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1308) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1309 (hp1 : Odd 1309) (hp2 : Squarefree 1309) (hp3 : (∀ first second : ℕ, 1309 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1309) x y z w :=
  by exact ⟨1, 53, 5, 49, ⟨401, by decide⟩, by decide⟩
private theorem exists_1310 (hp1 : Odd 1310) (hp2 : Squarefree 1310) (hp3 : (∀ first second : ℕ, 1310 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1310) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1311 (hp1 : Odd 1311) (hp2 : Squarefree 1311) (hp3 : (∀ first second : ℕ, 1311 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1311) x y z w :=
  by exact ⟨1, 47, 53, 15, ⟨337, by decide⟩, by decide⟩
private theorem exists_1312 (hp1 : Odd 1312) (hp2 : Squarefree 1312) (hp3 : (∀ first second : ℕ, 1312 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1312) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1313 (hp1 : Odd 1313) (hp2 : Squarefree 1313) (hp3 : (∀ first second : ℕ, 1313 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1313) x y z w :=
  by exact ⟨3, 1, 61, 39, ⟨403, by decide⟩, by decide⟩
private theorem exists_1314 (hp1 : Odd 1314) (hp2 : Squarefree 1314) (hp3 : (∀ first second : ℕ, 1314 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1314) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1315 (hp1 : Odd 1315) (hp2 : Squarefree 1315) (hp3 : (∀ first second : ℕ, 1315 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1315) x y z w :=
  by exact ⟨11, 37, 59, 17, ⟨347, by decide⟩, by decide⟩
private theorem exists_1316 (hp1 : Odd 1316) (hp2 : Squarefree 1316) (hp3 : (∀ first second : ℕ, 1316 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1316) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1317 (hp1 : Odd 1317) (hp2 : Squarefree 1317) (hp3 : (∀ first second : ℕ, 1317 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1317) x y z w :=
  by exact ⟨2, 72, 4, 8, ⟨294, by decide⟩, by decide⟩
private theorem exists_1318 (hp1 : Odd 1318) (hp2 : Squarefree 1318) (hp3 : (∀ first second : ℕ, 1318 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1318) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1319 (hp1 : Odd 1319) (hp2 : Squarefree 1319) (hp3 : (∀ first second : ℕ, 1319 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1319) x y z w :=
  by exact ⟨3, 39, 61, 5, ⟨339, by decide⟩, by decide⟩
private theorem exists_1320 (hp1 : Odd 1320) (hp2 : Squarefree 1320) (hp3 : (∀ first second : ℕ, 1320 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1320) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1321 (hp1 : Odd 1321) (hp2 : Squarefree 1321) (hp3 : (∀ first second : ℕ, 1321 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1321) x y z w :=
  by exact ⟨10, 0, 72, 0, ⟨354, by decide⟩, by decide⟩
private theorem exists_1322 (hp1 : Odd 1322) (hp2 : Squarefree 1322) (hp3 : (∀ first second : ℕ, 1322 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1322) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1323 (hp1 : Odd 1323) (hp2 : Squarefree 1323) (hp3 : (∀ first second : ℕ, 1323 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1323) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1324 (hp1 : Odd 1324) (hp2 : Squarefree 1324) (hp3 : (∀ first second : ℕ, 1324 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1324) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1325 (hp1 : Odd 1325) (hp2 : Squarefree 1325) (hp3 : (∀ first second : ℕ, 1325 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1325) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_1326 (hp1 : Odd 1326) (hp2 : Squarefree 1326) (hp3 : (∀ first second : ℕ, 1326 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1326) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1327 (hp1 : Odd 1327) (hp2 : Squarefree 1327) (hp3 : (∀ first second : ℕ, 1327 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1327) x y z w :=
  by exact ⟨1, 31, 61, 25, ⟨367, by decide⟩, by decide⟩
private theorem exists_1328 (hp1 : Odd 1328) (hp2 : Squarefree 1328) (hp3 : (∀ first second : ℕ, 1328 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1328) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1329 (hp1 : Odd 1329) (hp2 : Squarefree 1329) (hp3 : (∀ first second : ℕ, 1329 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1329) x y z w :=
  by exact ⟨0, 34, 32, 56, ⟨440, by decide⟩, by decide⟩
private theorem exists_1330 (hp1 : Odd 1330) (hp2 : Squarefree 1330) (hp3 : (∀ first second : ℕ, 1330 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1330) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1331 (hp1 : Odd 1331) (hp2 : Squarefree 1331) (hp3 : (∀ first second : ℕ, 1331 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1331) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 11 (by decide))
private theorem exists_1332 (hp1 : Odd 1332) (hp2 : Squarefree 1332) (hp3 : (∀ first second : ℕ, 1332 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1332) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1333 (hp1 : Odd 1333) (hp2 : Squarefree 1333) (hp3 : (∀ first second : ℕ, 1333 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1333) x y z w :=
  by exact ⟨1, 41, 53, 29, ⟨367, by decide⟩, by decide⟩
private theorem exists_1334 (hp1 : Odd 1334) (hp2 : Squarefree 1334) (hp3 : (∀ first second : ℕ, 1334 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1334) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1335 (hp1 : Odd 1335) (hp2 : Squarefree 1335) (hp3 : (∀ first second : ℕ, 1335 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1335) x y z w :=
  by exact ⟨1, 43, 59, 3, ⟨337, by decide⟩, by decide⟩
private theorem exists_1336 (hp1 : Odd 1336) (hp2 : Squarefree 1336) (hp3 : (∀ first second : ℕ, 1336 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1336) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1337 (hp1 : Odd 1337) (hp2 : Squarefree 1337) (hp3 : (∀ first second : ℕ, 1337 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1337) x y z w :=
  by exact ⟨3, 37, 1, 63, ⟨461, by decide⟩, by decide⟩
private theorem exists_1338 (hp1 : Odd 1338) (hp2 : Squarefree 1338) (hp3 : (∀ first second : ℕ, 1338 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1338) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1339 (hp1 : Odd 1339) (hp2 : Squarefree 1339) (hp3 : (∀ first second : ℕ, 1339 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1339) x y z w :=
  by exact ⟨2, 16, 14, 70, ⟨494, by decide⟩, by decide⟩
private theorem exists_1340 (hp1 : Odd 1340) (hp2 : Squarefree 1340) (hp3 : (∀ first second : ℕ, 1340 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1340) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1341 (hp1 : Odd 1341) (hp2 : Squarefree 1341) (hp3 : (∀ first second : ℕ, 1341 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1341) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1342 (hp1 : Odd 1342) (hp2 : Squarefree 1342) (hp3 : (∀ first second : ℕ, 1342 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1342) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1343 (hp1 : Odd 1343) (hp2 : Squarefree 1343) (hp3 : (∀ first second : ℕ, 1343 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1343) x y z w :=
  by exact ⟨3, 19, 59, 39, ⟨403, by decide⟩, by decide⟩
private theorem exists_1344 (hp1 : Odd 1344) (hp2 : Squarefree 1344) (hp3 : (∀ first second : ℕ, 1344 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1344) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1345 (hp1 : Odd 1345) (hp2 : Squarefree 1345) (hp3 : (∀ first second : ℕ, 1345 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1345) x y z w :=
  by exact ⟨11, 37, 61, 13, ⟨347, by decide⟩, by decide⟩
private theorem exists_1346 (hp1 : Odd 1346) (hp2 : Squarefree 1346) (hp3 : (∀ first second : ℕ, 1346 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1346) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1347 (hp1 : Odd 1347) (hp2 : Squarefree 1347) (hp3 : (∀ first second : ℕ, 1347 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1347) x y z w :=
  by exact ⟨1, 45, 49, 31, ⟨369, by decide⟩, by decide⟩
private theorem exists_1348 (hp1 : Odd 1348) (hp2 : Squarefree 1348) (hp3 : (∀ first second : ℕ, 1348 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1348) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1349 (hp1 : Odd 1349) (hp2 : Squarefree 1349) (hp3 : (∀ first second : ℕ, 1349 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1349) x y z w :=
  by exact ⟨0, 24, 68, 14, ⟨360, by decide⟩, by decide⟩
private theorem exists_1350 (hp1 : Odd 1350) (hp2 : Squarefree 1350) (hp3 : (∀ first second : ℕ, 1350 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1350) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1351 (hp1 : Odd 1351) (hp2 : Squarefree 1351) (hp3 : (∀ first second : ℕ, 1351 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1351) x y z w :=
  by exact ⟨1, 43, 23, 55, ⟨433, by decide⟩, by decide⟩
private theorem exists_1352 (hp1 : Odd 1352) (hp2 : Squarefree 1352) (hp3 : (∀ first second : ℕ, 1352 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1352) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1353 (hp1 : Odd 1353) (hp2 : Squarefree 1353) (hp3 : (∀ first second : ℕ, 1353 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1353) x y z w :=
  by exact ⟨1, 9, 71, 17, ⟨369, by decide⟩, by decide⟩
private theorem exists_1354 (hp1 : Odd 1354) (hp2 : Squarefree 1354) (hp3 : (∀ first second : ℕ, 1354 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1354) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1355 (hp1 : Odd 1355) (hp2 : Squarefree 1355) (hp3 : (∀ first second : ℕ, 1355 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1355) x y z w :=
  by exact ⟨1, 37, 9, 63, ⟨463, by decide⟩, by decide⟩
private theorem exists_1356 (hp1 : Odd 1356) (hp2 : Squarefree 1356) (hp3 : (∀ first second : ℕ, 1356 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1356) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1357 (hp1 : Odd 1357) (hp2 : Squarefree 1357) (hp3 : (∀ first second : ℕ, 1357 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1357) x y z w :=
  by exact ⟨5, 47, 55, 13, ⟨341, by decide⟩, by decide⟩
private theorem exists_1358 (hp1 : Odd 1358) (hp2 : Squarefree 1358) (hp3 : (∀ first second : ℕ, 1358 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1358) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1359 (hp1 : Odd 1359) (hp2 : Squarefree 1359) (hp3 : (∀ first second : ℕ, 1359 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1359) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1360 (hp1 : Odd 1360) (hp2 : Squarefree 1360) (hp3 : (∀ first second : ℕ, 1360 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1360) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1361 (hp1 : Odd 1361) (hp2 : Squarefree 1361) (hp3 : (∀ first second : ℕ, 1361 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1361) x y z w :=
  by exact ⟨0, 66, 32, 8, ⟨312, by decide⟩, by decide⟩
private theorem exists_1362 (hp1 : Odd 1362) (hp2 : Squarefree 1362) (hp3 : (∀ first second : ℕ, 1362 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1362) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1363 (hp1 : Odd 1363) (hp2 : Squarefree 1363) (hp3 : (∀ first second : ℕ, 1363 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1363) x y z w :=
  by exact ⟨1, 19, 61, 37, ⟨401, by decide⟩, by decide⟩
private theorem exists_1364 (hp1 : Odd 1364) (hp2 : Squarefree 1364) (hp3 : (∀ first second : ℕ, 1364 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1364) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1365 (hp1 : Odd 1365) (hp2 : Squarefree 1365) (hp3 : (∀ first second : ℕ, 1365 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1365) x y z w :=
  by exact ⟨1, 55, 47, 15, ⟨335, by decide⟩, by decide⟩
private theorem exists_1366 (hp1 : Odd 1366) (hp2 : Squarefree 1366) (hp3 : (∀ first second : ℕ, 1366 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1366) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1367 (hp1 : Odd 1367) (hp2 : Squarefree 1367) (hp3 : (∀ first second : ℕ, 1367 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1367) x y z w :=
  by exact ⟨6, 54, 46, 20, ⟨342, by decide⟩, by decide⟩
private theorem exists_1368 (hp1 : Odd 1368) (hp2 : Squarefree 1368) (hp3 : (∀ first second : ℕ, 1368 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1368) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1369 (hp1 : Odd 1369) (hp2 : Squarefree 1369) (hp3 : (∀ first second : ℕ, 1369 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1369) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 37 (by decide))
private theorem exists_1370 (hp1 : Odd 1370) (hp2 : Squarefree 1370) (hp3 : (∀ first second : ℕ, 1370 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1370) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1371 (hp1 : Odd 1371) (hp2 : Squarefree 1371) (hp3 : (∀ first second : ℕ, 1371 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1371) x y z w :=
  by exact ⟨2, 46, 0, 58, ⟨442, by decide⟩, by decide⟩
private theorem exists_1372 (hp1 : Odd 1372) (hp2 : Squarefree 1372) (hp3 : (∀ first second : ℕ, 1372 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1372) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1373 (hp1 : Odd 1373) (hp2 : Squarefree 1373) (hp3 : (∀ first second : ℕ, 1373 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1373) x y z w :=
  by exact ⟨3, 19, 19, 69, ⟨493, by decide⟩, by decide⟩
private theorem exists_1374 (hp1 : Odd 1374) (hp2 : Squarefree 1374) (hp3 : (∀ first second : ℕ, 1374 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1374) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1375 (hp1 : Odd 1375) (hp2 : Squarefree 1375) (hp3 : (∀ first second : ℕ, 1375 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1375) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_1376 (hp1 : Odd 1376) (hp2 : Squarefree 1376) (hp3 : (∀ first second : ℕ, 1376 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1376) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1377 (hp1 : Odd 1377) (hp2 : Squarefree 1377) (hp3 : (∀ first second : ℕ, 1377 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1377) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1378 (hp1 : Odd 1378) (hp2 : Squarefree 1378) (hp3 : (∀ first second : ℕ, 1378 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1378) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1379 (hp1 : Odd 1379) (hp2 : Squarefree 1379) (hp3 : (∀ first second : ℕ, 1379 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1379) x y z w :=
  by exact ⟨3, 9, 55, 49, ⟨435, by decide⟩, by decide⟩
private theorem exists_1380 (hp1 : Odd 1380) (hp2 : Squarefree 1380) (hp3 : (∀ first second : ℕ, 1380 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1380) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1381 (hp1 : Odd 1381) (hp2 : Squarefree 1381) (hp3 : (∀ first second : ℕ, 1381 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1381) x y z w :=
  by exact ⟨1, 47, 17, 55, ⟨433, by decide⟩, by decide⟩
private theorem exists_1382 (hp1 : Odd 1382) (hp2 : Squarefree 1382) (hp3 : (∀ first second : ℕ, 1382 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1382) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1383 (hp1 : Odd 1383) (hp2 : Squarefree 1383) (hp3 : (∀ first second : ℕ, 1383 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1383) x y z w :=
  by exact ⟨1, 61, 37, 21, ⟨337, by decide⟩, by decide⟩
private theorem exists_1384 (hp1 : Odd 1384) (hp2 : Squarefree 1384) (hp3 : (∀ first second : ℕ, 1384 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1384) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1385 (hp1 : Odd 1385) (hp2 : Squarefree 1385) (hp3 : (∀ first second : ℕ, 1385 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1385) x y z w :=
  by exact ⟨0, 70, 8, 24, ⟨328, by decide⟩, by decide⟩
private theorem exists_1386 (hp1 : Odd 1386) (hp2 : Squarefree 1386) (hp3 : (∀ first second : ℕ, 1386 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1386) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1387 (hp1 : Odd 1387) (hp2 : Squarefree 1387) (hp3 : (∀ first second : ℕ, 1387 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1387) x y z w :=
  by exact ⟨1, 59, 29, 35, ⟨367, by decide⟩, by decide⟩
private theorem exists_1388 (hp1 : Odd 1388) (hp2 : Squarefree 1388) (hp3 : (∀ first second : ℕ, 1388 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1388) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1389 (hp1 : Odd 1389) (hp2 : Squarefree 1389) (hp3 : (∀ first second : ℕ, 1389 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1389) x y z w :=
  by exact ⟨5, 17, 39, 61, ⟨469, by decide⟩, by decide⟩
private theorem exists_1390 (hp1 : Odd 1390) (hp2 : Squarefree 1390) (hp3 : (∀ first second : ℕ, 1390 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1390) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1391 (hp1 : Odd 1391) (hp2 : Squarefree 1391) (hp3 : (∀ first second : ℕ, 1391 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1391) x y z w :=
  by exact ⟨2, 58, 36, 30, ⟨358, by decide⟩, by decide⟩
private theorem exists_1392 (hp1 : Odd 1392) (hp2 : Squarefree 1392) (hp3 : (∀ first second : ℕ, 1392 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1392) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1393 (hp1 : Odd 1393) (hp2 : Squarefree 1393) (hp3 : (∀ first second : ℕ, 1393 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1393) x y z w :=
  by exact ⟨5, 29, 59, 35, ⟨395, by decide⟩, by decide⟩
private theorem exists_1394 (hp1 : Odd 1394) (hp2 : Squarefree 1394) (hp3 : (∀ first second : ℕ, 1394 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1394) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1395 (hp1 : Odd 1395) (hp2 : Squarefree 1395) (hp3 : (∀ first second : ℕ, 1395 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1395) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1396 (hp1 : Odd 1396) (hp2 : Squarefree 1396) (hp3 : (∀ first second : ℕ, 1396 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1396) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1397 (hp1 : Odd 1397) (hp2 : Squarefree 1397) (hp3 : (∀ first second : ℕ, 1397 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1397) x y z w :=
  by exact ⟨3, 53, 41, 33, ⟨371, by decide⟩, by decide⟩
private theorem exists_1398 (hp1 : Odd 1398) (hp2 : Squarefree 1398) (hp3 : (∀ first second : ℕ, 1398 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1398) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1399 (hp1 : Odd 1399) (hp2 : Squarefree 1399) (hp3 : (∀ first second : ℕ, 1399 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1399) x y z w :=
  by exact ⟨5, 11, 67, 31, ⟨395, by decide⟩, by decide⟩
private theorem exists_1400 (hp1 : Odd 1400) (hp2 : Squarefree 1400) (hp3 : (∀ first second : ℕ, 1400 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1400) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1401 (hp1 : Odd 1401) (hp2 : Squarefree 1401) (hp3 : (∀ first second : ℕ, 1401 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1401) x y z w :=
  by exact ⟨1, 73, 15, 7, ⟨305, by decide⟩, by decide⟩
private theorem exists_1402 (hp1 : Odd 1402) (hp2 : Squarefree 1402) (hp3 : (∀ first second : ℕ, 1402 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1402) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1403 (hp1 : Odd 1403) (hp2 : Squarefree 1403) (hp3 : (∀ first second : ℕ, 1403 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1403) x y z w :=
  by exact ⟨3, 41, 49, 39, ⟨397, by decide⟩, by decide⟩
private theorem exists_1404 (hp1 : Odd 1404) (hp2 : Squarefree 1404) (hp3 : (∀ first second : ℕ, 1404 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1404) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1405 (hp1 : Odd 1405) (hp2 : Squarefree 1405) (hp3 : (∀ first second : ℕ, 1405 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1405) x y z w :=
  by exact ⟨1, 43, 31, 53, ⟨433, by decide⟩, by decide⟩
private theorem exists_1406 (hp1 : Odd 1406) (hp2 : Squarefree 1406) (hp3 : (∀ first second : ℕ, 1406 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1406) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1407 (hp1 : Odd 1407) (hp2 : Squarefree 1407) (hp3 : (∀ first second : ℕ, 1407 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1407) x y z w :=
  by exact ⟨1, 7, 67, 33, ⟨401, by decide⟩, by decide⟩
private theorem exists_1408 (hp1 : Odd 1408) (hp2 : Squarefree 1408) (hp3 : (∀ first second : ℕ, 1408 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1408) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1409 (hp1 : Odd 1409) (hp2 : Squarefree 1409) (hp3 : (∀ first second : ℕ, 1409 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1409) x y z w :=
  by exact ⟨0, 30, 56, 40, ⟨408, by decide⟩, by decide⟩
private theorem exists_1410 (hp1 : Odd 1410) (hp2 : Squarefree 1410) (hp3 : (∀ first second : ℕ, 1410 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1410) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1411 (hp1 : Odd 1411) (hp2 : Squarefree 1411) (hp3 : (∀ first second : ℕ, 1411 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1411) x y z w :=
  by exact ⟨1, 53, 53, 5, ⟨337, by decide⟩, by decide⟩
private theorem exists_1412 (hp1 : Odd 1412) (hp2 : Squarefree 1412) (hp3 : (∀ first second : ℕ, 1412 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1412) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1413 (hp1 : Odd 1413) (hp2 : Squarefree 1413) (hp3 : (∀ first second : ℕ, 1413 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1413) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1414 (hp1 : Odd 1414) (hp2 : Squarefree 1414) (hp3 : (∀ first second : ℕ, 1414 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1414) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1415 (hp1 : Odd 1415) (hp2 : Squarefree 1415) (hp3 : (∀ first second : ℕ, 1415 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1415) x y z w :=
  by exact ⟨6, 18, 44, 58, ⟨462, by decide⟩, by decide⟩
private theorem exists_1416 (hp1 : Odd 1416) (hp2 : Squarefree 1416) (hp3 : (∀ first second : ℕ, 1416 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1416) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1417 (hp1 : Odd 1417) (hp2 : Squarefree 1417) (hp3 : (∀ first second : ℕ, 1417 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1417) x y z w :=
  by exact ⟨2, 32, 68, 4, ⟨358, by decide⟩, by decide⟩
private theorem exists_1418 (hp1 : Odd 1418) (hp2 : Squarefree 1418) (hp3 : (∀ first second : ℕ, 1418 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1418) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1419 (hp1 : Odd 1419) (hp2 : Squarefree 1419) (hp3 : (∀ first second : ℕ, 1419 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1419) x y z w :=
  by exact ⟨1, 33, 65, 19, ⟨369, by decide⟩, by decide⟩
private theorem exists_1420 (hp1 : Odd 1420) (hp2 : Squarefree 1420) (hp3 : (∀ first second : ℕ, 1420 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1420) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1421 (hp1 : Odd 1421) (hp2 : Squarefree 1421) (hp3 : (∀ first second : ℕ, 1421 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1421) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 7 (by decide))
private theorem exists_1422 (hp1 : Odd 1422) (hp2 : Squarefree 1422) (hp3 : (∀ first second : ℕ, 1422 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1422) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1423 (hp1 : Odd 1423) (hp2 : Squarefree 1423) (hp3 : (∀ first second : ℕ, 1423 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1423) x y z w :=
  by exact ⟨2, 50, 52, 22, ⟨358, by decide⟩, by decide⟩
private theorem exists_1424 (hp1 : Odd 1424) (hp2 : Squarefree 1424) (hp3 : (∀ first second : ℕ, 1424 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1424) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1425 (hp1 : Odd 1425) (hp2 : Squarefree 1425) (hp3 : (∀ first second : ℕ, 1425 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1425) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_1426 (hp1 : Odd 1426) (hp2 : Squarefree 1426) (hp3 : (∀ first second : ℕ, 1426 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1426) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1427 (hp1 : Odd 1427) (hp2 : Squarefree 1427) (hp3 : (∀ first second : ℕ, 1427 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1427) x y z w :=
  by exact ⟨2, 22, 54, 48, ⟨434, by decide⟩, by decide⟩
private theorem exists_1428 (hp1 : Odd 1428) (hp2 : Squarefree 1428) (hp3 : (∀ first second : ℕ, 1428 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1428) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1429 (hp1 : Odd 1429) (hp2 : Squarefree 1429) (hp3 : (∀ first second : ℕ, 1429 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1429) x y z w :=
  by exact ⟨5, 67, 29, 19, ⟨331, by decide⟩, by decide⟩
private theorem exists_1430 (hp1 : Odd 1430) (hp2 : Squarefree 1430) (hp3 : (∀ first second : ℕ, 1430 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1430) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1431 (hp1 : Odd 1431) (hp2 : Squarefree 1431) (hp3 : (∀ first second : ℕ, 1431 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1431) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1432 (hp1 : Odd 1432) (hp2 : Squarefree 1432) (hp3 : (∀ first second : ℕ, 1432 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1432) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1433 (hp1 : Odd 1433) (hp2 : Squarefree 1433) (hp3 : (∀ first second : ℕ, 1433 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1433) x y z w :=
  by exact ⟨3, 43, 57, 25, ⟨371, by decide⟩, by decide⟩
private theorem exists_1434 (hp1 : Odd 1434) (hp2 : Squarefree 1434) (hp3 : (∀ first second : ℕ, 1434 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1434) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1435 (hp1 : Odd 1435) (hp2 : Squarefree 1435) (hp3 : (∀ first second : ℕ, 1435 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1435) x y z w :=
  by exact ⟨2, 74, 8, 14, ⟨314, by decide⟩, by decide⟩

private theorem block_1286_1310 (core : ℕ) (hlo : 1286 ≤ core) (hhi : core ≤ 1310) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_1286 h0 h1 h2
  · exact exists_1287 h0 h1 h2
  · exact exists_1288 h0 h1 h2
  · exact exists_1289 h0 h1 h2
  · exact exists_1290 h0 h1 h2
  · exact exists_1291 h0 h1 h2
  · exact exists_1292 h0 h1 h2
  · exact exists_1293 h0 h1 h2
  · exact exists_1294 h0 h1 h2
  · exact exists_1295 h0 h1 h2
  · exact exists_1296 h0 h1 h2
  · exact exists_1297 h0 h1 h2
  · exact exists_1298 h0 h1 h2
  · exact exists_1299 h0 h1 h2
  · exact exists_1300 h0 h1 h2
  · exact exists_1301 h0 h1 h2
  · exact exists_1302 h0 h1 h2
  · exact exists_1303 h0 h1 h2
  · exact exists_1304 h0 h1 h2
  · exact exists_1305 h0 h1 h2
  · exact exists_1306 h0 h1 h2
  · exact exists_1307 h0 h1 h2
  · exact exists_1308 h0 h1 h2
  · exact exists_1309 h0 h1 h2
  · exact exists_1310 h0 h1 h2
private theorem block_1311_1335 (core : ℕ) (hlo : 1311 ≤ core) (hhi : core ≤ 1335) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_1311 h0 h1 h2
  · exact exists_1312 h0 h1 h2
  · exact exists_1313 h0 h1 h2
  · exact exists_1314 h0 h1 h2
  · exact exists_1315 h0 h1 h2
  · exact exists_1316 h0 h1 h2
  · exact exists_1317 h0 h1 h2
  · exact exists_1318 h0 h1 h2
  · exact exists_1319 h0 h1 h2
  · exact exists_1320 h0 h1 h2
  · exact exists_1321 h0 h1 h2
  · exact exists_1322 h0 h1 h2
  · exact exists_1323 h0 h1 h2
  · exact exists_1324 h0 h1 h2
  · exact exists_1325 h0 h1 h2
  · exact exists_1326 h0 h1 h2
  · exact exists_1327 h0 h1 h2
  · exact exists_1328 h0 h1 h2
  · exact exists_1329 h0 h1 h2
  · exact exists_1330 h0 h1 h2
  · exact exists_1331 h0 h1 h2
  · exact exists_1332 h0 h1 h2
  · exact exists_1333 h0 h1 h2
  · exact exists_1334 h0 h1 h2
  · exact exists_1335 h0 h1 h2
private theorem block_1336_1360 (core : ℕ) (hlo : 1336 ≤ core) (hhi : core ≤ 1360) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_1336 h0 h1 h2
  · exact exists_1337 h0 h1 h2
  · exact exists_1338 h0 h1 h2
  · exact exists_1339 h0 h1 h2
  · exact exists_1340 h0 h1 h2
  · exact exists_1341 h0 h1 h2
  · exact exists_1342 h0 h1 h2
  · exact exists_1343 h0 h1 h2
  · exact exists_1344 h0 h1 h2
  · exact exists_1345 h0 h1 h2
  · exact exists_1346 h0 h1 h2
  · exact exists_1347 h0 h1 h2
  · exact exists_1348 h0 h1 h2
  · exact exists_1349 h0 h1 h2
  · exact exists_1350 h0 h1 h2
  · exact exists_1351 h0 h1 h2
  · exact exists_1352 h0 h1 h2
  · exact exists_1353 h0 h1 h2
  · exact exists_1354 h0 h1 h2
  · exact exists_1355 h0 h1 h2
  · exact exists_1356 h0 h1 h2
  · exact exists_1357 h0 h1 h2
  · exact exists_1358 h0 h1 h2
  · exact exists_1359 h0 h1 h2
  · exact exists_1360 h0 h1 h2
private theorem block_1361_1385 (core : ℕ) (hlo : 1361 ≤ core) (hhi : core ≤ 1385) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_1361 h0 h1 h2
  · exact exists_1362 h0 h1 h2
  · exact exists_1363 h0 h1 h2
  · exact exists_1364 h0 h1 h2
  · exact exists_1365 h0 h1 h2
  · exact exists_1366 h0 h1 h2
  · exact exists_1367 h0 h1 h2
  · exact exists_1368 h0 h1 h2
  · exact exists_1369 h0 h1 h2
  · exact exists_1370 h0 h1 h2
  · exact exists_1371 h0 h1 h2
  · exact exists_1372 h0 h1 h2
  · exact exists_1373 h0 h1 h2
  · exact exists_1374 h0 h1 h2
  · exact exists_1375 h0 h1 h2
  · exact exists_1376 h0 h1 h2
  · exact exists_1377 h0 h1 h2
  · exact exists_1378 h0 h1 h2
  · exact exists_1379 h0 h1 h2
  · exact exists_1380 h0 h1 h2
  · exact exists_1381 h0 h1 h2
  · exact exists_1382 h0 h1 h2
  · exact exists_1383 h0 h1 h2
  · exact exists_1384 h0 h1 h2
  · exact exists_1385 h0 h1 h2
private theorem block_1386_1410 (core : ℕ) (hlo : 1386 ≤ core) (hhi : core ≤ 1410) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_1386 h0 h1 h2
  · exact exists_1387 h0 h1 h2
  · exact exists_1388 h0 h1 h2
  · exact exists_1389 h0 h1 h2
  · exact exists_1390 h0 h1 h2
  · exact exists_1391 h0 h1 h2
  · exact exists_1392 h0 h1 h2
  · exact exists_1393 h0 h1 h2
  · exact exists_1394 h0 h1 h2
  · exact exists_1395 h0 h1 h2
  · exact exists_1396 h0 h1 h2
  · exact exists_1397 h0 h1 h2
  · exact exists_1398 h0 h1 h2
  · exact exists_1399 h0 h1 h2
  · exact exists_1400 h0 h1 h2
  · exact exists_1401 h0 h1 h2
  · exact exists_1402 h0 h1 h2
  · exact exists_1403 h0 h1 h2
  · exact exists_1404 h0 h1 h2
  · exact exists_1405 h0 h1 h2
  · exact exists_1406 h0 h1 h2
  · exact exists_1407 h0 h1 h2
  · exact exists_1408 h0 h1 h2
  · exact exists_1409 h0 h1 h2
  · exact exists_1410 h0 h1 h2
private theorem block_1411_1435 (core : ℕ) (hlo : 1411 ≤ core) (hhi : core ≤ 1435) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_1411 h0 h1 h2
  · exact exists_1412 h0 h1 h2
  · exact exists_1413 h0 h1 h2
  · exact exists_1414 h0 h1 h2
  · exact exists_1415 h0 h1 h2
  · exact exists_1416 h0 h1 h2
  · exact exists_1417 h0 h1 h2
  · exact exists_1418 h0 h1 h2
  · exact exists_1419 h0 h1 h2
  · exact exists_1420 h0 h1 h2
  · exact exists_1421 h0 h1 h2
  · exact exists_1422 h0 h1 h2
  · exact exists_1423 h0 h1 h2
  · exact exists_1424 h0 h1 h2
  · exact exists_1425 h0 h1 h2
  · exact exists_1426 h0 h1 h2
  · exact exists_1427 h0 h1 h2
  · exact exists_1428 h0 h1 h2
  · exact exists_1429 h0 h1 h2
  · exact exists_1430 h0 h1 h2
  · exact exists_1431 h0 h1 h2
  · exact exists_1432 h0 h1 h2
  · exact exists_1433 h0 h1 h2
  · exact exists_1434 h0 h1 h2
  · exact exists_1435 h0 h1 h2

private theorem of_range (core : ℕ) (hlo : 1286 ≤ core) (hN : core ≤ 1435) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  rcases Nat.lt_or_ge core 1311 with h1311 | h1311
  · exact block_1286_1310 core hlo (Nat.lt_succ_iff.mp h1311) h0 h1 h2
  rcases Nat.lt_or_ge core 1336 with h1336 | h1336
  · exact block_1311_1335 core h1311 (Nat.lt_succ_iff.mp h1336) h0 h1 h2
  rcases Nat.lt_or_ge core 1361 with h1361 | h1361
  · exact block_1336_1360 core h1336 (Nat.lt_succ_iff.mp h1361) h0 h1 h2
  rcases Nat.lt_or_ge core 1386 with h1386 | h1386
  · exact block_1361_1385 core h1361 (Nat.lt_succ_iff.mp h1386) h0 h1 h2
  rcases Nat.lt_or_ge core 1411 with h1411 | h1411
  · exact block_1386_1410 core h1386 (Nat.lt_succ_iff.mp h1411) h0 h1 h2
  exact block_1411_1435 core h1411 hN h0 h1 h2

def H1 : Prop := ∀ core : ℕ, 1285 < core → core ≤ 1435 → Odd core → Squarefree core → (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4) → ∃ x y z w : ℕ, P (4 * core) x y z w

def H2 : Prop := ∀ core : ℕ, 1435 < core → Odd core → Squarefree core → (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4) → ∃ x y z w : ℕ, P (4 * core) x y z w

theorem H1_holds : H1 := by
  intro core hlo hhi h0 h1 h2
  have hl : 1286 ≤ core := by omega
  exact of_range core hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 core hlo a0 a1 a2
  by_cases hle : core ≤ 1435
  · exact h1 core hlo hle a0 a1 a2
  · exact h2 core (by omega) a0 a1 a2

end OMA.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
