import OMAReductions.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a343974.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1400 (cases in [1251, 1400]). -/

namespace OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1251 (hnp : ¬ (6 * 1251 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1251 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 (hnp : ¬ (6 * 1252 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1252 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1252, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 (hnp : ¬ (6 * 1253 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1253 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1253, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 (hnp : ¬ (6 * 1254 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1254 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1254, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 (hnp : ¬ (6 * 1255 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1255 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1256 (hnp : ¬ (6 * 1256 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1256 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1256, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 (hnp : ¬ (6 * 1257 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1257 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1258 (hnp : ¬ (6 * 1258 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1258 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 (hnp : ¬ (6 * 1259 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1259 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1260 (hnp : ¬ (6 * 1260 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1260 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 (hnp : ¬ (6 * 1261 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1261 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1262 (hnp : ¬ (6 * 1262 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1262 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1262, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 (hnp : ¬ (6 * 1263 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1263 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1263, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 (hnp : ¬ (6 * 1264 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1264 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1265 (hnp : ¬ (6 * 1265 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1265 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1264, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 (hnp : ¬ (6 * 1266 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1266 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1267 (hnp : ¬ (6 * 1267 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1267 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1267, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 (hnp : ¬ (6 * 1268 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1268 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1267, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 (hnp : ¬ (6 * 1269 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1269 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1270 (hnp : ¬ (6 * 1270 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1270 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 1264, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 (hnp : ¬ (6 * 1271 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1271 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1267, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 (hnp : ¬ (6 * 1272 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1272 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1273 (hnp : ¬ (6 * 1273 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1273 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1273, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 (hnp : ¬ (6 * 1274 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1274 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1274, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 (hnp : ¬ (6 * 1275 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1275 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1274, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 (hnp : ¬ (6 * 1276 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1276 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1274, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 (hnp : ¬ (6 * 1277 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1277 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1278 (hnp : ¬ (6 * 1278 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1278 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1278, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 (hnp : ¬ (6 * 1279 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1279 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1280 (hnp : ¬ (6 * 1280 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1280 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1281 (hnp : ¬ (6 * 1281 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1281 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1281, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 (hnp : ¬ (6 * 1282 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1282 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1283 (hnp : ¬ (6 * 1283 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1283 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 (hnp : ¬ (6 * 1284 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1284 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 (hnp : ¬ (6 * 1285 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1285 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1286 (hnp : ¬ (6 * 1286 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1286 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1287 (hnp : ¬ (6 * 1287 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1287 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1287, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 (hnp : ¬ (6 * 1288 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1288 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1287, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 (hnp : ¬ (6 * 1289 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1289 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1290 (hnp : ¬ (6 * 1290 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1290 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 1281, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 (hnp : ¬ (6 * 1291 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1291 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1292 (hnp : ¬ (6 * 1292 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1292 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1293 (hnp : ¬ (6 * 1293 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1293 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1292, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 (hnp : ¬ (6 * 1294 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1294 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1292, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 (hnp : ¬ (6 * 1295 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1295 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨17, 1278, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 (hnp : ¬ (6 * 1296 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1296 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1292, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 (hnp : ¬ (6 * 1297 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1297 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1298 (hnp : ¬ (6 * 1298 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1298 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1298, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 (hnp : ¬ (6 * 1299 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1299 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1298, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 (hnp : ¬ (6 * 1300 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1300 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1298, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 (hnp : ¬ (6 * 1301 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1301 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 1292, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 (hnp : ¬ (6 * 1302 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1302 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1302, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 (hnp : ¬ (6 * 1303 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1303 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1303, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 (hnp : ¬ (6 * 1304 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1304 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1304, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 (hnp : ¬ (6 * 1305 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1305 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1304, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 (hnp : ¬ (6 * 1306 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1306 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1306, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 (hnp : ¬ (6 * 1307 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1307 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1306, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 (hnp : ¬ (6 * 1308 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1308 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1308, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 (hnp : ¬ (6 * 1309 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1309 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1308, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 (hnp : ¬ (6 * 1310 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1310 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1311 (hnp : ¬ (6 * 1311 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1311 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1312 (hnp : ¬ (6 * 1312 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1312 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1313 (hnp : ¬ (6 * 1313 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1313 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 (hnp : ¬ (6 * 1314 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1314 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 (hnp : ¬ (6 * 1315 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1315 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 (hnp : ¬ (6 * 1316 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1316 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1316, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 (hnp : ¬ (6 * 1317 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1317 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 (hnp : ¬ (6 * 1318 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1318 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 (hnp : ¬ (6 * 1319 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1319 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 (hnp : ¬ (6 * 1320 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1320 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1321 (hnp : ¬ (6 * 1321 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1321 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1322 (hnp : ¬ (6 * 1322 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1322 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1322, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 (hnp : ¬ (6 * 1323 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1323 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1322, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1324 (hnp : ¬ (6 * 1324 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1324 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1325 (hnp : ¬ (6 * 1325 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1325 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1324, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1326 (hnp : ¬ (6 * 1326 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1326 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1327 (hnp : ¬ (6 * 1327 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1327 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 1316, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 (hnp : ¬ (6 * 1328 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1328 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1324, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 (hnp : ¬ (6 * 1329 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1329 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨16, 1313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1330 (hnp : ¬ (6 * 1330 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1330 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 1324, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 (hnp : ¬ (6 * 1331 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1331 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1332 (hnp : ¬ (6 * 1332 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1332 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨16, 1316, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 (hnp : ¬ (6 * 1333 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1333 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 1324, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1334 (hnp : ¬ (6 * 1334 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1334 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1335 (hnp : ¬ (6 * 1335 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1335 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1336 (hnp : ¬ (6 * 1336 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1336 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1334, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 (hnp : ¬ (6 * 1337 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1337 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨24, 1313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1338 (hnp : ¬ (6 * 1338 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1338 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1334, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 (hnp : ¬ (6 * 1339 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1339 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1339, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1340 (hnp : ¬ (6 * 1340 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1340 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1339, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 (hnp : ¬ (6 * 1341 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1341 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1342 (hnp : ¬ (6 * 1342 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1342 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1343 (hnp : ¬ (6 * 1343 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1343 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1339, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 (hnp : ¬ (6 * 1344 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1344 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1344, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 (hnp : ¬ (6 * 1345 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1345 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1344, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1346 (hnp : ¬ (6 * 1346 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1346 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1346, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 (hnp : ¬ (6 * 1347 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1347 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1348 (hnp : ¬ (6 * 1348 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1348 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1348, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 (hnp : ¬ (6 * 1349 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1349 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1350 (hnp : ¬ (6 * 1350 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1350 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1348, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1351 (hnp : ¬ (6 * 1351 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1351 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1351, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 (hnp : ¬ (6 * 1352 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1352 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1352, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1353 (hnp : ¬ (6 * 1353 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1353 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 (hnp : ¬ (6 * 1354 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1354 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1355 (hnp : ¬ (6 * 1355 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1355 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 (hnp : ¬ (6 * 1356 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1356 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1352, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1357 (hnp : ¬ (6 * 1357 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1357 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1357, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 (hnp : ¬ (6 * 1358 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1358 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1357, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1359 (hnp : ¬ (6 * 1359 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1359 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1360 (hnp : ¬ (6 * 1360 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1360 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1361 (hnp : ¬ (6 * 1361 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1361 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 (hnp : ¬ (6 * 1362 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1362 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1363 (hnp : ¬ (6 * 1363 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1363 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1364 (hnp : ¬ (6 * 1364 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1364 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1365 (hnp : ¬ (6 * 1365 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1365 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 (hnp : ¬ (6 * 1366 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1366 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 1357, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1367 (hnp : ¬ (6 * 1367 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1367 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1368 (hnp : ¬ (6 * 1368 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1368 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 1357, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1369 (hnp : ¬ (6 * 1369 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1369 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1370 (hnp : ¬ (6 * 1370 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1370 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1369, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1371 (hnp : ¬ (6 * 1371 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1371 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1372 (hnp : ¬ (6 * 1372 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1372 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1372, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1373 (hnp : ¬ (6 * 1373 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1373 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 (hnp : ¬ (6 * 1374 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1374 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1375 (hnp : ¬ (6 * 1375 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1375 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1376 (hnp : ¬ (6 * 1376 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1376 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1377 (hnp : ¬ (6 * 1377 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1377 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1378 (hnp : ¬ (6 * 1378 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1378 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1378, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1379 (hnp : ¬ (6 * 1379 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1379 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1378, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1380 (hnp : ¬ (6 * 1380 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1380 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1381 (hnp : ¬ (6 * 1381 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1381 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1382 (hnp : ¬ (6 * 1382 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1382 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1382, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1383 (hnp : ¬ (6 * 1383 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1383 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1382, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1384 (hnp : ¬ (6 * 1384 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1384 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1385 (hnp : ¬ (6 * 1385 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1385 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1386 (hnp : ¬ (6 * 1386 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1386 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1382, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1387 (hnp : ¬ (6 * 1387 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1387 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1388 (hnp : ¬ (6 * 1388 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1388 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 1382, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1389 (hnp : ¬ (6 * 1389 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1389 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 1378, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 (hnp : ¬ (6 * 1390 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1390 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 1381, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1391 (hnp : ¬ (6 * 1391 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1391 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1392 (hnp : ¬ (6 * 1392 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1392 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 1381, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1393 (hnp : ¬ (6 * 1393 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1393 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1393, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 (hnp : ¬ (6 * 1394 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1394 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1394, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1395 (hnp : ¬ (6 * 1395 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1395 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1396 (hnp : ¬ (6 * 1396 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1396 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1394, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1397 (hnp : ¬ (6 * 1397 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1397 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1398 (hnp : ¬ (6 * 1398 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1398 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1399 (hnp : ¬ (6 * 1399 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1399 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 (hnp : ¬ (6 * 1400 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1400 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 1394, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1251_1275 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_1251 h0
  · exact exists_1252 h0
  · exact exists_1253 h0
  · exact exists_1254 h0
  · exact exists_1255 h0
  · exact exists_1256 h0
  · exact exists_1257 h0
  · exact exists_1258 h0
  · exact exists_1259 h0
  · exact exists_1260 h0
  · exact exists_1261 h0
  · exact exists_1262 h0
  · exact exists_1263 h0
  · exact exists_1264 h0
  · exact exists_1265 h0
  · exact exists_1266 h0
  · exact exists_1267 h0
  · exact exists_1268 h0
  · exact exists_1269 h0
  · exact exists_1270 h0
  · exact exists_1271 h0
  · exact exists_1272 h0
  · exact exists_1273 h0
  · exact exists_1274 h0
  · exact exists_1275 h0
private theorem block_1276_1300 (n : ℕ) (hlo : 1276 ≤ n) (hhi : n ≤ 1300) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_1276 h0
  · exact exists_1277 h0
  · exact exists_1278 h0
  · exact exists_1279 h0
  · exact exists_1280 h0
  · exact exists_1281 h0
  · exact exists_1282 h0
  · exact exists_1283 h0
  · exact exists_1284 h0
  · exact exists_1285 h0
  · exact exists_1286 h0
  · exact exists_1287 h0
  · exact exists_1288 h0
  · exact exists_1289 h0
  · exact exists_1290 h0
  · exact exists_1291 h0
  · exact exists_1292 h0
  · exact exists_1293 h0
  · exact exists_1294 h0
  · exact exists_1295 h0
  · exact exists_1296 h0
  · exact exists_1297 h0
  · exact exists_1298 h0
  · exact exists_1299 h0
  · exact exists_1300 h0
private theorem block_1301_1325 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_1301 h0
  · exact exists_1302 h0
  · exact exists_1303 h0
  · exact exists_1304 h0
  · exact exists_1305 h0
  · exact exists_1306 h0
  · exact exists_1307 h0
  · exact exists_1308 h0
  · exact exists_1309 h0
  · exact exists_1310 h0
  · exact exists_1311 h0
  · exact exists_1312 h0
  · exact exists_1313 h0
  · exact exists_1314 h0
  · exact exists_1315 h0
  · exact exists_1316 h0
  · exact exists_1317 h0
  · exact exists_1318 h0
  · exact exists_1319 h0
  · exact exists_1320 h0
  · exact exists_1321 h0
  · exact exists_1322 h0
  · exact exists_1323 h0
  · exact exists_1324 h0
  · exact exists_1325 h0
private theorem block_1326_1350 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_1326 h0
  · exact exists_1327 h0
  · exact exists_1328 h0
  · exact exists_1329 h0
  · exact exists_1330 h0
  · exact exists_1331 h0
  · exact exists_1332 h0
  · exact exists_1333 h0
  · exact exists_1334 h0
  · exact exists_1335 h0
  · exact exists_1336 h0
  · exact exists_1337 h0
  · exact exists_1338 h0
  · exact exists_1339 h0
  · exact exists_1340 h0
  · exact exists_1341 h0
  · exact exists_1342 h0
  · exact exists_1343 h0
  · exact exists_1344 h0
  · exact exists_1345 h0
  · exact exists_1346 h0
  · exact exists_1347 h0
  · exact exists_1348 h0
  · exact exists_1349 h0
  · exact exists_1350 h0
private theorem block_1351_1375 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1375) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_1351 h0
  · exact exists_1352 h0
  · exact exists_1353 h0
  · exact exists_1354 h0
  · exact exists_1355 h0
  · exact exists_1356 h0
  · exact exists_1357 h0
  · exact exists_1358 h0
  · exact exists_1359 h0
  · exact exists_1360 h0
  · exact exists_1361 h0
  · exact exists_1362 h0
  · exact exists_1363 h0
  · exact exists_1364 h0
  · exact exists_1365 h0
  · exact exists_1366 h0
  · exact exists_1367 h0
  · exact exists_1368 h0
  · exact exists_1369 h0
  · exact exists_1370 h0
  · exact exists_1371 h0
  · exact exists_1372 h0
  · exact exists_1373 h0
  · exact exists_1374 h0
  · exact exists_1375 h0
private theorem block_1376_1400 (n : ℕ) (hlo : 1376 ≤ n) (hhi : n ≤ 1400) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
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
  · exact exists_1397 h0
  · exact exists_1398 h0
  · exact exists_1399 h0
  · exact exists_1400 h0

private theorem of_range (n : ℕ) (hlo : 1251 ≤ n) (hN : n ≤ 1400) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  rcases Nat.lt_or_ge n 1276 with h1276 | h1276
  · exact block_1251_1275 n hlo (Nat.lt_succ_iff.mp h1276) h0
  rcases Nat.lt_or_ge n 1301 with h1301 | h1301
  · exact block_1276_1300 n h1276 (Nat.lt_succ_iff.mp h1301) h0
  rcases Nat.lt_or_ge n 1326 with h1326 | h1326
  · exact block_1301_1325 n h1301 (Nat.lt_succ_iff.mp h1326) h0
  rcases Nat.lt_or_ge n 1351 with h1351 | h1351
  · exact block_1326_1350 n h1326 (Nat.lt_succ_iff.mp h1351) h0
  rcases Nat.lt_or_ge n 1376 with h1376 | h1376
  · exact block_1351_1375 n h1351 (Nat.lt_succ_iff.mp h1376) h0
  exact block_1376_1400 n h1376 hN h0

def H1 : Prop := ∀ n : ℕ, 1250 < n → n ≤ 1400 → ¬ (6 * n + 7).Prime → ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime

def H2 : Prop := ∀ n : ℕ, 1400 < n → ¬ (6 * n + 7).Prime → ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1251 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1400
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
