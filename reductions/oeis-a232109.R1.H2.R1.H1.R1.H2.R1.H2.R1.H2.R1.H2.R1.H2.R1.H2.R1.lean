import OMAReductions.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a232109.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 1383 (cases in [1234, 1383]). -/

namespace OMA.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1234 (hnp : ¬ (3 * 1234 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1234 ∧ (6 * k + 5).Prime ∧ (3 * 1234 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 (hnp : ¬ (3 * 1235 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1235 ∧ (6 * k + 5).Prime ∧ (3 * 1235 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 (hnp : ¬ (3 * 1236 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1236 ∧ (6 * k + 5).Prime ∧ (3 * 1236 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1237 (hnp : ¬ (3 * 1237 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1237 ∧ (6 * k + 5).Prime ∧ (3 * 1237 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 (hnp : ¬ (3 * 1238 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1238 ∧ (6 * k + 5).Prime ∧ (3 * 1238 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 (hnp : ¬ (3 * 1239 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1239 ∧ (6 * k + 5).Prime ∧ (3 * 1239 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 (hnp : ¬ (3 * 1240 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1240 ∧ (6 * k + 5).Prime ∧ (3 * 1240 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 (hnp : ¬ (3 * 1241 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1241 ∧ (6 * k + 5).Prime ∧ (3 * 1241 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 (hnp : ¬ (3 * 1242 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1242 ∧ (6 * k + 5).Prime ∧ (3 * 1242 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1243 (hnp : ¬ (3 * 1243 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1243 ∧ (6 * k + 5).Prime ∧ (3 * 1243 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 (hnp : ¬ (3 * 1244 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1244 ∧ (6 * k + 5).Prime ∧ (3 * 1244 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1245 (hnp : ¬ (3 * 1245 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1245 ∧ (6 * k + 5).Prime ∧ (3 * 1245 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 (hnp : ¬ (3 * 1246 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1246 ∧ (6 * k + 5).Prime ∧ (3 * 1246 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1247 (hnp : ¬ (3 * 1247 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1247 ∧ (6 * k + 5).Prime ∧ (3 * 1247 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 (hnp : ¬ (3 * 1248 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1248 ∧ (6 * k + 5).Prime ∧ (3 * 1248 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 (hnp : ¬ (3 * 1249 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1249 ∧ (6 * k + 5).Prime ∧ (3 * 1249 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 (hnp : ¬ (3 * 1250 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1250 ∧ (6 * k + 5).Prime ∧ (3 * 1250 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 (hnp : ¬ (3 * 1251 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1251 ∧ (6 * k + 5).Prime ∧ (3 * 1251 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 (hnp : ¬ (3 * 1252 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1252 ∧ (6 * k + 5).Prime ∧ (3 * 1252 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 (hnp : ¬ (3 * 1253 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1253 ∧ (6 * k + 5).Prime ∧ (3 * 1253 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 (hnp : ¬ (3 * 1254 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1254 ∧ (6 * k + 5).Prime ∧ (3 * 1254 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 (hnp : ¬ (3 * 1255 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1255 ∧ (6 * k + 5).Prime ∧ (3 * 1255 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 (hnp : ¬ (3 * 1256 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1256 ∧ (6 * k + 5).Prime ∧ (3 * 1256 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1257 (hnp : ¬ (3 * 1257 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1257 ∧ (6 * k + 5).Prime ∧ (3 * 1257 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 (hnp : ¬ (3 * 1258 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1258 ∧ (6 * k + 5).Prime ∧ (3 * 1258 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 (hnp : ¬ (3 * 1259 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1259 ∧ (6 * k + 5).Prime ∧ (3 * 1259 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 (hnp : ¬ (3 * 1260 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1260 ∧ (6 * k + 5).Prime ∧ (3 * 1260 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 (hnp : ¬ (3 * 1261 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1261 ∧ (6 * k + 5).Prime ∧ (3 * 1261 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 (hnp : ¬ (3 * 1262 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1262 ∧ (6 * k + 5).Prime ∧ (3 * 1262 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 (hnp : ¬ (3 * 1263 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1263 ∧ (6 * k + 5).Prime ∧ (3 * 1263 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 (hnp : ¬ (3 * 1264 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1264 ∧ (6 * k + 5).Prime ∧ (3 * 1264 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1265 (hnp : ¬ (3 * 1265 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1265 ∧ (6 * k + 5).Prime ∧ (3 * 1265 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 (hnp : ¬ (3 * 1266 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1266 ∧ (6 * k + 5).Prime ∧ (3 * 1266 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 (hnp : ¬ (3 * 1267 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1267 ∧ (6 * k + 5).Prime ∧ (3 * 1267 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 (hnp : ¬ (3 * 1268 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1268 ∧ (6 * k + 5).Prime ∧ (3 * 1268 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 (hnp : ¬ (3 * 1269 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1269 ∧ (6 * k + 5).Prime ∧ (3 * 1269 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 (hnp : ¬ (3 * 1270 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1270 ∧ (6 * k + 5).Prime ∧ (3 * 1270 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 (hnp : ¬ (3 * 1271 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1271 ∧ (6 * k + 5).Prime ∧ (3 * 1271 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 (hnp : ¬ (3 * 1272 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1272 ∧ (6 * k + 5).Prime ∧ (3 * 1272 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 (hnp : ¬ (3 * 1273 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1273 ∧ (6 * k + 5).Prime ∧ (3 * 1273 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 (hnp : ¬ (3 * 1274 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1274 ∧ (6 * k + 5).Prime ∧ (3 * 1274 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1275 (hnp : ¬ (3 * 1275 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1275 ∧ (6 * k + 5).Prime ∧ (3 * 1275 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 (hnp : ¬ (3 * 1276 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1276 ∧ (6 * k + 5).Prime ∧ (3 * 1276 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 (hnp : ¬ (3 * 1277 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1277 ∧ (6 * k + 5).Prime ∧ (3 * 1277 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 (hnp : ¬ (3 * 1278 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1278 ∧ (6 * k + 5).Prime ∧ (3 * 1278 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 (hnp : ¬ (3 * 1279 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1279 ∧ (6 * k + 5).Prime ∧ (3 * 1279 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 (hnp : ¬ (3 * 1280 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1280 ∧ (6 * k + 5).Prime ∧ (3 * 1280 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 (hnp : ¬ (3 * 1281 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1281 ∧ (6 * k + 5).Prime ∧ (3 * 1281 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 (hnp : ¬ (3 * 1282 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1282 ∧ (6 * k + 5).Prime ∧ (3 * 1282 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1283 (hnp : ¬ (3 * 1283 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1283 ∧ (6 * k + 5).Prime ∧ (3 * 1283 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 (hnp : ¬ (3 * 1284 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1284 ∧ (6 * k + 5).Prime ∧ (3 * 1284 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1285 (hnp : ¬ (3 * 1285 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1285 ∧ (6 * k + 5).Prime ∧ (3 * 1285 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 (hnp : ¬ (3 * 1286 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1286 ∧ (6 * k + 5).Prime ∧ (3 * 1286 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 (hnp : ¬ (3 * 1287 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1287 ∧ (6 * k + 5).Prime ∧ (3 * 1287 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 (hnp : ¬ (3 * 1288 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1288 ∧ (6 * k + 5).Prime ∧ (3 * 1288 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 (hnp : ¬ (3 * 1289 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1289 ∧ (6 * k + 5).Prime ∧ (3 * 1289 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 (hnp : ¬ (3 * 1290 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1290 ∧ (6 * k + 5).Prime ∧ (3 * 1290 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 (hnp : ¬ (3 * 1291 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1291 ∧ (6 * k + 5).Prime ∧ (3 * 1291 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 (hnp : ¬ (3 * 1292 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1292 ∧ (6 * k + 5).Prime ∧ (3 * 1292 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1293 (hnp : ¬ (3 * 1293 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1293 ∧ (6 * k + 5).Prime ∧ (3 * 1293 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 (hnp : ¬ (3 * 1294 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1294 ∧ (6 * k + 5).Prime ∧ (3 * 1294 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 (hnp : ¬ (3 * 1295 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1295 ∧ (6 * k + 5).Prime ∧ (3 * 1295 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 (hnp : ¬ (3 * 1296 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1296 ∧ (6 * k + 5).Prime ∧ (3 * 1296 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1297 (hnp : ¬ (3 * 1297 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1297 ∧ (6 * k + 5).Prime ∧ (3 * 1297 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 (hnp : ¬ (3 * 1298 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1298 ∧ (6 * k + 5).Prime ∧ (3 * 1298 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 (hnp : ¬ (3 * 1299 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1299 ∧ (6 * k + 5).Prime ∧ (3 * 1299 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 (hnp : ¬ (3 * 1300 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1300 ∧ (6 * k + 5).Prime ∧ (3 * 1300 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 (hnp : ¬ (3 * 1301 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1301 ∧ (6 * k + 5).Prime ∧ (3 * 1301 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 (hnp : ¬ (3 * 1302 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1302 ∧ (6 * k + 5).Prime ∧ (3 * 1302 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1303 (hnp : ¬ (3 * 1303 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1303 ∧ (6 * k + 5).Prime ∧ (3 * 1303 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 (hnp : ¬ (3 * 1304 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1304 ∧ (6 * k + 5).Prime ∧ (3 * 1304 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 (hnp : ¬ (3 * 1305 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1305 ∧ (6 * k + 5).Prime ∧ (3 * 1305 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 (hnp : ¬ (3 * 1306 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1306 ∧ (6 * k + 5).Prime ∧ (3 * 1306 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1307 (hnp : ¬ (3 * 1307 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1307 ∧ (6 * k + 5).Prime ∧ (3 * 1307 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 (hnp : ¬ (3 * 1308 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1308 ∧ (6 * k + 5).Prime ∧ (3 * 1308 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 (hnp : ¬ (3 * 1309 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1309 ∧ (6 * k + 5).Prime ∧ (3 * 1309 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 (hnp : ¬ (3 * 1310 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1310 ∧ (6 * k + 5).Prime ∧ (3 * 1310 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1311 (hnp : ¬ (3 * 1311 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1311 ∧ (6 * k + 5).Prime ∧ (3 * 1311 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 (hnp : ¬ (3 * 1312 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1312 ∧ (6 * k + 5).Prime ∧ (3 * 1312 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 (hnp : ¬ (3 * 1313 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1313 ∧ (6 * k + 5).Prime ∧ (3 * 1313 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 (hnp : ¬ (3 * 1314 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1314 ∧ (6 * k + 5).Prime ∧ (3 * 1314 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1315 (hnp : ¬ (3 * 1315 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1315 ∧ (6 * k + 5).Prime ∧ (3 * 1315 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 (hnp : ¬ (3 * 1316 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1316 ∧ (6 * k + 5).Prime ∧ (3 * 1316 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 (hnp : ¬ (3 * 1317 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1317 ∧ (6 * k + 5).Prime ∧ (3 * 1317 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 (hnp : ¬ (3 * 1318 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1318 ∧ (6 * k + 5).Prime ∧ (3 * 1318 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 (hnp : ¬ (3 * 1319 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1319 ∧ (6 * k + 5).Prime ∧ (3 * 1319 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 (hnp : ¬ (3 * 1320 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1320 ∧ (6 * k + 5).Prime ∧ (3 * 1320 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 (hnp : ¬ (3 * 1321 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1321 ∧ (6 * k + 5).Prime ∧ (3 * 1321 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1322 (hnp : ¬ (3 * 1322 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1322 ∧ (6 * k + 5).Prime ∧ (3 * 1322 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1323 (hnp : ¬ (3 * 1323 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1323 ∧ (6 * k + 5).Prime ∧ (3 * 1323 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1324 (hnp : ¬ (3 * 1324 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1324 ∧ (6 * k + 5).Prime ∧ (3 * 1324 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 (hnp : ¬ (3 * 1325 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1325 ∧ (6 * k + 5).Prime ∧ (3 * 1325 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1326 (hnp : ¬ (3 * 1326 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1326 ∧ (6 * k + 5).Prime ∧ (3 * 1326 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1327 (hnp : ¬ (3 * 1327 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1327 ∧ (6 * k + 5).Prime ∧ (3 * 1327 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 (hnp : ¬ (3 * 1328 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1328 ∧ (6 * k + 5).Prime ∧ (3 * 1328 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 (hnp : ¬ (3 * 1329 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1329 ∧ (6 * k + 5).Prime ∧ (3 * 1329 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1330 (hnp : ¬ (3 * 1330 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1330 ∧ (6 * k + 5).Prime ∧ (3 * 1330 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 (hnp : ¬ (3 * 1331 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1331 ∧ (6 * k + 5).Prime ∧ (3 * 1331 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1332 (hnp : ¬ (3 * 1332 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1332 ∧ (6 * k + 5).Prime ∧ (3 * 1332 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 (hnp : ¬ (3 * 1333 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1333 ∧ (6 * k + 5).Prime ∧ (3 * 1333 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1334 (hnp : ¬ (3 * 1334 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1334 ∧ (6 * k + 5).Prime ∧ (3 * 1334 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1335 (hnp : ¬ (3 * 1335 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1335 ∧ (6 * k + 5).Prime ∧ (3 * 1335 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1336 (hnp : ¬ (3 * 1336 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1336 ∧ (6 * k + 5).Prime ∧ (3 * 1336 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 (hnp : ¬ (3 * 1337 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1337 ∧ (6 * k + 5).Prime ∧ (3 * 1337 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1338 (hnp : ¬ (3 * 1338 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1338 ∧ (6 * k + 5).Prime ∧ (3 * 1338 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 (hnp : ¬ (3 * 1339 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1339 ∧ (6 * k + 5).Prime ∧ (3 * 1339 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1340 (hnp : ¬ (3 * 1340 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1340 ∧ (6 * k + 5).Prime ∧ (3 * 1340 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1341 (hnp : ¬ (3 * 1341 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1341 ∧ (6 * k + 5).Prime ∧ (3 * 1341 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1342 (hnp : ¬ (3 * 1342 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1342 ∧ (6 * k + 5).Prime ∧ (3 * 1342 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1343 (hnp : ¬ (3 * 1343 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1343 ∧ (6 * k + 5).Prime ∧ (3 * 1343 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 (hnp : ¬ (3 * 1344 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1344 ∧ (6 * k + 5).Prime ∧ (3 * 1344 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 (hnp : ¬ (3 * 1345 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1345 ∧ (6 * k + 5).Prime ∧ (3 * 1345 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1346 (hnp : ¬ (3 * 1346 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1346 ∧ (6 * k + 5).Prime ∧ (3 * 1346 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 (hnp : ¬ (3 * 1347 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1347 ∧ (6 * k + 5).Prime ∧ (3 * 1347 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1348 (hnp : ¬ (3 * 1348 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1348 ∧ (6 * k + 5).Prime ∧ (3 * 1348 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 (hnp : ¬ (3 * 1349 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1349 ∧ (6 * k + 5).Prime ∧ (3 * 1349 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1350 (hnp : ¬ (3 * 1350 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1350 ∧ (6 * k + 5).Prime ∧ (3 * 1350 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1351 (hnp : ¬ (3 * 1351 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1351 ∧ (6 * k + 5).Prime ∧ (3 * 1351 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 (hnp : ¬ (3 * 1352 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1352 ∧ (6 * k + 5).Prime ∧ (3 * 1352 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1353 (hnp : ¬ (3 * 1353 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1353 ∧ (6 * k + 5).Prime ∧ (3 * 1353 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 (hnp : ¬ (3 * 1354 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1354 ∧ (6 * k + 5).Prime ∧ (3 * 1354 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1355 (hnp : ¬ (3 * 1355 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1355 ∧ (6 * k + 5).Prime ∧ (3 * 1355 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 (hnp : ¬ (3 * 1356 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1356 ∧ (6 * k + 5).Prime ∧ (3 * 1356 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1357 (hnp : ¬ (3 * 1357 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1357 ∧ (6 * k + 5).Prime ∧ (3 * 1357 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 (hnp : ¬ (3 * 1358 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1358 ∧ (6 * k + 5).Prime ∧ (3 * 1358 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1359 (hnp : ¬ (3 * 1359 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1359 ∧ (6 * k + 5).Prime ∧ (3 * 1359 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1360 (hnp : ¬ (3 * 1360 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1360 ∧ (6 * k + 5).Prime ∧ (3 * 1360 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1361 (hnp : ¬ (3 * 1361 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1361 ∧ (6 * k + 5).Prime ∧ (3 * 1361 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 (hnp : ¬ (3 * 1362 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1362 ∧ (6 * k + 5).Prime ∧ (3 * 1362 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1363 (hnp : ¬ (3 * 1363 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1363 ∧ (6 * k + 5).Prime ∧ (3 * 1363 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1364 (hnp : ¬ (3 * 1364 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1364 ∧ (6 * k + 5).Prime ∧ (3 * 1364 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1365 (hnp : ¬ (3 * 1365 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1365 ∧ (6 * k + 5).Prime ∧ (3 * 1365 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 (hnp : ¬ (3 * 1366 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1366 ∧ (6 * k + 5).Prime ∧ (3 * 1366 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1367 (hnp : ¬ (3 * 1367 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1367 ∧ (6 * k + 5).Prime ∧ (3 * 1367 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 (hnp : ¬ (3 * 1368 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1368 ∧ (6 * k + 5).Prime ∧ (3 * 1368 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1369 (hnp : ¬ (3 * 1369 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1369 ∧ (6 * k + 5).Prime ∧ (3 * 1369 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1370 (hnp : ¬ (3 * 1370 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1370 ∧ (6 * k + 5).Prime ∧ (3 * 1370 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1371 (hnp : ¬ (3 * 1371 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1371 ∧ (6 * k + 5).Prime ∧ (3 * 1371 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1372 (hnp : ¬ (3 * 1372 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1372 ∧ (6 * k + 5).Prime ∧ (3 * 1372 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1373 (hnp : ¬ (3 * 1373 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1373 ∧ (6 * k + 5).Prime ∧ (3 * 1373 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 (hnp : ¬ (3 * 1374 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1374 ∧ (6 * k + 5).Prime ∧ (3 * 1374 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1375 (hnp : ¬ (3 * 1375 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1375 ∧ (6 * k + 5).Prime ∧ (3 * 1375 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1376 (hnp : ¬ (3 * 1376 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1376 ∧ (6 * k + 5).Prime ∧ (3 * 1376 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1377 (hnp : ¬ (3 * 1377 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1377 ∧ (6 * k + 5).Prime ∧ (3 * 1377 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1378 (hnp : ¬ (3 * 1378 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1378 ∧ (6 * k + 5).Prime ∧ (3 * 1378 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1379 (hnp : ¬ (3 * 1379 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1379 ∧ (6 * k + 5).Prime ∧ (3 * 1379 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1380 (hnp : ¬ (3 * 1380 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1380 ∧ (6 * k + 5).Prime ∧ (3 * 1380 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1381 (hnp : ¬ (3 * 1381 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1381 ∧ (6 * k + 5).Prime ∧ (3 * 1381 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 (hnp : ¬ (3 * 1382 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1382 ∧ (6 * k + 5).Prime ∧ (3 * 1382 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1383 (hnp : ¬ (3 * 1383 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1383 ∧ (6 * k + 5).Prime ∧ (3 * 1383 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1234_1258 (m : ℕ) (hlo : 1234 ≤ m) (hhi : m ≤ 1258) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
  · exact exists_1234 h0
  · exact exists_1235 h0
  · exact exists_1236 h0
  · exact exists_1237 h0
  · exact exists_1238 h0
  · exact exists_1239 h0
  · exact exists_1240 h0
  · exact exists_1241 h0
  · exact exists_1242 h0
  · exact exists_1243 h0
  · exact exists_1244 h0
  · exact exists_1245 h0
  · exact exists_1246 h0
  · exact exists_1247 h0
  · exact exists_1248 h0
  · exact exists_1249 h0
  · exact exists_1250 h0
  · exact exists_1251 h0
  · exact exists_1252 h0
  · exact exists_1253 h0
  · exact exists_1254 h0
  · exact exists_1255 h0
  · exact exists_1256 h0
  · exact exists_1257 h0
  · exact exists_1258 h0
private theorem block_1259_1283 (m : ℕ) (hlo : 1259 ≤ m) (hhi : m ≤ 1283) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
  · exact exists_1276 h0
  · exact exists_1277 h0
  · exact exists_1278 h0
  · exact exists_1279 h0
  · exact exists_1280 h0
  · exact exists_1281 h0
  · exact exists_1282 h0
  · exact exists_1283 h0
private theorem block_1284_1308 (m : ℕ) (hlo : 1284 ≤ m) (hhi : m ≤ 1308) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
  · exact exists_1301 h0
  · exact exists_1302 h0
  · exact exists_1303 h0
  · exact exists_1304 h0
  · exact exists_1305 h0
  · exact exists_1306 h0
  · exact exists_1307 h0
  · exact exists_1308 h0
private theorem block_1309_1333 (m : ℕ) (hlo : 1309 ≤ m) (hhi : m ≤ 1333) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
  · exact exists_1326 h0
  · exact exists_1327 h0
  · exact exists_1328 h0
  · exact exists_1329 h0
  · exact exists_1330 h0
  · exact exists_1331 h0
  · exact exists_1332 h0
  · exact exists_1333 h0
private theorem block_1334_1358 (m : ℕ) (hlo : 1334 ≤ m) (hhi : m ≤ 1358) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
  · exact exists_1351 h0
  · exact exists_1352 h0
  · exact exists_1353 h0
  · exact exists_1354 h0
  · exact exists_1355 h0
  · exact exists_1356 h0
  · exact exists_1357 h0
  · exact exists_1358 h0
private theorem block_1359_1383 (m : ℕ) (hlo : 1359 ≤ m) (hhi : m ≤ 1383) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
  · exact exists_1376 h0
  · exact exists_1377 h0
  · exact exists_1378 h0
  · exact exists_1379 h0
  · exact exists_1380 h0
  · exact exists_1381 h0
  · exact exists_1382 h0
  · exact exists_1383 h0

private theorem of_range (m : ℕ) (hlo : 1234 ≤ m) (hN : m ≤ 1383) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  rcases Nat.lt_or_ge m 1259 with h1259 | h1259
  · exact block_1234_1258 m hlo (Nat.lt_succ_iff.mp h1259) h0
  rcases Nat.lt_or_ge m 1284 with h1284 | h1284
  · exact block_1259_1283 m h1259 (Nat.lt_succ_iff.mp h1284) h0
  rcases Nat.lt_or_ge m 1309 with h1309 | h1309
  · exact block_1284_1308 m h1284 (Nat.lt_succ_iff.mp h1309) h0
  rcases Nat.lt_or_ge m 1334 with h1334 | h1334
  · exact block_1309_1333 m h1309 (Nat.lt_succ_iff.mp h1334) h0
  rcases Nat.lt_or_ge m 1359 with h1359 | h1359
  · exact block_1334_1358 m h1334 (Nat.lt_succ_iff.mp h1359) h0
  exact block_1359_1383 m h1359 hN h0

def H1 : Prop := ∀ m : ℕ, 1233 < m → m ≤ 1383 → ¬ (3 * m + 1).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime

def H2 : Prop := ∀ m : ℕ, 1383 < m → ¬ (3 * m + 1).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 1234 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 1383
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
