import OMAReductions.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a219842.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1371 (cases in [1222, 1371]). -/

namespace OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1222 (hup : 1222 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1222 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1216, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 (hup : 1223 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1223 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1220, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 (hup : 1224 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1224 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 (hup : 1225 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1225 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1222, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 (hup : 1226 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1226 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 (hup : 1227 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1227 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 (hup : 1228 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1228 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1225, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 (hup : 1229 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1229 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1227, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 (hup : 1230 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1230 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 (hup : 1231 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1231 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1228, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 (hup : 1232 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1232 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1226, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 (hup : 1233 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1233 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 (hup : 1234 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1234 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 (hup : 1235 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1235 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 (hup : 1236 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1236 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1234, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 (hup : 1237 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1237 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1236, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 (hup : 1238 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1238 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1235, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 (hup : 1239 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1239 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1238, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 (hup : 1240 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1240 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 1231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 (hup : 1241 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1241 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1239, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 (hup : 1242 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1242 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 1235, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 (hup : 1243 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1243 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨13, 1230, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 (hup : 1244 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1244 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1242, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 (hup : 1245 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1245 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1243, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 (hup : 1246 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1246 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1243, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 (hup : 1247 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1247 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1242, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 (hup : 1248 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1248 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 1240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 (hup : 1249 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1249 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1246, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 (hup : 1250 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1250 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1248, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 (hup : 1251 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1251 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1248, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 (hup : 1252 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1252 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 (hup : 1253 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1253 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨14, 1239, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 (hup : 1254 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1254 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1252, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 (hup : 1255 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1255 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 (hup : 1256 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1256 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 (hup : 1257 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1257 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1255, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 (hup : 1258 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1258 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 1249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 (hup : 1259 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1259 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1256, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 (hup : 1260 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1260 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨11, 1249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 (hup : 1261 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1261 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1260, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 (hup : 1262 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1262 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1256, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 (hup : 1263 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1263 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1260, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 (hup : 1264 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1264 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 1257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 (hup : 1265 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1265 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1262, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 (hup : 1266 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1266 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1265, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 (hup : 1267 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1267 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨15, 1252, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 (hup : 1268 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1268 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1265, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 (hup : 1269 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1269 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1264, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 (hup : 1270 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1270 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1269, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 (hup : 1271 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1271 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1269, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 (hup : 1272 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1272 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 (hup : 1273 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1273 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 (hup : 1274 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1274 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1268, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 (hup : 1275 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1275 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1274, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 (hup : 1276 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1276 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1275, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 (hup : 1277 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1277 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1275, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 (hup : 1278 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1278 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1274, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 (hup : 1279 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1279 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1278, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 (hup : 1280 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1280 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1278, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 (hup : 1281 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1281 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1278, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 (hup : 1282 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1282 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1276, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 (hup : 1283 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1283 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1280, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 (hup : 1284 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1284 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1281, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 (hup : 1285 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1285 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1279, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 (hup : 1286 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1286 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 (hup : 1287 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1287 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1282, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 (hup : 1288 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1288 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1284, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 (hup : 1289 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1289 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1286, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 (hup : 1290 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1290 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1289, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 (hup : 1291 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1291 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 1284, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 (hup : 1292 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1292 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨11, 1281, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 (hup : 1293 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1293 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1290, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 (hup : 1294 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1294 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1290, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 (hup : 1295 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1295 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1292, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 (hup : 1296 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1296 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1295, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 (hup : 1297 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1297 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1296, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 (hup : 1298 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1298 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 1290, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 (hup : 1299 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1299 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1297, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 (hup : 1300 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1300 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1296, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 (hup : 1301 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1301 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1299, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 (hup : 1302 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1302 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 1295, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 (hup : 1303 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1303 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 1294, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 (hup : 1304 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1304 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1302, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 (hup : 1305 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1305 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1304, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 (hup : 1306 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1306 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1300, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 (hup : 1307 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1307 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨11, 1296, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 (hup : 1308 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1308 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1304, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 (hup : 1309 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1309 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1308, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 (hup : 1310 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1310 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1308, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 (hup : 1311 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1311 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1310, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 (hup : 1312 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1312 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨10, 1302, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 (hup : 1313 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1313 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 1304, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 (hup : 1314 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1314 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 (hup : 1315 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1315 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1312, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 (hup : 1316 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1316 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 (hup : 1317 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1317 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1316, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 (hup : 1318 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1318 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1314, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 (hup : 1319 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1319 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 1310, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 (hup : 1320 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1320 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1318, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 (hup : 1321 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1321 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 1314, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1322 (hup : 1322 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1322 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1320, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 (hup : 1323 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1323 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨10, 1313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1324 (hup : 1324 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1324 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1323, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 (hup : 1325 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1325 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1322, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1326 (hup : 1326 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1326 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1324, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1327 (hup : 1327 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1327 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 1320, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 (hup : 1328 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1328 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1325, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 (hup : 1329 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1329 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1328, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1330 (hup : 1330 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1330 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1329, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 (hup : 1331 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1331 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1325, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1332 (hup : 1332 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1332 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1331, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 (hup : 1333 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1333 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 1324, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1334 (hup : 1334 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1334 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1329, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1335 (hup : 1335 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1335 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1333, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1336 (hup : 1336 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1336 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1335, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 (hup : 1337 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1337 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1331, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1338 (hup : 1338 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1338 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1335, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 (hup : 1339 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1339 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1338, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1340 (hup : 1340 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1340 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 1332, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 (hup : 1341 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1341 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 1332, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1342 (hup : 1342 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1342 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1341, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1343 (hup : 1343 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1343 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1338, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 (hup : 1344 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1344 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1343, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 (hup : 1345 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1345 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1344, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1346 (hup : 1346 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1346 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1343, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 (hup : 1347 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1347 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1346, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1348 (hup : 1348 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1348 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1344, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 (hup : 1349 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1349 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1344, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1350 (hup : 1350 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1350 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1349, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1351 (hup : 1351 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1351 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1348, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 (hup : 1352 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1352 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨15, 1337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1353 (hup : 1353 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1353 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1350, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 (hup : 1354 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1354 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1355 (hup : 1355 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1355 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 (hup : 1356 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1356 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1355, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1357 (hup : 1357 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1357 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1356, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 (hup : 1358 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1358 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 1350, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1359 (hup : 1359 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1359 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 1351, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1360 (hup : 1360 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1360 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1359, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1361 (hup : 1361 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1361 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1359, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 (hup : 1362 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1362 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1360, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1363 (hup : 1363 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1363 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1360, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1364 (hup : 1364 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1364 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1362, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1365 (hup : 1365 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1365 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1364, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 (hup : 1366 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1366 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1365, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1367 (hup : 1367 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1367 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 (hup : 1368 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1368 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1365, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1369 (hup : 1369 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1369 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 1362, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1370 (hup : 1370 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1370 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1364, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1371 (hup : 1371 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1371 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1370, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1222_1246 (n : ℕ) (hlo : 1222 ≤ n) (hhi : n ≤ 1246) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_1222 h0
  · exact exists_1223 h0
  · exact exists_1224 h0
  · exact exists_1225 h0
  · exact exists_1226 h0
  · exact exists_1227 h0
  · exact exists_1228 h0
  · exact exists_1229 h0
  · exact exists_1230 h0
  · exact exists_1231 h0
  · exact exists_1232 h0
  · exact exists_1233 h0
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
private theorem block_1247_1271 (n : ℕ) (hlo : 1247 ≤ n) (hhi : n ≤ 1271) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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
private theorem block_1272_1296 (n : ℕ) (hlo : 1272 ≤ n) (hhi : n ≤ 1296) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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
private theorem block_1297_1321 (n : ℕ) (hlo : 1297 ≤ n) (hhi : n ≤ 1321) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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
private theorem block_1322_1346 (n : ℕ) (hlo : 1322 ≤ n) (hhi : n ≤ 1346) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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
private theorem block_1347_1371 (n : ℕ) (hlo : 1347 ≤ n) (hhi : n ≤ 1371) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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

private theorem of_range (n : ℕ) (hlo : 1222 ≤ n) (hN : n ≤ 1371) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  rcases Nat.lt_or_ge n 1247 with h1247 | h1247
  · exact block_1222_1246 n hlo (Nat.lt_succ_iff.mp h1247) h0
  rcases Nat.lt_or_ge n 1272 with h1272 | h1272
  · exact block_1247_1271 n h1247 (Nat.lt_succ_iff.mp h1272) h0
  rcases Nat.lt_or_ge n 1297 with h1297 | h1297
  · exact block_1272_1296 n h1272 (Nat.lt_succ_iff.mp h1297) h0
  rcases Nat.lt_or_ge n 1322 with h1322 | h1322
  · exact block_1297_1321 n h1297 (Nat.lt_succ_iff.mp h1322) h0
  rcases Nat.lt_or_ge n 1347 with h1347 | h1347
  · exact block_1322_1346 n h1322 (Nat.lt_succ_iff.mp h1347) h0
  exact block_1347_1371 n h1347 hN h0

def H1 : Prop := ∀ n : ℕ, 1221 < n → n ≤ 1371 → n ≤ 100000000 → ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

def H2 : Prop := ∀ n : ℕ, 1371 < n → n ≤ 100000000 → ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1222 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1371
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
