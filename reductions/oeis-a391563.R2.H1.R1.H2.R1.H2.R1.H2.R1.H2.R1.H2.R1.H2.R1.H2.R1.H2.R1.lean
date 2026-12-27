import OMAReductions.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a391563.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1370 (cases in [1221, 1370]). -/

namespace OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1221 (hc1 : Even 1221) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1221 :=
  by exact absurd hc1 (by decide)
private theorem exists_1222 (hc1 : Even 1222) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1222 :=
  by exact ⟨1217, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1223 (hc1 : Even 1223) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1223 :=
  by exact absurd hc1 (by decide)
private theorem exists_1224 (hc1 : Even 1224) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1224 :=
  by exact ⟨1217, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1225 (hc1 : Even 1225) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1225 :=
  by exact absurd hc1 (by decide)
private theorem exists_1226 (hc1 : Even 1226) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1226 :=
  by exact ⟨1223, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1227 (hc1 : Even 1227) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1227 :=
  by exact absurd hc1 (by decide)
private theorem exists_1228 (hc1 : Even 1228) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1228 :=
  by exact ⟨1223, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1229 (hc1 : Even 1229) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1229 :=
  by exact absurd hc1 (by decide)
private theorem exists_1230 (hc1 : Even 1230) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1230 :=
  by exact ⟨1223, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1231 (hc1 : Even 1231) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1231 :=
  by exact absurd hc1 (by decide)
private theorem exists_1232 (hc1 : Even 1232) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1232 :=
  by exact ⟨1229, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1233 (hc1 : Even 1233) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1233 :=
  by exact absurd hc1 (by decide)
private theorem exists_1234 (hc1 : Even 1234) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1234 :=
  by exact ⟨1231, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1235 (hc1 : Even 1235) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1235 :=
  by exact absurd hc1 (by decide)
private theorem exists_1236 (hc1 : Even 1236) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1236 :=
  by exact ⟨1231, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1237 (hc1 : Even 1237) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1237 :=
  by exact absurd hc1 (by decide)
private theorem exists_1238 (hc1 : Even 1238) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1238 :=
  by exact ⟨1231, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1239 (hc1 : Even 1239) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1239 :=
  by exact absurd hc1 (by decide)
private theorem exists_1240 (hc1 : Even 1240) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1240 :=
  by exact ⟨1237, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1241 (hc1 : Even 1241) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1241 :=
  by exact absurd hc1 (by decide)
private theorem exists_1242 (hc1 : Even 1242) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1242 :=
  by exact ⟨1237, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1243 (hc1 : Even 1243) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1243 :=
  by exact absurd hc1 (by decide)
private theorem exists_1244 (hc1 : Even 1244) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1244 :=
  by exact ⟨1237, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1245 (hc1 : Even 1245) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1245 :=
  by exact absurd hc1 (by decide)
private theorem exists_1246 (hc1 : Even 1246) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1246 :=
  by exact ⟨1151, 59, by norm_num, by norm_num, by decide⟩
private theorem exists_1247 (hc1 : Even 1247) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1247 :=
  by exact absurd hc1 (by decide)
private theorem exists_1248 (hc1 : Even 1248) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1248 :=
  by exact ⟨1237, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1249 (hc1 : Even 1249) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1249 :=
  by exact absurd hc1 (by decide)
private theorem exists_1250 (hc1 : Even 1250) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1250 :=
  by exact ⟨1237, 31, by norm_num, by norm_num, by decide⟩
private theorem exists_1251 (hc1 : Even 1251) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1251 :=
  by exact absurd hc1 (by decide)
private theorem exists_1252 (hc1 : Even 1252) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1252 :=
  by exact ⟨1249, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1253 (hc1 : Even 1253) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1253 :=
  by exact absurd hc1 (by decide)
private theorem exists_1254 (hc1 : Even 1254) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1254 :=
  by exact ⟨1249, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1255 (hc1 : Even 1255) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1255 :=
  by exact absurd hc1 (by decide)
private theorem exists_1256 (hc1 : Even 1256) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1256 :=
  by exact ⟨1249, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1257 (hc1 : Even 1257) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1257 :=
  by exact absurd hc1 (by decide)
private theorem exists_1258 (hc1 : Even 1258) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1258 :=
  by exact ⟨1187, 17, by norm_num, by norm_num, by decide⟩
private theorem exists_1259 (hc1 : Even 1259) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1259 :=
  by exact absurd hc1 (by decide)
private theorem exists_1260 (hc1 : Even 1260) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1260 :=
  by exact ⟨1249, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1261 (hc1 : Even 1261) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1261 :=
  by exact absurd hc1 (by decide)
private theorem exists_1262 (hc1 : Even 1262) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1262 :=
  by exact ⟨1259, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1263 (hc1 : Even 1263) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1263 :=
  by exact absurd hc1 (by decide)
private theorem exists_1264 (hc1 : Even 1264) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1264 :=
  by exact ⟨1259, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1265 (hc1 : Even 1265) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1265 :=
  by exact absurd hc1 (by decide)
private theorem exists_1266 (hc1 : Even 1266) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1266 :=
  by exact ⟨1259, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1267 (hc1 : Even 1267) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1267 :=
  by exact absurd hc1 (by decide)
private theorem exists_1268 (hc1 : Even 1268) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1268 :=
  by exact ⟨1237, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_1269 (hc1 : Even 1269) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1269 :=
  by exact absurd hc1 (by decide)
private theorem exists_1270 (hc1 : Even 1270) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1270 :=
  by exact ⟨1259, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1271 (hc1 : Even 1271) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1271 :=
  by exact absurd hc1 (by decide)
private theorem exists_1272 (hc1 : Even 1272) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1272 :=
  by exact ⟨1201, 17, by norm_num, by norm_num, by decide⟩
private theorem exists_1273 (hc1 : Even 1273) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1273 :=
  by exact absurd hc1 (by decide)
private theorem exists_1274 (hc1 : Even 1274) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1274 :=
  by exact ⟨1201, 37, by norm_num, by norm_num, by decide⟩
private theorem exists_1275 (hc1 : Even 1275) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1275 :=
  by exact absurd hc1 (by decide)
private theorem exists_1276 (hc1 : Even 1276) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1276 :=
  by exact ⟨1181, 59, by norm_num, by norm_num, by decide⟩
private theorem exists_1277 (hc1 : Even 1277) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1277 :=
  by exact absurd hc1 (by decide)
private theorem exists_1278 (hc1 : Even 1278) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1278 :=
  by exact ⟨1187, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_1279 (hc1 : Even 1279) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1279 :=
  by exact absurd hc1 (by decide)
private theorem exists_1280 (hc1 : Even 1280) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1280 :=
  by exact ⟨1277, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1281 (hc1 : Even 1281) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1281 :=
  by exact absurd hc1 (by decide)
private theorem exists_1282 (hc1 : Even 1282) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1282 :=
  by exact ⟨1279, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1283 (hc1 : Even 1283) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1283 :=
  by exact absurd hc1 (by decide)
private theorem exists_1284 (hc1 : Even 1284) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1284 :=
  by exact ⟨1279, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1285 (hc1 : Even 1285) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1285 :=
  by exact absurd hc1 (by decide)
private theorem exists_1286 (hc1 : Even 1286) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1286 :=
  by exact ⟨1283, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1287 (hc1 : Even 1287) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1287 :=
  by exact absurd hc1 (by decide)
private theorem exists_1288 (hc1 : Even 1288) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1288 :=
  by exact ⟨1283, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1289 (hc1 : Even 1289) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1289 :=
  by exact absurd hc1 (by decide)
private theorem exists_1290 (hc1 : Even 1290) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1290 :=
  by exact ⟨1283, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1291 (hc1 : Even 1291) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1291 :=
  by exact absurd hc1 (by decide)
private theorem exists_1292 (hc1 : Even 1292) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1292 :=
  by exact ⟨1289, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1293 (hc1 : Even 1293) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1293 :=
  by exact absurd hc1 (by decide)
private theorem exists_1294 (hc1 : Even 1294) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1294 :=
  by exact ⟨1291, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1295 (hc1 : Even 1295) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1295 :=
  by exact absurd hc1 (by decide)
private theorem exists_1296 (hc1 : Even 1296) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1296 :=
  by exact ⟨1291, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1297 (hc1 : Even 1297) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1297 :=
  by exact absurd hc1 (by decide)
private theorem exists_1298 (hc1 : Even 1298) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1298 :=
  by exact ⟨1291, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1299 (hc1 : Even 1299) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1299 :=
  by exact absurd hc1 (by decide)
private theorem exists_1300 (hc1 : Even 1300) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1300 :=
  by exact ⟨1297, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1301 (hc1 : Even 1301) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1301 :=
  by exact absurd hc1 (by decide)
private theorem exists_1302 (hc1 : Even 1302) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1302 :=
  by exact ⟨1297, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1303 (hc1 : Even 1303) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1303 :=
  by exact absurd hc1 (by decide)
private theorem exists_1304 (hc1 : Even 1304) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1304 :=
  by exact ⟨1301, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1305 (hc1 : Even 1305) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1305 :=
  by exact absurd hc1 (by decide)
private theorem exists_1306 (hc1 : Even 1306) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1306 :=
  by exact ⟨1303, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1307 (hc1 : Even 1307) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1307 :=
  by exact absurd hc1 (by decide)
private theorem exists_1308 (hc1 : Even 1308) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1308 :=
  by exact ⟨1303, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1309 (hc1 : Even 1309) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1309 :=
  by exact absurd hc1 (by decide)
private theorem exists_1310 (hc1 : Even 1310) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1310 :=
  by exact ⟨1307, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1311 (hc1 : Even 1311) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1311 :=
  by exact absurd hc1 (by decide)
private theorem exists_1312 (hc1 : Even 1312) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1312 :=
  by exact ⟨1307, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1313 (hc1 : Even 1313) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1313 :=
  by exact absurd hc1 (by decide)
private theorem exists_1314 (hc1 : Even 1314) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1314 :=
  by exact ⟨1307, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1315 (hc1 : Even 1315) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1315 :=
  by exact absurd hc1 (by decide)
private theorem exists_1316 (hc1 : Even 1316) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1316 :=
  by exact ⟨1303, 31, by norm_num, by norm_num, by decide⟩
private theorem exists_1317 (hc1 : Even 1317) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1317 :=
  by exact absurd hc1 (by decide)
private theorem exists_1318 (hc1 : Even 1318) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1318 :=
  by exact ⟨1307, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1319 (hc1 : Even 1319) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1319 :=
  by exact absurd hc1 (by decide)
private theorem exists_1320 (hc1 : Even 1320) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1320 :=
  by exact ⟨1289, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_1321 (hc1 : Even 1321) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1321 :=
  by exact absurd hc1 (by decide)
private theorem exists_1322 (hc1 : Even 1322) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1322 :=
  by exact ⟨1319, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1323 (hc1 : Even 1323) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1323 :=
  by exact absurd hc1 (by decide)
private theorem exists_1324 (hc1 : Even 1324) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1324 :=
  by exact ⟨1321, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1325 (hc1 : Even 1325) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1325 :=
  by exact absurd hc1 (by decide)
private theorem exists_1326 (hc1 : Even 1326) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1326 :=
  by exact ⟨1321, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1327 (hc1 : Even 1327) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1327 :=
  by exact absurd hc1 (by decide)
private theorem exists_1328 (hc1 : Even 1328) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1328 :=
  by exact ⟨1321, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1329 (hc1 : Even 1329) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1329 :=
  by exact absurd hc1 (by decide)
private theorem exists_1330 (hc1 : Even 1330) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1330 :=
  by exact ⟨1327, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1331 (hc1 : Even 1331) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1331 :=
  by exact absurd hc1 (by decide)
private theorem exists_1332 (hc1 : Even 1332) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1332 :=
  by exact ⟨1327, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1333 (hc1 : Even 1333) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1333 :=
  by exact absurd hc1 (by decide)
private theorem exists_1334 (hc1 : Even 1334) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1334 :=
  by exact ⟨1327, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1335 (hc1 : Even 1335) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1335 :=
  by exact absurd hc1 (by decide)
private theorem exists_1336 (hc1 : Even 1336) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1336 :=
  by exact ⟨1301, 53, by norm_num, by norm_num, by decide⟩
private theorem exists_1337 (hc1 : Even 1337) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1337 :=
  by exact absurd hc1 (by decide)
private theorem exists_1338 (hc1 : Even 1338) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1338 :=
  by exact ⟨1327, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1339 (hc1 : Even 1339) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1339 :=
  by exact absurd hc1 (by decide)
private theorem exists_1340 (hc1 : Even 1340) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1340 :=
  by exact ⟨1249, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_1341 (hc1 : Even 1341) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1341 :=
  by exact absurd hc1 (by decide)
private theorem exists_1342 (hc1 : Even 1342) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1342 :=
  by exact ⟨1307, 53, by norm_num, by norm_num, by decide⟩
private theorem exists_1343 (hc1 : Even 1343) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1343 :=
  by exact absurd hc1 (by decide)
private theorem exists_1344 (hc1 : Even 1344) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1344 :=
  by exact ⟨1249, 59, by norm_num, by norm_num, by decide⟩
private theorem exists_1345 (hc1 : Even 1345) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1345 :=
  by exact absurd hc1 (by decide)
private theorem exists_1346 (hc1 : Even 1346) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1346 :=
  by exact ⟨1249, 79, by norm_num, by norm_num, by decide⟩
private theorem exists_1347 (hc1 : Even 1347) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1347 :=
  by exact absurd hc1 (by decide)
private theorem exists_1348 (hc1 : Even 1348) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1348 :=
  by exact ⟨1277, 17, by norm_num, by norm_num, by decide⟩
private theorem exists_1349 (hc1 : Even 1349) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1349 :=
  by exact absurd hc1 (by decide)
private theorem exists_1350 (hc1 : Even 1350) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1350 :=
  by exact ⟨1319, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_1351 (hc1 : Even 1351) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1351 :=
  by exact absurd hc1 (by decide)
private theorem exists_1352 (hc1 : Even 1352) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1352 :=
  by exact ⟨1321, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_1353 (hc1 : Even 1353) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1353 :=
  by exact absurd hc1 (by decide)
private theorem exists_1354 (hc1 : Even 1354) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1354 :=
  by exact ⟨1283, 17, by norm_num, by norm_num, by decide⟩
private theorem exists_1355 (hc1 : Even 1355) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1355 :=
  by exact absurd hc1 (by decide)
private theorem exists_1356 (hc1 : Even 1356) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1356 :=
  by exact ⟨1283, 37, by norm_num, by norm_num, by decide⟩
private theorem exists_1357 (hc1 : Even 1357) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1357 :=
  by exact absurd hc1 (by decide)
private theorem exists_1358 (hc1 : Even 1358) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1358 :=
  by exact ⟨1327, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_1359 (hc1 : Even 1359) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1359 :=
  by exact absurd hc1 (by decide)
private theorem exists_1360 (hc1 : Even 1360) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1360 :=
  by exact ⟨1289, 17, by norm_num, by norm_num, by decide⟩
private theorem exists_1361 (hc1 : Even 1361) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1361 :=
  by exact absurd hc1 (by decide)
private theorem exists_1362 (hc1 : Even 1362) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1362 :=
  by exact ⟨1291, 17, by norm_num, by norm_num, by decide⟩
private theorem exists_1363 (hc1 : Even 1363) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1363 :=
  by exact absurd hc1 (by decide)
private theorem exists_1364 (hc1 : Even 1364) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1364 :=
  by exact ⟨1361, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1365 (hc1 : Even 1365) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1365 :=
  by exact absurd hc1 (by decide)
private theorem exists_1366 (hc1 : Even 1366) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1366 :=
  by exact ⟨1361, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1367 (hc1 : Even 1367) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1367 :=
  by exact absurd hc1 (by decide)
private theorem exists_1368 (hc1 : Even 1368) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1368 :=
  by exact ⟨1361, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1369 (hc1 : Even 1369) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1369 :=
  by exact absurd hc1 (by decide)
private theorem exists_1370 (hc1 : Even 1370) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1370 :=
  by exact ⟨1367, 3, by norm_num, by norm_num, by decide⟩

private theorem block_1221_1245 (n : ℕ) (hlo : 1221 ≤ n) (hhi : n ≤ 1245) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1221 h0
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
private theorem block_1246_1270 (n : ℕ) (hlo : 1246 ≤ n) (hhi : n ≤ 1270) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
private theorem block_1271_1295 (n : ℕ) (hlo : 1271 ≤ n) (hhi : n ≤ 1295) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
private theorem block_1296_1320 (n : ℕ) (hlo : 1296 ≤ n) (hhi : n ≤ 1320) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
private theorem block_1321_1345 (n : ℕ) (hlo : 1321 ≤ n) (hhi : n ≤ 1345) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
private theorem block_1346_1370 (n : ℕ) (hlo : 1346 ≤ n) (hhi : n ≤ 1370) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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

private theorem of_range (n : ℕ) (hlo : 1221 ≤ n) (hN : n ≤ 1370) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  rcases Nat.lt_or_ge n 1246 with h1246 | h1246
  · exact block_1221_1245 n hlo (Nat.lt_succ_iff.mp h1246) h0
  rcases Nat.lt_or_ge n 1271 with h1271 | h1271
  · exact block_1246_1270 n h1246 (Nat.lt_succ_iff.mp h1271) h0
  rcases Nat.lt_or_ge n 1296 with h1296 | h1296
  · exact block_1271_1295 n h1271 (Nat.lt_succ_iff.mp h1296) h0
  rcases Nat.lt_or_ge n 1321 with h1321 | h1321
  · exact block_1296_1320 n h1296 (Nat.lt_succ_iff.mp h1321) h0
  rcases Nat.lt_or_ge n 1346 with h1346 | h1346
  · exact block_1321_1345 n h1321 (Nat.lt_succ_iff.mp h1346) h0
  exact block_1346_1370 n h1346 hN h0

def H1 : Prop := ∀ n : ℕ, 1220 < n → n ≤ 1370 → Even n → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

def H2 : Prop := ∀ n : ℕ, 1370 < n → Even n → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1221 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1370
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
