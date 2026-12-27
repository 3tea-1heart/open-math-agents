import OMAReductions.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a391563.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1370 (cases in [1221, 1370]). -/

namespace OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1221 (hc1 : Odd 1221) (hc2 : ¬ (1221 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1221 :=
  by exact ⟨1129, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_1222 (hc1 : Odd 1222) (hc2 : ¬ (1222 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1222 :=
  by exact absurd hc1 (by decide)
private theorem exists_1223 (hc1 : Odd 1223) (hc2 : ¬ (1223 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1223 :=
  by exact ⟨1051, 271, by norm_num, by norm_num, by decide⟩
private theorem exists_1224 (hc1 : Odd 1224) (hc2 : ¬ (1224 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1224 :=
  by exact absurd hc1 (by decide)
private theorem exists_1225 (hc1 : Odd 1225) (hc2 : ¬ (1225 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1225 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1226 (hc1 : Odd 1226) (hc2 : ¬ (1226 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1226 :=
  by exact absurd hc1 (by decide)
private theorem exists_1227 (hc1 : Odd 1227) (hc2 : ¬ (1227 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1227 :=
  by exact ⟨1213, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_1228 (hc1 : Odd 1228) (hc2 : ¬ (1228 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1228 :=
  by exact absurd hc1 (by decide)
private theorem exists_1229 (hc1 : Odd 1229) (hc2 : ¬ (1229 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1229 :=
  by exact ⟨1213, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1230 (hc1 : Odd 1230) (hc2 : ¬ (1230 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1230 :=
  by exact absurd hc1 (by decide)
private theorem exists_1231 (hc1 : Odd 1231) (hc2 : ¬ (1231 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1231 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1232 (hc1 : Odd 1232) (hc2 : ¬ (1232 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1232 :=
  by exact absurd hc1 (by decide)
private theorem exists_1233 (hc1 : Odd 1233) (hc2 : ¬ (1233 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1233 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1234 (hc1 : Odd 1234) (hc2 : ¬ (1234 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1234 :=
  by exact absurd hc1 (by decide)
private theorem exists_1235 (hc1 : Odd 1235) (hc2 : ¬ (1235 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1235 :=
  by exact ⟨1201, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1236 (hc1 : Odd 1236) (hc2 : ¬ (1236 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1236 :=
  by exact absurd hc1 (by decide)
private theorem exists_1237 (hc1 : Odd 1237) (hc2 : ¬ (1237 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1237 :=
  by exact ⟨1223, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_1238 (hc1 : Odd 1238) (hc2 : ¬ (1238 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1238 :=
  by exact absurd hc1 (by decide)
private theorem exists_1239 (hc1 : Odd 1239) (hc2 : ¬ (1239 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1239 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1240 (hc1 : Odd 1240) (hc2 : ¬ (1240 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1240 :=
  by exact absurd hc1 (by decide)
private theorem exists_1241 (hc1 : Odd 1241) (hc2 : ¬ (1241 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1241 :=
  by exact ⟨1129, 211, by norm_num, by norm_num, by decide⟩
private theorem exists_1242 (hc1 : Odd 1242) (hc2 : ¬ (1242 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1242 :=
  by exact absurd hc1 (by decide)
private theorem exists_1243 (hc1 : Odd 1243) (hc2 : ¬ (1243 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1243 :=
  by exact ⟨1151, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_1244 (hc1 : Odd 1244) (hc2 : ¬ (1244 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1244 :=
  by exact absurd hc1 (by decide)
private theorem exists_1245 (hc1 : Odd 1245) (hc2 : ¬ (1245 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1245 :=
  by exact ⟨1213, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1246 (hc1 : Odd 1246) (hc2 : ¬ (1246 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1246 :=
  by exact absurd hc1 (by decide)
private theorem exists_1247 (hc1 : Odd 1247) (hc2 : ¬ (1247 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1247 :=
  by exact ⟨1213, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1248 (hc1 : Odd 1248) (hc2 : ¬ (1248 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1248 :=
  by exact absurd hc1 (by decide)
private theorem exists_1249 (hc1 : Odd 1249) (hc2 : ¬ (1249 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1249 :=
  by exact ⟨1217, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1250 (hc1 : Odd 1250) (hc2 : ¬ (1250 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1250 :=
  by exact absurd hc1 (by decide)
private theorem exists_1251 (hc1 : Odd 1251) (hc2 : ¬ (1251 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1251 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1252 (hc1 : Odd 1252) (hc2 : ¬ (1252 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1252 :=
  by exact absurd hc1 (by decide)
private theorem exists_1253 (hc1 : Odd 1253) (hc2 : ¬ (1253 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1253 :=
  by exact ⟨1237, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1254 (hc1 : Odd 1254) (hc2 : ¬ (1254 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1254 :=
  by exact absurd hc1 (by decide)
private theorem exists_1255 (hc1 : Odd 1255) (hc2 : ¬ (1255 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1255 :=
  by exact ⟨1223, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1256 (hc1 : Odd 1256) (hc2 : ¬ (1256 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1256 :=
  by exact absurd hc1 (by decide)
private theorem exists_1257 (hc1 : Odd 1257) (hc2 : ¬ (1257 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1257 :=
  by exact ⟨1223, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1258 (hc1 : Odd 1258) (hc2 : ¬ (1258 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1258 :=
  by exact absurd hc1 (by decide)
private theorem exists_1259 (hc1 : Odd 1259) (hc2 : ¬ (1259 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1259 :=
  by exact ⟨937, 223, by norm_num, by norm_num, by decide⟩
private theorem exists_1260 (hc1 : Odd 1260) (hc2 : ¬ (1260 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1260 :=
  by exact absurd hc1 (by decide)
private theorem exists_1261 (hc1 : Odd 1261) (hc2 : ¬ (1261 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1261 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1262 (hc1 : Odd 1262) (hc2 : ¬ (1262 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1262 :=
  by exact absurd hc1 (by decide)
private theorem exists_1263 (hc1 : Odd 1263) (hc2 : ¬ (1263 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1263 :=
  by exact ⟨1231, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1264 (hc1 : Odd 1264) (hc2 : ¬ (1264 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1264 :=
  by exact absurd hc1 (by decide)
private theorem exists_1265 (hc1 : Odd 1265) (hc2 : ¬ (1265 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1265 :=
  by exact ⟨1231, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1266 (hc1 : Odd 1266) (hc2 : ¬ (1266 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1266 :=
  by exact absurd hc1 (by decide)
private theorem exists_1267 (hc1 : Odd 1267) (hc2 : ¬ (1267 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1267 :=
  by exact ⟨1193, 47, by norm_num, by norm_num, by decide⟩
private theorem exists_1268 (hc1 : Odd 1268) (hc2 : ¬ (1268 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1268 :=
  by exact absurd hc1 (by decide)
private theorem exists_1269 (hc1 : Odd 1269) (hc2 : ¬ (1269 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1269 :=
  by exact ⟨1237, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1270 (hc1 : Odd 1270) (hc2 : ¬ (1270 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1270 :=
  by exact absurd hc1 (by decide)
private theorem exists_1271 (hc1 : Odd 1271) (hc2 : ¬ (1271 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1271 :=
  by exact ⟨1237, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1272 (hc1 : Odd 1272) (hc2 : ¬ (1272 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1272 :=
  by exact absurd hc1 (by decide)
private theorem exists_1273 (hc1 : Odd 1273) (hc2 : ¬ (1273 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1273 :=
  by exact ⟨1181, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_1274 (hc1 : Odd 1274) (hc2 : ¬ (1274 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1274 :=
  by exact absurd hc1 (by decide)
private theorem exists_1275 (hc1 : Odd 1275) (hc2 : ¬ (1275 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1275 :=
  by exact ⟨1201, 47, by norm_num, by norm_num, by decide⟩
private theorem exists_1276 (hc1 : Odd 1276) (hc2 : ¬ (1276 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1276 :=
  by exact absurd hc1 (by decide)
private theorem exists_1277 (hc1 : Odd 1277) (hc2 : ¬ (1277 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1277 :=
  by exact ⟨1201, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_1278 (hc1 : Odd 1278) (hc2 : ¬ (1278 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1278 :=
  by exact absurd hc1 (by decide)
private theorem exists_1279 (hc1 : Odd 1279) (hc2 : ¬ (1279 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1279 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1280 (hc1 : Odd 1280) (hc2 : ¬ (1280 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1280 :=
  by exact absurd hc1 (by decide)
private theorem exists_1281 (hc1 : Odd 1281) (hc2 : ¬ (1281 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1281 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1282 (hc1 : Odd 1282) (hc2 : ¬ (1282 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1282 :=
  by exact absurd hc1 (by decide)
private theorem exists_1283 (hc1 : Odd 1283) (hc2 : ¬ (1283 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1283 :=
  by exact ⟨1249, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1284 (hc1 : Odd 1284) (hc2 : ¬ (1284 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1284 :=
  by exact absurd hc1 (by decide)
private theorem exists_1285 (hc1 : Odd 1285) (hc2 : ¬ (1285 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1285 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1286 (hc1 : Odd 1286) (hc2 : ¬ (1286 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1286 :=
  by exact absurd hc1 (by decide)
private theorem exists_1287 (hc1 : Odd 1287) (hc2 : ¬ (1287 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1287 :=
  by exact ⟨1213, 47, by norm_num, by norm_num, by decide⟩
private theorem exists_1288 (hc1 : Odd 1288) (hc2 : ¬ (1288 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1288 :=
  by exact absurd hc1 (by decide)
private theorem exists_1289 (hc1 : Odd 1289) (hc2 : ¬ (1289 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1289 :=
  by exact ⟨1213, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_1290 (hc1 : Odd 1290) (hc2 : ¬ (1290 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1290 :=
  by exact absurd hc1 (by decide)
private theorem exists_1291 (hc1 : Odd 1291) (hc2 : ¬ (1291 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1291 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1292 (hc1 : Odd 1292) (hc2 : ¬ (1292 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1292 :=
  by exact absurd hc1 (by decide)
private theorem exists_1293 (hc1 : Odd 1293) (hc2 : ¬ (1293 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1293 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1294 (hc1 : Odd 1294) (hc2 : ¬ (1294 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1294 :=
  by exact absurd hc1 (by decide)
private theorem exists_1295 (hc1 : Odd 1295) (hc2 : ¬ (1295 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1295 :=
  by exact ⟨1279, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1296 (hc1 : Odd 1296) (hc2 : ¬ (1296 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1296 :=
  by exact absurd hc1 (by decide)
private theorem exists_1297 (hc1 : Odd 1297) (hc2 : ¬ (1297 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1297 :=
  by exact ⟨1283, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_1298 (hc1 : Odd 1298) (hc2 : ¬ (1298 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1298 :=
  by exact absurd hc1 (by decide)
private theorem exists_1299 (hc1 : Odd 1299) (hc2 : ¬ (1299 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1299 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1300 (hc1 : Odd 1300) (hc2 : ¬ (1300 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1300 :=
  by exact absurd hc1 (by decide)
private theorem exists_1301 (hc1 : Odd 1301) (hc2 : ¬ (1301 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1301 :=
  by exact ⟨379, 229, by norm_num, by norm_num, by decide⟩
private theorem exists_1302 (hc1 : Odd 1302) (hc2 : ¬ (1302 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1302 :=
  by exact absurd hc1 (by decide)
private theorem exists_1303 (hc1 : Odd 1303) (hc2 : ¬ (1303 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1303 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1304 (hc1 : Odd 1304) (hc2 : ¬ (1304 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1304 :=
  by exact absurd hc1 (by decide)
private theorem exists_1305 (hc1 : Odd 1305) (hc2 : ¬ (1305 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1305 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1306 (hc1 : Odd 1306) (hc2 : ¬ (1306 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1306 :=
  by exact absurd hc1 (by decide)
private theorem exists_1307 (hc1 : Odd 1307) (hc2 : ¬ (1307 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1307 :=
  by exact ⟨1291, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1308 (hc1 : Odd 1308) (hc2 : ¬ (1308 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1308 :=
  by exact absurd hc1 (by decide)
private theorem exists_1309 (hc1 : Odd 1309) (hc2 : ¬ (1309 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1309 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1310 (hc1 : Odd 1310) (hc2 : ¬ (1310 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1310 :=
  by exact absurd hc1 (by decide)
private theorem exists_1311 (hc1 : Odd 1311) (hc2 : ¬ (1311 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1311 :=
  by exact ⟨1279, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1312 (hc1 : Odd 1312) (hc2 : ¬ (1312 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1312 :=
  by exact absurd hc1 (by decide)
private theorem exists_1313 (hc1 : Odd 1313) (hc2 : ¬ (1313 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1313 :=
  by exact ⟨1279, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1314 (hc1 : Odd 1314) (hc2 : ¬ (1314 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1314 :=
  by exact absurd hc1 (by decide)
private theorem exists_1315 (hc1 : Odd 1315) (hc2 : ¬ (1315 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1315 :=
  by exact ⟨1283, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1316 (hc1 : Odd 1316) (hc2 : ¬ (1316 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1316 :=
  by exact absurd hc1 (by decide)
private theorem exists_1317 (hc1 : Odd 1317) (hc2 : ¬ (1317 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1317 :=
  by exact ⟨1303, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_1318 (hc1 : Odd 1318) (hc2 : ¬ (1318 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1318 :=
  by exact absurd hc1 (by decide)
private theorem exists_1319 (hc1 : Odd 1319) (hc2 : ¬ (1319 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1319 :=
  by exact ⟨1303, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1320 (hc1 : Odd 1320) (hc2 : ¬ (1320 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1320 :=
  by exact absurd hc1 (by decide)
private theorem exists_1321 (hc1 : Odd 1321) (hc2 : ¬ (1321 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1321 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1322 (hc1 : Odd 1322) (hc2 : ¬ (1322 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1322 :=
  by exact absurd hc1 (by decide)
private theorem exists_1323 (hc1 : Odd 1323) (hc2 : ¬ (1323 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1323 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1324 (hc1 : Odd 1324) (hc2 : ¬ (1324 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1324 :=
  by exact absurd hc1 (by decide)
private theorem exists_1325 (hc1 : Odd 1325) (hc2 : ¬ (1325 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1325 :=
  by exact ⟨1291, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1326 (hc1 : Odd 1326) (hc2 : ¬ (1326 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1326 :=
  by exact absurd hc1 (by decide)
private theorem exists_1327 (hc1 : Odd 1327) (hc2 : ¬ (1327 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1327 :=
  by exact ⟨1289, 83, by norm_num, by norm_num, by decide⟩
private theorem exists_1328 (hc1 : Odd 1328) (hc2 : ¬ (1328 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1328 :=
  by exact absurd hc1 (by decide)
private theorem exists_1329 (hc1 : Odd 1329) (hc2 : ¬ (1329 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1329 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1330 (hc1 : Odd 1330) (hc2 : ¬ (1330 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1330 :=
  by exact absurd hc1 (by decide)
private theorem exists_1331 (hc1 : Odd 1331) (hc2 : ¬ (1331 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1331 :=
  by exact ⟨1297, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1332 (hc1 : Odd 1332) (hc2 : ¬ (1332 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1332 :=
  by exact absurd hc1 (by decide)
private theorem exists_1333 (hc1 : Odd 1333) (hc2 : ¬ (1333 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1333 :=
  by exact ⟨1301, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1334 (hc1 : Odd 1334) (hc2 : ¬ (1334 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1334 :=
  by exact absurd hc1 (by decide)
private theorem exists_1335 (hc1 : Odd 1335) (hc2 : ¬ (1335 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1335 :=
  by exact ⟨1303, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1336 (hc1 : Odd 1336) (hc2 : ¬ (1336 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1336 :=
  by exact absurd hc1 (by decide)
private theorem exists_1337 (hc1 : Odd 1337) (hc2 : ¬ (1337 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1337 :=
  by exact ⟨1303, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1338 (hc1 : Odd 1338) (hc2 : ¬ (1338 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1338 :=
  by exact absurd hc1 (by decide)
private theorem exists_1339 (hc1 : Odd 1339) (hc2 : ¬ (1339 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1339 :=
  by exact ⟨1307, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1340 (hc1 : Odd 1340) (hc2 : ¬ (1340 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1340 :=
  by exact absurd hc1 (by decide)
private theorem exists_1341 (hc1 : Odd 1341) (hc2 : ¬ (1341 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1341 :=
  by exact ⟨1249, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_1342 (hc1 : Odd 1342) (hc2 : ¬ (1342 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1342 :=
  by exact absurd hc1 (by decide)
private theorem exists_1343 (hc1 : Odd 1343) (hc2 : ¬ (1343 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1343 :=
  by exact ⟨1327, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1344 (hc1 : Odd 1344) (hc2 : ¬ (1344 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1344 :=
  by exact absurd hc1 (by decide)
private theorem exists_1345 (hc1 : Odd 1345) (hc2 : ¬ (1345 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1345 :=
  by exact ⟨1307, 83, by norm_num, by norm_num, by decide⟩
private theorem exists_1346 (hc1 : Odd 1346) (hc2 : ¬ (1346 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1346 :=
  by exact absurd hc1 (by decide)
private theorem exists_1347 (hc1 : Odd 1347) (hc2 : ¬ (1347 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1347 :=
  by exact ⟨1249, 89, by norm_num, by norm_num, by decide⟩
private theorem exists_1348 (hc1 : Odd 1348) (hc2 : ¬ (1348 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1348 :=
  by exact absurd hc1 (by decide)
private theorem exists_1349 (hc1 : Odd 1349) (hc2 : ¬ (1349 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1349 :=
  by exact ⟨1237, 211, by norm_num, by norm_num, by decide⟩
private theorem exists_1350 (hc1 : Odd 1350) (hc2 : ¬ (1350 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1350 :=
  by exact absurd hc1 (by decide)
private theorem exists_1351 (hc1 : Odd 1351) (hc2 : ¬ (1351 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1351 :=
  by exact ⟨1319, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1352 (hc1 : Odd 1352) (hc2 : ¬ (1352 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1352 :=
  by exact absurd hc1 (by decide)
private theorem exists_1353 (hc1 : Odd 1353) (hc2 : ¬ (1353 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1353 :=
  by exact ⟨1321, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1354 (hc1 : Odd 1354) (hc2 : ¬ (1354 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1354 :=
  by exact absurd hc1 (by decide)
private theorem exists_1355 (hc1 : Odd 1355) (hc2 : ¬ (1355 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1355 :=
  by exact ⟨1321, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1356 (hc1 : Odd 1356) (hc2 : ¬ (1356 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1356 :=
  by exact absurd hc1 (by decide)
private theorem exists_1357 (hc1 : Odd 1357) (hc2 : ¬ (1357 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1357 :=
  by exact ⟨1283, 47, by norm_num, by norm_num, by decide⟩
private theorem exists_1358 (hc1 : Odd 1358) (hc2 : ¬ (1358 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1358 :=
  by exact absurd hc1 (by decide)
private theorem exists_1359 (hc1 : Odd 1359) (hc2 : ¬ (1359 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1359 :=
  by exact ⟨1327, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1360 (hc1 : Odd 1360) (hc2 : ¬ (1360 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1360 :=
  by exact absurd hc1 (by decide)
private theorem exists_1361 (hc1 : Odd 1361) (hc2 : ¬ (1361 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1361 :=
  by exact ⟨1327, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1362 (hc1 : Odd 1362) (hc2 : ¬ (1362 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1362 :=
  by exact absurd hc1 (by decide)
private theorem exists_1363 (hc1 : Odd 1363) (hc2 : ¬ (1363 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1363 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1364 (hc1 : Odd 1364) (hc2 : ¬ (1364 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1364 :=
  by exact absurd hc1 (by decide)
private theorem exists_1365 (hc1 : Odd 1365) (hc2 : ¬ (1365 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1365 :=
  by exact ⟨1291, 47, by norm_num, by norm_num, by decide⟩
private theorem exists_1366 (hc1 : Odd 1366) (hc2 : ¬ (1366 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1366 :=
  by exact absurd hc1 (by decide)
private theorem exists_1367 (hc1 : Odd 1367) (hc2 : ¬ (1367 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1367 :=
  by exact ⟨1291, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_1368 (hc1 : Odd 1368) (hc2 : ¬ (1368 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1368 :=
  by exact absurd hc1 (by decide)
private theorem exists_1369 (hc1 : Odd 1369) (hc2 : ¬ (1369 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1369 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1370 (hc1 : Odd 1370) (hc2 : ¬ (1370 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1370 :=
  by exact absurd hc1 (by decide)

private theorem block_1221_1245 (n : ℕ) (hlo : 1221 ≤ n) (hhi : n ≤ 1245) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1221 h0 h1
  · exact exists_1222 h0 h1
  · exact exists_1223 h0 h1
  · exact exists_1224 h0 h1
  · exact exists_1225 h0 h1
  · exact exists_1226 h0 h1
  · exact exists_1227 h0 h1
  · exact exists_1228 h0 h1
  · exact exists_1229 h0 h1
  · exact exists_1230 h0 h1
  · exact exists_1231 h0 h1
  · exact exists_1232 h0 h1
  · exact exists_1233 h0 h1
  · exact exists_1234 h0 h1
  · exact exists_1235 h0 h1
  · exact exists_1236 h0 h1
  · exact exists_1237 h0 h1
  · exact exists_1238 h0 h1
  · exact exists_1239 h0 h1
  · exact exists_1240 h0 h1
  · exact exists_1241 h0 h1
  · exact exists_1242 h0 h1
  · exact exists_1243 h0 h1
  · exact exists_1244 h0 h1
  · exact exists_1245 h0 h1
private theorem block_1246_1270 (n : ℕ) (hlo : 1246 ≤ n) (hhi : n ≤ 1270) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1246 h0 h1
  · exact exists_1247 h0 h1
  · exact exists_1248 h0 h1
  · exact exists_1249 h0 h1
  · exact exists_1250 h0 h1
  · exact exists_1251 h0 h1
  · exact exists_1252 h0 h1
  · exact exists_1253 h0 h1
  · exact exists_1254 h0 h1
  · exact exists_1255 h0 h1
  · exact exists_1256 h0 h1
  · exact exists_1257 h0 h1
  · exact exists_1258 h0 h1
  · exact exists_1259 h0 h1
  · exact exists_1260 h0 h1
  · exact exists_1261 h0 h1
  · exact exists_1262 h0 h1
  · exact exists_1263 h0 h1
  · exact exists_1264 h0 h1
  · exact exists_1265 h0 h1
  · exact exists_1266 h0 h1
  · exact exists_1267 h0 h1
  · exact exists_1268 h0 h1
  · exact exists_1269 h0 h1
  · exact exists_1270 h0 h1
private theorem block_1271_1295 (n : ℕ) (hlo : 1271 ≤ n) (hhi : n ≤ 1295) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1271 h0 h1
  · exact exists_1272 h0 h1
  · exact exists_1273 h0 h1
  · exact exists_1274 h0 h1
  · exact exists_1275 h0 h1
  · exact exists_1276 h0 h1
  · exact exists_1277 h0 h1
  · exact exists_1278 h0 h1
  · exact exists_1279 h0 h1
  · exact exists_1280 h0 h1
  · exact exists_1281 h0 h1
  · exact exists_1282 h0 h1
  · exact exists_1283 h0 h1
  · exact exists_1284 h0 h1
  · exact exists_1285 h0 h1
  · exact exists_1286 h0 h1
  · exact exists_1287 h0 h1
  · exact exists_1288 h0 h1
  · exact exists_1289 h0 h1
  · exact exists_1290 h0 h1
  · exact exists_1291 h0 h1
  · exact exists_1292 h0 h1
  · exact exists_1293 h0 h1
  · exact exists_1294 h0 h1
  · exact exists_1295 h0 h1
private theorem block_1296_1320 (n : ℕ) (hlo : 1296 ≤ n) (hhi : n ≤ 1320) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1296 h0 h1
  · exact exists_1297 h0 h1
  · exact exists_1298 h0 h1
  · exact exists_1299 h0 h1
  · exact exists_1300 h0 h1
  · exact exists_1301 h0 h1
  · exact exists_1302 h0 h1
  · exact exists_1303 h0 h1
  · exact exists_1304 h0 h1
  · exact exists_1305 h0 h1
  · exact exists_1306 h0 h1
  · exact exists_1307 h0 h1
  · exact exists_1308 h0 h1
  · exact exists_1309 h0 h1
  · exact exists_1310 h0 h1
  · exact exists_1311 h0 h1
  · exact exists_1312 h0 h1
  · exact exists_1313 h0 h1
  · exact exists_1314 h0 h1
  · exact exists_1315 h0 h1
  · exact exists_1316 h0 h1
  · exact exists_1317 h0 h1
  · exact exists_1318 h0 h1
  · exact exists_1319 h0 h1
  · exact exists_1320 h0 h1
private theorem block_1321_1345 (n : ℕ) (hlo : 1321 ≤ n) (hhi : n ≤ 1345) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1321 h0 h1
  · exact exists_1322 h0 h1
  · exact exists_1323 h0 h1
  · exact exists_1324 h0 h1
  · exact exists_1325 h0 h1
  · exact exists_1326 h0 h1
  · exact exists_1327 h0 h1
  · exact exists_1328 h0 h1
  · exact exists_1329 h0 h1
  · exact exists_1330 h0 h1
  · exact exists_1331 h0 h1
  · exact exists_1332 h0 h1
  · exact exists_1333 h0 h1
  · exact exists_1334 h0 h1
  · exact exists_1335 h0 h1
  · exact exists_1336 h0 h1
  · exact exists_1337 h0 h1
  · exact exists_1338 h0 h1
  · exact exists_1339 h0 h1
  · exact exists_1340 h0 h1
  · exact exists_1341 h0 h1
  · exact exists_1342 h0 h1
  · exact exists_1343 h0 h1
  · exact exists_1344 h0 h1
  · exact exists_1345 h0 h1
private theorem block_1346_1370 (n : ℕ) (hlo : 1346 ≤ n) (hhi : n ≤ 1370) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1346 h0 h1
  · exact exists_1347 h0 h1
  · exact exists_1348 h0 h1
  · exact exists_1349 h0 h1
  · exact exists_1350 h0 h1
  · exact exists_1351 h0 h1
  · exact exists_1352 h0 h1
  · exact exists_1353 h0 h1
  · exact exists_1354 h0 h1
  · exact exists_1355 h0 h1
  · exact exists_1356 h0 h1
  · exact exists_1357 h0 h1
  · exact exists_1358 h0 h1
  · exact exists_1359 h0 h1
  · exact exists_1360 h0 h1
  · exact exists_1361 h0 h1
  · exact exists_1362 h0 h1
  · exact exists_1363 h0 h1
  · exact exists_1364 h0 h1
  · exact exists_1365 h0 h1
  · exact exists_1366 h0 h1
  · exact exists_1367 h0 h1
  · exact exists_1368 h0 h1
  · exact exists_1369 h0 h1
  · exact exists_1370 h0 h1

private theorem of_range (n : ℕ) (hlo : 1221 ≤ n) (hN : n ≤ 1370) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  rcases Nat.lt_or_ge n 1246 with h1246 | h1246
  · exact block_1221_1245 n hlo (Nat.lt_succ_iff.mp h1246) h0 h1
  rcases Nat.lt_or_ge n 1271 with h1271 | h1271
  · exact block_1246_1270 n h1246 (Nat.lt_succ_iff.mp h1271) h0 h1
  rcases Nat.lt_or_ge n 1296 with h1296 | h1296
  · exact block_1271_1295 n h1271 (Nat.lt_succ_iff.mp h1296) h0 h1
  rcases Nat.lt_or_ge n 1321 with h1321 | h1321
  · exact block_1296_1320 n h1296 (Nat.lt_succ_iff.mp h1321) h0 h1
  rcases Nat.lt_or_ge n 1346 with h1346 | h1346
  · exact block_1321_1345 n h1321 (Nat.lt_succ_iff.mp h1346) h0 h1
  exact block_1346_1370 n h1346 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 1220 < n → n ≤ 1370 → Odd n → ¬ (n - 2).Prime → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

def H2 : Prop := ∀ n : ℕ, 1370 < n → Odd n → ¬ (n - 2).Prime → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 1221 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1370
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
