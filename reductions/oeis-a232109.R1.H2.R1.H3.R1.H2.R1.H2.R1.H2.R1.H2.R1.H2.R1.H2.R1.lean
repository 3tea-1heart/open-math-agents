import OMAReductions.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a232109.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 1382 (cases in [1233, 1382]). -/

namespace OMA.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1233 (h1 : ¬ (3 * 1233 + 2).Prime) (h2 : ¬ (3 * 1233 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1233 ∧ (6 * k + 7).Prime ∧ (3 * 1233 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1234 (h1 : ¬ (3 * 1234 + 2).Prime) (h2 : ¬ (3 * 1234 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1234 ∧ (6 * k + 7).Prime ∧ (3 * 1234 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 (h1 : ¬ (3 * 1235 + 2).Prime) (h2 : ¬ (3 * 1235 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1235 ∧ (6 * k + 7).Prime ∧ (3 * 1235 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 (h1 : ¬ (3 * 1236 + 2).Prime) (h2 : ¬ (3 * 1236 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1236 ∧ (6 * k + 7).Prime ∧ (3 * 1236 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 (h1 : ¬ (3 * 1237 + 2).Prime) (h2 : ¬ (3 * 1237 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1237 ∧ (6 * k + 7).Prime ∧ (3 * 1237 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 (h1 : ¬ (3 * 1238 + 2).Prime) (h2 : ¬ (3 * 1238 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1238 ∧ (6 * k + 7).Prime ∧ (3 * 1238 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1239 (h1 : ¬ (3 * 1239 + 2).Prime) (h2 : ¬ (3 * 1239 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1239 ∧ (6 * k + 7).Prime ∧ (3 * 1239 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1240 (h1 : ¬ (3 * 1240 + 2).Prime) (h2 : ¬ (3 * 1240 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1240 ∧ (6 * k + 7).Prime ∧ (3 * 1240 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 (h1 : ¬ (3 * 1241 + 2).Prime) (h2 : ¬ (3 * 1241 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1241 ∧ (6 * k + 7).Prime ∧ (3 * 1241 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 (h1 : ¬ (3 * 1242 + 2).Prime) (h2 : ¬ (3 * 1242 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1242 ∧ (6 * k + 7).Prime ∧ (3 * 1242 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 (h1 : ¬ (3 * 1243 + 2).Prime) (h2 : ¬ (3 * 1243 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1243 ∧ (6 * k + 7).Prime ∧ (3 * 1243 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 (h1 : ¬ (3 * 1244 + 2).Prime) (h2 : ¬ (3 * 1244 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1244 ∧ (6 * k + 7).Prime ∧ (3 * 1244 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 (h1 : ¬ (3 * 1245 + 2).Prime) (h2 : ¬ (3 * 1245 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1245 ∧ (6 * k + 7).Prime ∧ (3 * 1245 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 (h1 : ¬ (3 * 1246 + 2).Prime) (h2 : ¬ (3 * 1246 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1246 ∧ (6 * k + 7).Prime ∧ (3 * 1246 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 (h1 : ¬ (3 * 1247 + 2).Prime) (h2 : ¬ (3 * 1247 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1247 ∧ (6 * k + 7).Prime ∧ (3 * 1247 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 (h1 : ¬ (3 * 1248 + 2).Prime) (h2 : ¬ (3 * 1248 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1248 ∧ (6 * k + 7).Prime ∧ (3 * 1248 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 (h1 : ¬ (3 * 1249 + 2).Prime) (h2 : ¬ (3 * 1249 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1249 ∧ (6 * k + 7).Prime ∧ (3 * 1249 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 (h1 : ¬ (3 * 1250 + 2).Prime) (h2 : ¬ (3 * 1250 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1250 ∧ (6 * k + 7).Prime ∧ (3 * 1250 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 (h1 : ¬ (3 * 1251 + 2).Prime) (h2 : ¬ (3 * 1251 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1251 ∧ (6 * k + 7).Prime ∧ (3 * 1251 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 (h1 : ¬ (3 * 1252 + 2).Prime) (h2 : ¬ (3 * 1252 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1252 ∧ (6 * k + 7).Prime ∧ (3 * 1252 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1253 (h1 : ¬ (3 * 1253 + 2).Prime) (h2 : ¬ (3 * 1253 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1253 ∧ (6 * k + 7).Prime ∧ (3 * 1253 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1254 (h1 : ¬ (3 * 1254 + 2).Prime) (h2 : ¬ (3 * 1254 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1254 ∧ (6 * k + 7).Prime ∧ (3 * 1254 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1255 (h1 : ¬ (3 * 1255 + 2).Prime) (h2 : ¬ (3 * 1255 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1255 ∧ (6 * k + 7).Prime ∧ (3 * 1255 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1256 (h1 : ¬ (3 * 1256 + 2).Prime) (h2 : ¬ (3 * 1256 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1256 ∧ (6 * k + 7).Prime ∧ (3 * 1256 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 (h1 : ¬ (3 * 1257 + 2).Prime) (h2 : ¬ (3 * 1257 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1257 ∧ (6 * k + 7).Prime ∧ (3 * 1257 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 (h1 : ¬ (3 * 1258 + 2).Prime) (h2 : ¬ (3 * 1258 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1258 ∧ (6 * k + 7).Prime ∧ (3 * 1258 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1259 (h1 : ¬ (3 * 1259 + 2).Prime) (h2 : ¬ (3 * 1259 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1259 ∧ (6 * k + 7).Prime ∧ (3 * 1259 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1260 (h1 : ¬ (3 * 1260 + 2).Prime) (h2 : ¬ (3 * 1260 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1260 ∧ (6 * k + 7).Prime ∧ (3 * 1260 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 (h1 : ¬ (3 * 1261 + 2).Prime) (h2 : ¬ (3 * 1261 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1261 ∧ (6 * k + 7).Prime ∧ (3 * 1261 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 (h1 : ¬ (3 * 1262 + 2).Prime) (h2 : ¬ (3 * 1262 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1262 ∧ (6 * k + 7).Prime ∧ (3 * 1262 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 (h1 : ¬ (3 * 1263 + 2).Prime) (h2 : ¬ (3 * 1263 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1263 ∧ (6 * k + 7).Prime ∧ (3 * 1263 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 (h1 : ¬ (3 * 1264 + 2).Prime) (h2 : ¬ (3 * 1264 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1264 ∧ (6 * k + 7).Prime ∧ (3 * 1264 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1265 (h1 : ¬ (3 * 1265 + 2).Prime) (h2 : ¬ (3 * 1265 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1265 ∧ (6 * k + 7).Prime ∧ (3 * 1265 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1266 (h1 : ¬ (3 * 1266 + 2).Prime) (h2 : ¬ (3 * 1266 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1266 ∧ (6 * k + 7).Prime ∧ (3 * 1266 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1267 (h1 : ¬ (3 * 1267 + 2).Prime) (h2 : ¬ (3 * 1267 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1267 ∧ (6 * k + 7).Prime ∧ (3 * 1267 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1268 (h1 : ¬ (3 * 1268 + 2).Prime) (h2 : ¬ (3 * 1268 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1268 ∧ (6 * k + 7).Prime ∧ (3 * 1268 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 (h1 : ¬ (3 * 1269 + 2).Prime) (h2 : ¬ (3 * 1269 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1269 ∧ (6 * k + 7).Prime ∧ (3 * 1269 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 (h1 : ¬ (3 * 1270 + 2).Prime) (h2 : ¬ (3 * 1270 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1270 ∧ (6 * k + 7).Prime ∧ (3 * 1270 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 (h1 : ¬ (3 * 1271 + 2).Prime) (h2 : ¬ (3 * 1271 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1271 ∧ (6 * k + 7).Prime ∧ (3 * 1271 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 (h1 : ¬ (3 * 1272 + 2).Prime) (h2 : ¬ (3 * 1272 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1272 ∧ (6 * k + 7).Prime ∧ (3 * 1272 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1273 (h1 : ¬ (3 * 1273 + 2).Prime) (h2 : ¬ (3 * 1273 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1273 ∧ (6 * k + 7).Prime ∧ (3 * 1273 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1274 (h1 : ¬ (3 * 1274 + 2).Prime) (h2 : ¬ (3 * 1274 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1274 ∧ (6 * k + 7).Prime ∧ (3 * 1274 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 (h1 : ¬ (3 * 1275 + 2).Prime) (h2 : ¬ (3 * 1275 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1275 ∧ (6 * k + 7).Prime ∧ (3 * 1275 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 (h1 : ¬ (3 * 1276 + 2).Prime) (h2 : ¬ (3 * 1276 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1276 ∧ (6 * k + 7).Prime ∧ (3 * 1276 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1277 (h1 : ¬ (3 * 1277 + 2).Prime) (h2 : ¬ (3 * 1277 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1277 ∧ (6 * k + 7).Prime ∧ (3 * 1277 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1278 (h1 : ¬ (3 * 1278 + 2).Prime) (h2 : ¬ (3 * 1278 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1278 ∧ (6 * k + 7).Prime ∧ (3 * 1278 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 (h1 : ¬ (3 * 1279 + 2).Prime) (h2 : ¬ (3 * 1279 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1279 ∧ (6 * k + 7).Prime ∧ (3 * 1279 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 (h1 : ¬ (3 * 1280 + 2).Prime) (h2 : ¬ (3 * 1280 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1280 ∧ (6 * k + 7).Prime ∧ (3 * 1280 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 (h1 : ¬ (3 * 1281 + 2).Prime) (h2 : ¬ (3 * 1281 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1281 ∧ (6 * k + 7).Prime ∧ (3 * 1281 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 (h1 : ¬ (3 * 1282 + 2).Prime) (h2 : ¬ (3 * 1282 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1282 ∧ (6 * k + 7).Prime ∧ (3 * 1282 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1283 (h1 : ¬ (3 * 1283 + 2).Prime) (h2 : ¬ (3 * 1283 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1283 ∧ (6 * k + 7).Prime ∧ (3 * 1283 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1284 (h1 : ¬ (3 * 1284 + 2).Prime) (h2 : ¬ (3 * 1284 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1284 ∧ (6 * k + 7).Prime ∧ (3 * 1284 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 (h1 : ¬ (3 * 1285 + 2).Prime) (h2 : ¬ (3 * 1285 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1285 ∧ (6 * k + 7).Prime ∧ (3 * 1285 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 (h1 : ¬ (3 * 1286 + 2).Prime) (h2 : ¬ (3 * 1286 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1286 ∧ (6 * k + 7).Prime ∧ (3 * 1286 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1287 (h1 : ¬ (3 * 1287 + 2).Prime) (h2 : ¬ (3 * 1287 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1287 ∧ (6 * k + 7).Prime ∧ (3 * 1287 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1288 (h1 : ¬ (3 * 1288 + 2).Prime) (h2 : ¬ (3 * 1288 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1288 ∧ (6 * k + 7).Prime ∧ (3 * 1288 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 (h1 : ¬ (3 * 1289 + 2).Prime) (h2 : ¬ (3 * 1289 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1289 ∧ (6 * k + 7).Prime ∧ (3 * 1289 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 (h1 : ¬ (3 * 1290 + 2).Prime) (h2 : ¬ (3 * 1290 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1290 ∧ (6 * k + 7).Prime ∧ (3 * 1290 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 (h1 : ¬ (3 * 1291 + 2).Prime) (h2 : ¬ (3 * 1291 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1291 ∧ (6 * k + 7).Prime ∧ (3 * 1291 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 (h1 : ¬ (3 * 1292 + 2).Prime) (h2 : ¬ (3 * 1292 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1292 ∧ (6 * k + 7).Prime ∧ (3 * 1292 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1293 (h1 : ¬ (3 * 1293 + 2).Prime) (h2 : ¬ (3 * 1293 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1293 ∧ (6 * k + 7).Prime ∧ (3 * 1293 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1294 (h1 : ¬ (3 * 1294 + 2).Prime) (h2 : ¬ (3 * 1294 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1294 ∧ (6 * k + 7).Prime ∧ (3 * 1294 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 (h1 : ¬ (3 * 1295 + 2).Prime) (h2 : ¬ (3 * 1295 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1295 ∧ (6 * k + 7).Prime ∧ (3 * 1295 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 (h1 : ¬ (3 * 1296 + 2).Prime) (h2 : ¬ (3 * 1296 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1296 ∧ (6 * k + 7).Prime ∧ (3 * 1296 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 (h1 : ¬ (3 * 1297 + 2).Prime) (h2 : ¬ (3 * 1297 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1297 ∧ (6 * k + 7).Prime ∧ (3 * 1297 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 (h1 : ¬ (3 * 1298 + 2).Prime) (h2 : ¬ (3 * 1298 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1298 ∧ (6 * k + 7).Prime ∧ (3 * 1298 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 (h1 : ¬ (3 * 1299 + 2).Prime) (h2 : ¬ (3 * 1299 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1299 ∧ (6 * k + 7).Prime ∧ (3 * 1299 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 (h1 : ¬ (3 * 1300 + 2).Prime) (h2 : ¬ (3 * 1300 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1300 ∧ (6 * k + 7).Prime ∧ (3 * 1300 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 (h1 : ¬ (3 * 1301 + 2).Prime) (h2 : ¬ (3 * 1301 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1301 ∧ (6 * k + 7).Prime ∧ (3 * 1301 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 (h1 : ¬ (3 * 1302 + 2).Prime) (h2 : ¬ (3 * 1302 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1302 ∧ (6 * k + 7).Prime ∧ (3 * 1302 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1303 (h1 : ¬ (3 * 1303 + 2).Prime) (h2 : ¬ (3 * 1303 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1303 ∧ (6 * k + 7).Prime ∧ (3 * 1303 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1304 (h1 : ¬ (3 * 1304 + 2).Prime) (h2 : ¬ (3 * 1304 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1304 ∧ (6 * k + 7).Prime ∧ (3 * 1304 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1305 (h1 : ¬ (3 * 1305 + 2).Prime) (h2 : ¬ (3 * 1305 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1305 ∧ (6 * k + 7).Prime ∧ (3 * 1305 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1306 (h1 : ¬ (3 * 1306 + 2).Prime) (h2 : ¬ (3 * 1306 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1306 ∧ (6 * k + 7).Prime ∧ (3 * 1306 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1307 (h1 : ¬ (3 * 1307 + 2).Prime) (h2 : ¬ (3 * 1307 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1307 ∧ (6 * k + 7).Prime ∧ (3 * 1307 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1308 (h1 : ¬ (3 * 1308 + 2).Prime) (h2 : ¬ (3 * 1308 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1308 ∧ (6 * k + 7).Prime ∧ (3 * 1308 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1309 (h1 : ¬ (3 * 1309 + 2).Prime) (h2 : ¬ (3 * 1309 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1309 ∧ (6 * k + 7).Prime ∧ (3 * 1309 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1310 (h1 : ¬ (3 * 1310 + 2).Prime) (h2 : ¬ (3 * 1310 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1310 ∧ (6 * k + 7).Prime ∧ (3 * 1310 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 (h1 : ¬ (3 * 1311 + 2).Prime) (h2 : ¬ (3 * 1311 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1311 ∧ (6 * k + 7).Prime ∧ (3 * 1311 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 (h1 : ¬ (3 * 1312 + 2).Prime) (h2 : ¬ (3 * 1312 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1312 ∧ (6 * k + 7).Prime ∧ (3 * 1312 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 (h1 : ¬ (3 * 1313 + 2).Prime) (h2 : ¬ (3 * 1313 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1313 ∧ (6 * k + 7).Prime ∧ (3 * 1313 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 (h1 : ¬ (3 * 1314 + 2).Prime) (h2 : ¬ (3 * 1314 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1314 ∧ (6 * k + 7).Prime ∧ (3 * 1314 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1315 (h1 : ¬ (3 * 1315 + 2).Prime) (h2 : ¬ (3 * 1315 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1315 ∧ (6 * k + 7).Prime ∧ (3 * 1315 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1316 (h1 : ¬ (3 * 1316 + 2).Prime) (h2 : ¬ (3 * 1316 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1316 ∧ (6 * k + 7).Prime ∧ (3 * 1316 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 (h1 : ¬ (3 * 1317 + 2).Prime) (h2 : ¬ (3 * 1317 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1317 ∧ (6 * k + 7).Prime ∧ (3 * 1317 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 (h1 : ¬ (3 * 1318 + 2).Prime) (h2 : ¬ (3 * 1318 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1318 ∧ (6 * k + 7).Prime ∧ (3 * 1318 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 (h1 : ¬ (3 * 1319 + 2).Prime) (h2 : ¬ (3 * 1319 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1319 ∧ (6 * k + 7).Prime ∧ (3 * 1319 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 (h1 : ¬ (3 * 1320 + 2).Prime) (h2 : ¬ (3 * 1320 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1320 ∧ (6 * k + 7).Prime ∧ (3 * 1320 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 (h1 : ¬ (3 * 1321 + 2).Prime) (h2 : ¬ (3 * 1321 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1321 ∧ (6 * k + 7).Prime ∧ (3 * 1321 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1322 (h1 : ¬ (3 * 1322 + 2).Prime) (h2 : ¬ (3 * 1322 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1322 ∧ (6 * k + 7).Prime ∧ (3 * 1322 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 (h1 : ¬ (3 * 1323 + 2).Prime) (h2 : ¬ (3 * 1323 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1323 ∧ (6 * k + 7).Prime ∧ (3 * 1323 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1324 (h1 : ¬ (3 * 1324 + 2).Prime) (h2 : ¬ (3 * 1324 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1324 ∧ (6 * k + 7).Prime ∧ (3 * 1324 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 (h1 : ¬ (3 * 1325 + 2).Prime) (h2 : ¬ (3 * 1325 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1325 ∧ (6 * k + 7).Prime ∧ (3 * 1325 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1326 (h1 : ¬ (3 * 1326 + 2).Prime) (h2 : ¬ (3 * 1326 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1326 ∧ (6 * k + 7).Prime ∧ (3 * 1326 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1327 (h1 : ¬ (3 * 1327 + 2).Prime) (h2 : ¬ (3 * 1327 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1327 ∧ (6 * k + 7).Prime ∧ (3 * 1327 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 (h1 : ¬ (3 * 1328 + 2).Prime) (h2 : ¬ (3 * 1328 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1328 ∧ (6 * k + 7).Prime ∧ (3 * 1328 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1329 (h1 : ¬ (3 * 1329 + 2).Prime) (h2 : ¬ (3 * 1329 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1329 ∧ (6 * k + 7).Prime ∧ (3 * 1329 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1330 (h1 : ¬ (3 * 1330 + 2).Prime) (h2 : ¬ (3 * 1330 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1330 ∧ (6 * k + 7).Prime ∧ (3 * 1330 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 (h1 : ¬ (3 * 1331 + 2).Prime) (h2 : ¬ (3 * 1331 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1331 ∧ (6 * k + 7).Prime ∧ (3 * 1331 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1332 (h1 : ¬ (3 * 1332 + 2).Prime) (h2 : ¬ (3 * 1332 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1332 ∧ (6 * k + 7).Prime ∧ (3 * 1332 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1333 (h1 : ¬ (3 * 1333 + 2).Prime) (h2 : ¬ (3 * 1333 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1333 ∧ (6 * k + 7).Prime ∧ (3 * 1333 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1334 (h1 : ¬ (3 * 1334 + 2).Prime) (h2 : ¬ (3 * 1334 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1334 ∧ (6 * k + 7).Prime ∧ (3 * 1334 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1335 (h1 : ¬ (3 * 1335 + 2).Prime) (h2 : ¬ (3 * 1335 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1335 ∧ (6 * k + 7).Prime ∧ (3 * 1335 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1336 (h1 : ¬ (3 * 1336 + 2).Prime) (h2 : ¬ (3 * 1336 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1336 ∧ (6 * k + 7).Prime ∧ (3 * 1336 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1337 (h1 : ¬ (3 * 1337 + 2).Prime) (h2 : ¬ (3 * 1337 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1337 ∧ (6 * k + 7).Prime ∧ (3 * 1337 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1338 (h1 : ¬ (3 * 1338 + 2).Prime) (h2 : ¬ (3 * 1338 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1338 ∧ (6 * k + 7).Prime ∧ (3 * 1338 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1339 (h1 : ¬ (3 * 1339 + 2).Prime) (h2 : ¬ (3 * 1339 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1339 ∧ (6 * k + 7).Prime ∧ (3 * 1339 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1340 (h1 : ¬ (3 * 1340 + 2).Prime) (h2 : ¬ (3 * 1340 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1340 ∧ (6 * k + 7).Prime ∧ (3 * 1340 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 (h1 : ¬ (3 * 1341 + 2).Prime) (h2 : ¬ (3 * 1341 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1341 ∧ (6 * k + 7).Prime ∧ (3 * 1341 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1342 (h1 : ¬ (3 * 1342 + 2).Prime) (h2 : ¬ (3 * 1342 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1342 ∧ (6 * k + 7).Prime ∧ (3 * 1342 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1343 (h1 : ¬ (3 * 1343 + 2).Prime) (h2 : ¬ (3 * 1343 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1343 ∧ (6 * k + 7).Prime ∧ (3 * 1343 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 (h1 : ¬ (3 * 1344 + 2).Prime) (h2 : ¬ (3 * 1344 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1344 ∧ (6 * k + 7).Prime ∧ (3 * 1344 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 (h1 : ¬ (3 * 1345 + 2).Prime) (h2 : ¬ (3 * 1345 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1345 ∧ (6 * k + 7).Prime ∧ (3 * 1345 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1346 (h1 : ¬ (3 * 1346 + 2).Prime) (h2 : ¬ (3 * 1346 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1346 ∧ (6 * k + 7).Prime ∧ (3 * 1346 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 (h1 : ¬ (3 * 1347 + 2).Prime) (h2 : ¬ (3 * 1347 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1347 ∧ (6 * k + 7).Prime ∧ (3 * 1347 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1348 (h1 : ¬ (3 * 1348 + 2).Prime) (h2 : ¬ (3 * 1348 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1348 ∧ (6 * k + 7).Prime ∧ (3 * 1348 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1349 (h1 : ¬ (3 * 1349 + 2).Prime) (h2 : ¬ (3 * 1349 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1349 ∧ (6 * k + 7).Prime ∧ (3 * 1349 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1350 (h1 : ¬ (3 * 1350 + 2).Prime) (h2 : ¬ (3 * 1350 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1350 ∧ (6 * k + 7).Prime ∧ (3 * 1350 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1351 (h1 : ¬ (3 * 1351 + 2).Prime) (h2 : ¬ (3 * 1351 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1351 ∧ (6 * k + 7).Prime ∧ (3 * 1351 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 (h1 : ¬ (3 * 1352 + 2).Prime) (h2 : ¬ (3 * 1352 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1352 ∧ (6 * k + 7).Prime ∧ (3 * 1352 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1353 (h1 : ¬ (3 * 1353 + 2).Prime) (h2 : ¬ (3 * 1353 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1353 ∧ (6 * k + 7).Prime ∧ (3 * 1353 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 (h1 : ¬ (3 * 1354 + 2).Prime) (h2 : ¬ (3 * 1354 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1354 ∧ (6 * k + 7).Prime ∧ (3 * 1354 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1355 (h1 : ¬ (3 * 1355 + 2).Prime) (h2 : ¬ (3 * 1355 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1355 ∧ (6 * k + 7).Prime ∧ (3 * 1355 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 (h1 : ¬ (3 * 1356 + 2).Prime) (h2 : ¬ (3 * 1356 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1356 ∧ (6 * k + 7).Prime ∧ (3 * 1356 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1357 (h1 : ¬ (3 * 1357 + 2).Prime) (h2 : ¬ (3 * 1357 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1357 ∧ (6 * k + 7).Prime ∧ (3 * 1357 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1358 (h1 : ¬ (3 * 1358 + 2).Prime) (h2 : ¬ (3 * 1358 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1358 ∧ (6 * k + 7).Prime ∧ (3 * 1358 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1359 (h1 : ¬ (3 * 1359 + 2).Prime) (h2 : ¬ (3 * 1359 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1359 ∧ (6 * k + 7).Prime ∧ (3 * 1359 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1360 (h1 : ¬ (3 * 1360 + 2).Prime) (h2 : ¬ (3 * 1360 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1360 ∧ (6 * k + 7).Prime ∧ (3 * 1360 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1361 (h1 : ¬ (3 * 1361 + 2).Prime) (h2 : ¬ (3 * 1361 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1361 ∧ (6 * k + 7).Prime ∧ (3 * 1361 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨62, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 (h1 : ¬ (3 * 1362 + 2).Prime) (h2 : ¬ (3 * 1362 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1362 ∧ (6 * k + 7).Prime ∧ (3 * 1362 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1363 (h1 : ¬ (3 * 1363 + 2).Prime) (h2 : ¬ (3 * 1363 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1363 ∧ (6 * k + 7).Prime ∧ (3 * 1363 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1364 (h1 : ¬ (3 * 1364 + 2).Prime) (h2 : ¬ (3 * 1364 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1364 ∧ (6 * k + 7).Prime ∧ (3 * 1364 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1365 (h1 : ¬ (3 * 1365 + 2).Prime) (h2 : ¬ (3 * 1365 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1365 ∧ (6 * k + 7).Prime ∧ (3 * 1365 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 (h1 : ¬ (3 * 1366 + 2).Prime) (h2 : ¬ (3 * 1366 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1366 ∧ (6 * k + 7).Prime ∧ (3 * 1366 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1367 (h1 : ¬ (3 * 1367 + 2).Prime) (h2 : ¬ (3 * 1367 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1367 ∧ (6 * k + 7).Prime ∧ (3 * 1367 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 (h1 : ¬ (3 * 1368 + 2).Prime) (h2 : ¬ (3 * 1368 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1368 ∧ (6 * k + 7).Prime ∧ (3 * 1368 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1369 (h1 : ¬ (3 * 1369 + 2).Prime) (h2 : ¬ (3 * 1369 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1369 ∧ (6 * k + 7).Prime ∧ (3 * 1369 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1370 (h1 : ¬ (3 * 1370 + 2).Prime) (h2 : ¬ (3 * 1370 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1370 ∧ (6 * k + 7).Prime ∧ (3 * 1370 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1371 (h1 : ¬ (3 * 1371 + 2).Prime) (h2 : ¬ (3 * 1371 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1371 ∧ (6 * k + 7).Prime ∧ (3 * 1371 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1372 (h1 : ¬ (3 * 1372 + 2).Prime) (h2 : ¬ (3 * 1372 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1372 ∧ (6 * k + 7).Prime ∧ (3 * 1372 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1373 (h1 : ¬ (3 * 1373 + 2).Prime) (h2 : ¬ (3 * 1373 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1373 ∧ (6 * k + 7).Prime ∧ (3 * 1373 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 (h1 : ¬ (3 * 1374 + 2).Prime) (h2 : ¬ (3 * 1374 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1374 ∧ (6 * k + 7).Prime ∧ (3 * 1374 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1375 (h1 : ¬ (3 * 1375 + 2).Prime) (h2 : ¬ (3 * 1375 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1375 ∧ (6 * k + 7).Prime ∧ (3 * 1375 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1376 (h1 : ¬ (3 * 1376 + 2).Prime) (h2 : ¬ (3 * 1376 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1376 ∧ (6 * k + 7).Prime ∧ (3 * 1376 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1377 (h1 : ¬ (3 * 1377 + 2).Prime) (h2 : ¬ (3 * 1377 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1377 ∧ (6 * k + 7).Prime ∧ (3 * 1377 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1378 (h1 : ¬ (3 * 1378 + 2).Prime) (h2 : ¬ (3 * 1378 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1378 ∧ (6 * k + 7).Prime ∧ (3 * 1378 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1379 (h1 : ¬ (3 * 1379 + 2).Prime) (h2 : ¬ (3 * 1379 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1379 ∧ (6 * k + 7).Prime ∧ (3 * 1379 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1380 (h1 : ¬ (3 * 1380 + 2).Prime) (h2 : ¬ (3 * 1380 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1380 ∧ (6 * k + 7).Prime ∧ (3 * 1380 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1381 (h1 : ¬ (3 * 1381 + 2).Prime) (h2 : ¬ (3 * 1381 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1381 ∧ (6 * k + 7).Prime ∧ (3 * 1381 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 (h1 : ¬ (3 * 1382 + 2).Prime) (h2 : ¬ (3 * 1382 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1382 ∧ (6 * k + 7).Prime ∧ (3 * 1382 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1233_1257 (m : ℕ) (hlo : 1233 ≤ m) (hhi : m ≤ 1257) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
private theorem block_1258_1282 (m : ℕ) (hlo : 1258 ≤ m) (hhi : m ≤ 1282) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
private theorem block_1283_1307 (m : ℕ) (hlo : 1283 ≤ m) (hhi : m ≤ 1307) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
private theorem block_1308_1332 (m : ℕ) (hlo : 1308 ≤ m) (hhi : m ≤ 1332) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
private theorem block_1333_1357 (m : ℕ) (hlo : 1333 ≤ m) (hhi : m ≤ 1357) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
private theorem block_1358_1382 (m : ℕ) (hlo : 1358 ≤ m) (hhi : m ≤ 1382) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
  · exact exists_1371 h0 h1
  · exact exists_1372 h0 h1
  · exact exists_1373 h0 h1
  · exact exists_1374 h0 h1
  · exact exists_1375 h0 h1
  · exact exists_1376 h0 h1
  · exact exists_1377 h0 h1
  · exact exists_1378 h0 h1
  · exact exists_1379 h0 h1
  · exact exists_1380 h0 h1
  · exact exists_1381 h0 h1
  · exact exists_1382 h0 h1

private theorem of_range (m : ℕ) (hlo : 1233 ≤ m) (hN : m ≤ 1382) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  rcases Nat.lt_or_ge m 1258 with h1258 | h1258
  · exact block_1233_1257 m hlo (Nat.lt_succ_iff.mp h1258) h0 h1
  rcases Nat.lt_or_ge m 1283 with h1283 | h1283
  · exact block_1258_1282 m h1258 (Nat.lt_succ_iff.mp h1283) h0 h1
  rcases Nat.lt_or_ge m 1308 with h1308 | h1308
  · exact block_1283_1307 m h1283 (Nat.lt_succ_iff.mp h1308) h0 h1
  rcases Nat.lt_or_ge m 1333 with h1333 | h1333
  · exact block_1308_1332 m h1308 (Nat.lt_succ_iff.mp h1333) h0 h1
  rcases Nat.lt_or_ge m 1358 with h1358 | h1358
  · exact block_1333_1357 m h1333 (Nat.lt_succ_iff.mp h1358) h0 h1
  exact block_1358_1382 m h1358 hN h0 h1

def H1 : Prop := ∀ m : ℕ, 1232 < m → m ≤ 1382 → ¬ (3 * m + 2).Prime → ¬ (3 * m + 5).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime

def H2 : Prop := ∀ m : ℕ, 1382 < m → ¬ (3 * m + 2).Prime → ¬ (3 * m + 5).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1
  have hl : 1233 ≤ m := by omega
  exact of_range m hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0 a1
  by_cases hle : m ≤ 1382
  · exact h1 m hlo hle a0 a1
  · exact h2 m (by omega) a0 a1

end OMA.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
