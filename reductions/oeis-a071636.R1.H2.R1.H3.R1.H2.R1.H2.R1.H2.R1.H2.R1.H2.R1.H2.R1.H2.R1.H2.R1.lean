import OMAReductions.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a071636.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1361 (cases in [1212, 1361]). -/

namespace OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1212 : ∃ a ≤ 1212, (24 * a + 17).Prime ∧ (24 * (1212 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 : ∃ a ≤ 1213, (24 * a + 17).Prime ∧ (24 * (1213 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 : ∃ a ≤ 1214, (24 * a + 17).Prime ∧ (24 * (1214 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 : ∃ a ≤ 1215, (24 * a + 17).Prime ∧ (24 * (1215 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 : ∃ a ≤ 1216, (24 * a + 17).Prime ∧ (24 * (1216 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 : ∃ a ≤ 1217, (24 * a + 17).Prime ∧ (24 * (1217 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 : ∃ a ≤ 1218, (24 * a + 17).Prime ∧ (24 * (1218 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 : ∃ a ≤ 1219, (24 * a + 17).Prime ∧ (24 * (1219 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 : ∃ a ≤ 1220, (24 * a + 17).Prime ∧ (24 * (1220 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 : ∃ a ≤ 1221, (24 * a + 17).Prime ∧ (24 * (1221 - a) + 5).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 : ∃ a ≤ 1222, (24 * a + 17).Prime ∧ (24 * (1222 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 : ∃ a ≤ 1223, (24 * a + 17).Prime ∧ (24 * (1223 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 : ∃ a ≤ 1224, (24 * a + 17).Prime ∧ (24 * (1224 - a) + 5).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 : ∃ a ≤ 1225, (24 * a + 17).Prime ∧ (24 * (1225 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 : ∃ a ≤ 1226, (24 * a + 17).Prime ∧ (24 * (1226 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 : ∃ a ≤ 1227, (24 * a + 17).Prime ∧ (24 * (1227 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 : ∃ a ≤ 1228, (24 * a + 17).Prime ∧ (24 * (1228 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 : ∃ a ≤ 1229, (24 * a + 17).Prime ∧ (24 * (1229 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 : ∃ a ≤ 1230, (24 * a + 17).Prime ∧ (24 * (1230 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 : ∃ a ≤ 1231, (24 * a + 17).Prime ∧ (24 * (1231 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 : ∃ a ≤ 1232, (24 * a + 17).Prime ∧ (24 * (1232 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 : ∃ a ≤ 1233, (24 * a + 17).Prime ∧ (24 * (1233 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 : ∃ a ≤ 1234, (24 * a + 17).Prime ∧ (24 * (1234 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 : ∃ a ≤ 1235, (24 * a + 17).Prime ∧ (24 * (1235 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 : ∃ a ≤ 1236, (24 * a + 17).Prime ∧ (24 * (1236 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 : ∃ a ≤ 1237, (24 * a + 17).Prime ∧ (24 * (1237 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 : ∃ a ≤ 1238, (24 * a + 17).Prime ∧ (24 * (1238 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 : ∃ a ≤ 1239, (24 * a + 17).Prime ∧ (24 * (1239 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 : ∃ a ≤ 1240, (24 * a + 17).Prime ∧ (24 * (1240 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 : ∃ a ≤ 1241, (24 * a + 17).Prime ∧ (24 * (1241 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 : ∃ a ≤ 1242, (24 * a + 17).Prime ∧ (24 * (1242 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 : ∃ a ≤ 1243, (24 * a + 17).Prime ∧ (24 * (1243 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 : ∃ a ≤ 1244, (24 * a + 17).Prime ∧ (24 * (1244 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 : ∃ a ≤ 1245, (24 * a + 17).Prime ∧ (24 * (1245 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 : ∃ a ≤ 1246, (24 * a + 17).Prime ∧ (24 * (1246 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 : ∃ a ≤ 1247, (24 * a + 17).Prime ∧ (24 * (1247 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 : ∃ a ≤ 1248, (24 * a + 17).Prime ∧ (24 * (1248 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 : ∃ a ≤ 1249, (24 * a + 17).Prime ∧ (24 * (1249 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 : ∃ a ≤ 1250, (24 * a + 17).Prime ∧ (24 * (1250 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 : ∃ a ≤ 1251, (24 * a + 17).Prime ∧ (24 * (1251 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 : ∃ a ≤ 1252, (24 * a + 17).Prime ∧ (24 * (1252 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 : ∃ a ≤ 1253, (24 * a + 17).Prime ∧ (24 * (1253 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 : ∃ a ≤ 1254, (24 * a + 17).Prime ∧ (24 * (1254 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 : ∃ a ≤ 1255, (24 * a + 17).Prime ∧ (24 * (1255 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 : ∃ a ≤ 1256, (24 * a + 17).Prime ∧ (24 * (1256 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 : ∃ a ≤ 1257, (24 * a + 17).Prime ∧ (24 * (1257 - a) + 5).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 : ∃ a ≤ 1258, (24 * a + 17).Prime ∧ (24 * (1258 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 : ∃ a ≤ 1259, (24 * a + 17).Prime ∧ (24 * (1259 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 : ∃ a ≤ 1260, (24 * a + 17).Prime ∧ (24 * (1260 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 : ∃ a ≤ 1261, (24 * a + 17).Prime ∧ (24 * (1261 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 : ∃ a ≤ 1262, (24 * a + 17).Prime ∧ (24 * (1262 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 : ∃ a ≤ 1263, (24 * a + 17).Prime ∧ (24 * (1263 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 : ∃ a ≤ 1264, (24 * a + 17).Prime ∧ (24 * (1264 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 : ∃ a ≤ 1265, (24 * a + 17).Prime ∧ (24 * (1265 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 : ∃ a ≤ 1266, (24 * a + 17).Prime ∧ (24 * (1266 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 : ∃ a ≤ 1267, (24 * a + 17).Prime ∧ (24 * (1267 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 : ∃ a ≤ 1268, (24 * a + 17).Prime ∧ (24 * (1268 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 : ∃ a ≤ 1269, (24 * a + 17).Prime ∧ (24 * (1269 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 : ∃ a ≤ 1270, (24 * a + 17).Prime ∧ (24 * (1270 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 : ∃ a ≤ 1271, (24 * a + 17).Prime ∧ (24 * (1271 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 : ∃ a ≤ 1272, (24 * a + 17).Prime ∧ (24 * (1272 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 : ∃ a ≤ 1273, (24 * a + 17).Prime ∧ (24 * (1273 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 : ∃ a ≤ 1274, (24 * a + 17).Prime ∧ (24 * (1274 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 : ∃ a ≤ 1275, (24 * a + 17).Prime ∧ (24 * (1275 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 : ∃ a ≤ 1276, (24 * a + 17).Prime ∧ (24 * (1276 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 : ∃ a ≤ 1277, (24 * a + 17).Prime ∧ (24 * (1277 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 : ∃ a ≤ 1278, (24 * a + 17).Prime ∧ (24 * (1278 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 : ∃ a ≤ 1279, (24 * a + 17).Prime ∧ (24 * (1279 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 : ∃ a ≤ 1280, (24 * a + 17).Prime ∧ (24 * (1280 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 : ∃ a ≤ 1281, (24 * a + 17).Prime ∧ (24 * (1281 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 : ∃ a ≤ 1282, (24 * a + 17).Prime ∧ (24 * (1282 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 : ∃ a ≤ 1283, (24 * a + 17).Prime ∧ (24 * (1283 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 : ∃ a ≤ 1284, (24 * a + 17).Prime ∧ (24 * (1284 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 : ∃ a ≤ 1285, (24 * a + 17).Prime ∧ (24 * (1285 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 : ∃ a ≤ 1286, (24 * a + 17).Prime ∧ (24 * (1286 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 : ∃ a ≤ 1287, (24 * a + 17).Prime ∧ (24 * (1287 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 : ∃ a ≤ 1288, (24 * a + 17).Prime ∧ (24 * (1288 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 : ∃ a ≤ 1289, (24 * a + 17).Prime ∧ (24 * (1289 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 : ∃ a ≤ 1290, (24 * a + 17).Prime ∧ (24 * (1290 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 : ∃ a ≤ 1291, (24 * a + 17).Prime ∧ (24 * (1291 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 : ∃ a ≤ 1292, (24 * a + 17).Prime ∧ (24 * (1292 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 : ∃ a ≤ 1293, (24 * a + 17).Prime ∧ (24 * (1293 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 : ∃ a ≤ 1294, (24 * a + 17).Prime ∧ (24 * (1294 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 : ∃ a ≤ 1295, (24 * a + 17).Prime ∧ (24 * (1295 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 : ∃ a ≤ 1296, (24 * a + 17).Prime ∧ (24 * (1296 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 : ∃ a ≤ 1297, (24 * a + 17).Prime ∧ (24 * (1297 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 : ∃ a ≤ 1298, (24 * a + 17).Prime ∧ (24 * (1298 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 : ∃ a ≤ 1299, (24 * a + 17).Prime ∧ (24 * (1299 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 : ∃ a ≤ 1300, (24 * a + 17).Prime ∧ (24 * (1300 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 : ∃ a ≤ 1301, (24 * a + 17).Prime ∧ (24 * (1301 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 : ∃ a ≤ 1302, (24 * a + 17).Prime ∧ (24 * (1302 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 : ∃ a ≤ 1303, (24 * a + 17).Prime ∧ (24 * (1303 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 : ∃ a ≤ 1304, (24 * a + 17).Prime ∧ (24 * (1304 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 : ∃ a ≤ 1305, (24 * a + 17).Prime ∧ (24 * (1305 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 : ∃ a ≤ 1306, (24 * a + 17).Prime ∧ (24 * (1306 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 : ∃ a ≤ 1307, (24 * a + 17).Prime ∧ (24 * (1307 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 : ∃ a ≤ 1308, (24 * a + 17).Prime ∧ (24 * (1308 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 : ∃ a ≤ 1309, (24 * a + 17).Prime ∧ (24 * (1309 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 : ∃ a ≤ 1310, (24 * a + 17).Prime ∧ (24 * (1310 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 : ∃ a ≤ 1311, (24 * a + 17).Prime ∧ (24 * (1311 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 : ∃ a ≤ 1312, (24 * a + 17).Prime ∧ (24 * (1312 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 : ∃ a ≤ 1313, (24 * a + 17).Prime ∧ (24 * (1313 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 : ∃ a ≤ 1314, (24 * a + 17).Prime ∧ (24 * (1314 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 : ∃ a ≤ 1315, (24 * a + 17).Prime ∧ (24 * (1315 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 : ∃ a ≤ 1316, (24 * a + 17).Prime ∧ (24 * (1316 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 : ∃ a ≤ 1317, (24 * a + 17).Prime ∧ (24 * (1317 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 : ∃ a ≤ 1318, (24 * a + 17).Prime ∧ (24 * (1318 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 : ∃ a ≤ 1319, (24 * a + 17).Prime ∧ (24 * (1319 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 : ∃ a ≤ 1320, (24 * a + 17).Prime ∧ (24 * (1320 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 : ∃ a ≤ 1321, (24 * a + 17).Prime ∧ (24 * (1321 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1322 : ∃ a ≤ 1322, (24 * a + 17).Prime ∧ (24 * (1322 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 : ∃ a ≤ 1323, (24 * a + 17).Prime ∧ (24 * (1323 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1324 : ∃ a ≤ 1324, (24 * a + 17).Prime ∧ (24 * (1324 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 : ∃ a ≤ 1325, (24 * a + 17).Prime ∧ (24 * (1325 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1326 : ∃ a ≤ 1326, (24 * a + 17).Prime ∧ (24 * (1326 - a) + 5).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1327 : ∃ a ≤ 1327, (24 * a + 17).Prime ∧ (24 * (1327 - a) + 5).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 : ∃ a ≤ 1328, (24 * a + 17).Prime ∧ (24 * (1328 - a) + 5).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 : ∃ a ≤ 1329, (24 * a + 17).Prime ∧ (24 * (1329 - a) + 5).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1330 : ∃ a ≤ 1330, (24 * a + 17).Prime ∧ (24 * (1330 - a) + 5).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 : ∃ a ≤ 1331, (24 * a + 17).Prime ∧ (24 * (1331 - a) + 5).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1332 : ∃ a ≤ 1332, (24 * a + 17).Prime ∧ (24 * (1332 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 : ∃ a ≤ 1333, (24 * a + 17).Prime ∧ (24 * (1333 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1334 : ∃ a ≤ 1334, (24 * a + 17).Prime ∧ (24 * (1334 - a) + 5).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1335 : ∃ a ≤ 1335, (24 * a + 17).Prime ∧ (24 * (1335 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1336 : ∃ a ≤ 1336, (24 * a + 17).Prime ∧ (24 * (1336 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 : ∃ a ≤ 1337, (24 * a + 17).Prime ∧ (24 * (1337 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1338 : ∃ a ≤ 1338, (24 * a + 17).Prime ∧ (24 * (1338 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 : ∃ a ≤ 1339, (24 * a + 17).Prime ∧ (24 * (1339 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1340 : ∃ a ≤ 1340, (24 * a + 17).Prime ∧ (24 * (1340 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 : ∃ a ≤ 1341, (24 * a + 17).Prime ∧ (24 * (1341 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1342 : ∃ a ≤ 1342, (24 * a + 17).Prime ∧ (24 * (1342 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1343 : ∃ a ≤ 1343, (24 * a + 17).Prime ∧ (24 * (1343 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 : ∃ a ≤ 1344, (24 * a + 17).Prime ∧ (24 * (1344 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 : ∃ a ≤ 1345, (24 * a + 17).Prime ∧ (24 * (1345 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1346 : ∃ a ≤ 1346, (24 * a + 17).Prime ∧ (24 * (1346 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 : ∃ a ≤ 1347, (24 * a + 17).Prime ∧ (24 * (1347 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1348 : ∃ a ≤ 1348, (24 * a + 17).Prime ∧ (24 * (1348 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 : ∃ a ≤ 1349, (24 * a + 17).Prime ∧ (24 * (1349 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1350 : ∃ a ≤ 1350, (24 * a + 17).Prime ∧ (24 * (1350 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1351 : ∃ a ≤ 1351, (24 * a + 17).Prime ∧ (24 * (1351 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 : ∃ a ≤ 1352, (24 * a + 17).Prime ∧ (24 * (1352 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1353 : ∃ a ≤ 1353, (24 * a + 17).Prime ∧ (24 * (1353 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 : ∃ a ≤ 1354, (24 * a + 17).Prime ∧ (24 * (1354 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1355 : ∃ a ≤ 1355, (24 * a + 17).Prime ∧ (24 * (1355 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 : ∃ a ≤ 1356, (24 * a + 17).Prime ∧ (24 * (1356 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1357 : ∃ a ≤ 1357, (24 * a + 17).Prime ∧ (24 * (1357 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 : ∃ a ≤ 1358, (24 * a + 17).Prime ∧ (24 * (1358 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1359 : ∃ a ≤ 1359, (24 * a + 17).Prime ∧ (24 * (1359 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1360 : ∃ a ≤ 1360, (24 * a + 17).Prime ∧ (24 * (1360 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1361 : ∃ a ≤ 1361, (24 * a + 17).Prime ∧ (24 * (1361 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩

private theorem block_1212_1236 (k : ℕ) (hlo : 1212 ≤ k) (hhi : k ≤ 1236) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
  · exact exists_1212
  · exact exists_1213
  · exact exists_1214
  · exact exists_1215
  · exact exists_1216
  · exact exists_1217
  · exact exists_1218
  · exact exists_1219
  · exact exists_1220
  · exact exists_1221
  · exact exists_1222
  · exact exists_1223
  · exact exists_1224
  · exact exists_1225
  · exact exists_1226
  · exact exists_1227
  · exact exists_1228
  · exact exists_1229
  · exact exists_1230
  · exact exists_1231
  · exact exists_1232
  · exact exists_1233
  · exact exists_1234
  · exact exists_1235
  · exact exists_1236
private theorem block_1237_1261 (k : ℕ) (hlo : 1237 ≤ k) (hhi : k ≤ 1261) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
  · exact exists_1237
  · exact exists_1238
  · exact exists_1239
  · exact exists_1240
  · exact exists_1241
  · exact exists_1242
  · exact exists_1243
  · exact exists_1244
  · exact exists_1245
  · exact exists_1246
  · exact exists_1247
  · exact exists_1248
  · exact exists_1249
  · exact exists_1250
  · exact exists_1251
  · exact exists_1252
  · exact exists_1253
  · exact exists_1254
  · exact exists_1255
  · exact exists_1256
  · exact exists_1257
  · exact exists_1258
  · exact exists_1259
  · exact exists_1260
  · exact exists_1261
private theorem block_1262_1286 (k : ℕ) (hlo : 1262 ≤ k) (hhi : k ≤ 1286) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
  · exact exists_1262
  · exact exists_1263
  · exact exists_1264
  · exact exists_1265
  · exact exists_1266
  · exact exists_1267
  · exact exists_1268
  · exact exists_1269
  · exact exists_1270
  · exact exists_1271
  · exact exists_1272
  · exact exists_1273
  · exact exists_1274
  · exact exists_1275
  · exact exists_1276
  · exact exists_1277
  · exact exists_1278
  · exact exists_1279
  · exact exists_1280
  · exact exists_1281
  · exact exists_1282
  · exact exists_1283
  · exact exists_1284
  · exact exists_1285
  · exact exists_1286
private theorem block_1287_1311 (k : ℕ) (hlo : 1287 ≤ k) (hhi : k ≤ 1311) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
  · exact exists_1287
  · exact exists_1288
  · exact exists_1289
  · exact exists_1290
  · exact exists_1291
  · exact exists_1292
  · exact exists_1293
  · exact exists_1294
  · exact exists_1295
  · exact exists_1296
  · exact exists_1297
  · exact exists_1298
  · exact exists_1299
  · exact exists_1300
  · exact exists_1301
  · exact exists_1302
  · exact exists_1303
  · exact exists_1304
  · exact exists_1305
  · exact exists_1306
  · exact exists_1307
  · exact exists_1308
  · exact exists_1309
  · exact exists_1310
  · exact exists_1311
private theorem block_1312_1336 (k : ℕ) (hlo : 1312 ≤ k) (hhi : k ≤ 1336) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
  · exact exists_1312
  · exact exists_1313
  · exact exists_1314
  · exact exists_1315
  · exact exists_1316
  · exact exists_1317
  · exact exists_1318
  · exact exists_1319
  · exact exists_1320
  · exact exists_1321
  · exact exists_1322
  · exact exists_1323
  · exact exists_1324
  · exact exists_1325
  · exact exists_1326
  · exact exists_1327
  · exact exists_1328
  · exact exists_1329
  · exact exists_1330
  · exact exists_1331
  · exact exists_1332
  · exact exists_1333
  · exact exists_1334
  · exact exists_1335
  · exact exists_1336
private theorem block_1337_1361 (k : ℕ) (hlo : 1337 ≤ k) (hhi : k ≤ 1361) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
  · exact exists_1337
  · exact exists_1338
  · exact exists_1339
  · exact exists_1340
  · exact exists_1341
  · exact exists_1342
  · exact exists_1343
  · exact exists_1344
  · exact exists_1345
  · exact exists_1346
  · exact exists_1347
  · exact exists_1348
  · exact exists_1349
  · exact exists_1350
  · exact exists_1351
  · exact exists_1352
  · exact exists_1353
  · exact exists_1354
  · exact exists_1355
  · exact exists_1356
  · exact exists_1357
  · exact exists_1358
  · exact exists_1359
  · exact exists_1360
  · exact exists_1361

private theorem of_range (k : ℕ) (hlo : 1212 ≤ k) (hN : k ≤ 1361) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  rcases Nat.lt_or_ge k 1237 with h1237 | h1237
  · exact block_1212_1236 k hlo (Nat.lt_succ_iff.mp h1237)
  rcases Nat.lt_or_ge k 1262 with h1262 | h1262
  · exact block_1237_1261 k h1237 (Nat.lt_succ_iff.mp h1262)
  rcases Nat.lt_or_ge k 1287 with h1287 | h1287
  · exact block_1262_1286 k h1262 (Nat.lt_succ_iff.mp h1287)
  rcases Nat.lt_or_ge k 1312 with h1312 | h1312
  · exact block_1287_1311 k h1287 (Nat.lt_succ_iff.mp h1312)
  rcases Nat.lt_or_ge k 1337 with h1337 | h1337
  · exact block_1312_1336 k h1312 (Nat.lt_succ_iff.mp h1337)
  exact block_1337_1361 k h1337 hN

def H1 : Prop := ∀ k : ℕ, 1211 < k → k ≤ 1361 → ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime

def H2 : Prop := ∀ k : ℕ, 1361 < k → ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1212 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1361
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
