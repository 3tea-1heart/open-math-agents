import OMAReductions.R_oeis_a256558_R1_H1_R1

-- Step oeis-a256558.R1.H1.R1.H1: explicit prime p and k for each composite n in (1000, 2000] with n - 1 composite (computer search).

theorem OMA.solution : OMA.R_oeis_a256558_R1_H1_R1.H1 := by
  intro n h1 h2 hp hp1
  interval_cases n
  · exact ⟨991, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨997, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, 22, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨997, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, 12, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨997, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, 42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1010 - 1) by norm_num) hp1
  · exact ⟨997, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1009, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1014 - 1) by norm_num) hp1
  · exact ⟨997, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1013, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨941, 17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1013, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1020 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1022 - 1) by norm_num) hp1
  · exact ⟨1013, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1021, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, 23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1021, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1013, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1021, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1019, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨997, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1032 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1034 - 1) by norm_num) hp1
  · exact ⟨1021, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1033, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1019, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1033, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1040 - 1) by norm_num) hp1
  · exact ⟨1031, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1039, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1033, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1039, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1031, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1039, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1033, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1021, 10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1050 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1052 - 1) by norm_num) hp1
  · exact ⟨1039, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1051, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1033, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1051, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1039, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1051, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1049, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1033, 10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1062 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1064 - 1) by norm_num) hp1
  · exact ⟨1051, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1063, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1049, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1063, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1070 - 1) by norm_num) hp1
  · exact ⟨1061, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1069, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1063, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1069, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1061, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1069, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1063, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1051, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1069, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, 28, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1063, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1049, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1069, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1051, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1063, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1088 - 1) by norm_num) hp1
  · exact ⟨1021, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1087, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1092 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1094 - 1) by norm_num) hp1
  · exact ⟨1019, 17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1093, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1098 - 1) by norm_num) hp1
  · exact ⟨1039, 15, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1097, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1091, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1097, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1104 - 1) by norm_num) hp1
  · exact ⟨1091, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1103, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1097, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1103, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1110 - 1) by norm_num) hp1
  · exact ⟨1097, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1109, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1103, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1109, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1097, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1109, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1118 - 1) by norm_num) hp1
  · exact ⟨1109, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1117, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1103, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1117, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1124 - 1) by norm_num) hp1
  · exact ⟨1103, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1123, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1117, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1123, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1130 - 1) by norm_num) hp1
  · exact ⟨1117, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1129, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1123, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1129, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1117, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1129, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1123, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1093, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1129, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, 28, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1123, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1109, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1129, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1117, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1123, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1061, 18, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1129, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1109, 12, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1097, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1123, 10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1152 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1154 - 1) by norm_num) hp1
  · exact ⟨1103, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1153, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1097, 15, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1153, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1091, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1153, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1151, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1129, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1164 - 1) by norm_num) hp1
  · exact ⟨1151, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1163, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1153, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1163, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1151, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1163, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1172 - 1) by norm_num) hp1
  · exact ⟨1163, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1171, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1153, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1171, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1163, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1171, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1103, 17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1153, 10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1182 - 1) by norm_num) hp1
  · exact ⟨1123, 15, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1181, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1171, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1181, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1188 - 1) by norm_num) hp1
  · exact ⟨1171, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1187, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1181, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1187, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1194 - 1) by norm_num) hp1
  · exact ⟨1181, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1193, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1187, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1193, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1181, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1193, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1202 - 1) by norm_num) hp1
  · exact ⟨1193, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1201, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1187, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1201, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1193, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1201, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1187, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1171, 12, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1201, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1117, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1214 - 1) by norm_num) hp1
  · exact ⟨1201, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1213, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1218 - 1) by norm_num) hp1
  · exact ⟨1201, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1217, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1153, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1217, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1224 - 1) by norm_num) hp1
  · exact ⟨1087, 23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1223, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1217, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1223, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1230 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1232 - 1) by norm_num) hp1
  · exact ⟨1223, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1231, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1217, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1231, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1238 - 1) by norm_num) hp1
  · exact ⟨1229, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1237, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1231, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1237, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1229, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1237, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1231, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1213, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1237, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1163, 18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1250 - 1) by norm_num) hp1
  · exact ⟨1237, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1231, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1237, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1181, 17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1231, 10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1260 - 1) by norm_num) hp1
  · exact ⟨1201, 15, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1259, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1259, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1213, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1259, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1229, 12, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1259, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1237, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1187, 18, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1259, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1229, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1223, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, 10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1278 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1280 - 1) by norm_num) hp1
  · exact ⟨1259, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1279, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1284 - 1) by norm_num) hp1
  · exact ⟨1217, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1283, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1277, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1283, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1290 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1292 - 1) by norm_num) hp1
  · exact ⟨1283, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1291, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1277, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1291, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1298 - 1) by norm_num) hp1
  · exact ⟨1289, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1297, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1302 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1304 - 1) by norm_num) hp1
  · exact ⟨1291, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1303, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1308 - 1) by norm_num) hp1
  · exact ⟨1291, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1307, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1301, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1307, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1303, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1307, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1301, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1289, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1307, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1291, 10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1320 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1322 - 1) by norm_num) hp1
  · exact ⟨1301, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1321, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1307, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1321, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1328 - 1) by norm_num) hp1
  · exact ⟨1319, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1321, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1319, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1321, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1303, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1223, 21, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1321, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1307, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1303, 12, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1321, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1259, 18, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1319, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1279, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1321, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, 43, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1291, 15, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1319, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1301, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1303, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1181, 26, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1297, 15, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1319, 12, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1307, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1362 - 1) by norm_num) hp1
  · exact ⟨1303, 15, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1297, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1368 - 1) by norm_num) hp1
  · exact ⟨1301, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1367, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1367, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1374 - 1) by norm_num) hp1
  · exact ⟨1361, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1373, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1367, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1373, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1373, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1382 - 1) by norm_num) hp1
  · exact ⟨1373, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1381, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1367, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1381, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1373, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1381, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1367, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1201, 27, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1381, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1307, 18, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1231, 25, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1367, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1381, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1301, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1321, 17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1303, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1400 - 1) by norm_num) hp1
  · exact ⟨1153, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1399, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1381, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1399, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1279, 22, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1399, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨997, 40, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1381, 10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1410 - 1) by norm_num) hp1
  · exact ⟨1249, 25, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1409, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1399, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1409, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1289, 22, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1409, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1399, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1373, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1409, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1381, 12, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1399, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1424 - 1) by norm_num) hp1
  · exact ⟨1373, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1423, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1428 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1430 - 1) by norm_num) hp1
  · exact ⟨1409, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1429, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1434 - 1) by norm_num) hp1
  · exact ⟨1367, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1433, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1427, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1433, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1440 - 1) by norm_num) hp1
  · exact ⟨1427, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1439, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1433, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1439, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1427, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1439, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1448 - 1) by norm_num) hp1
  · exact ⟨1439, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1447, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1452 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1454 - 1) by norm_num) hp1
  · exact ⟨1433, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1453, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1447, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1453, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1460 - 1) by norm_num) hp1
  · exact ⟨1451, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1459, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1453, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1459, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1451, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1459, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1453, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1429, 12, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1459, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1019, 42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1472 - 1) by norm_num) hp1
  · exact ⟨1459, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1471, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1453, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1471, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1459, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1471, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1427, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1453, 10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1482 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1484 - 1) by norm_num) hp1
  · exact ⟨1471, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1483, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1488 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1490 - 1) by norm_num) hp1
  · exact ⟨1481, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1489, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1494 - 1) by norm_num) hp1
  · exact ⟨1481, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1493, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1487, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1493, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1500 - 1) by norm_num) hp1
  · exact ⟨1487, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1499, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1493, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1499, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1487, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1499, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1493, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1481, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1499, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1483, 10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1512 - 1) by norm_num) hp1
  · exact ⟨1499, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1511, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1493, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1511, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1499, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1511, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1459, 15, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1493, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1511, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1489, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1524 - 1) by norm_num) hp1
  · exact ⟨1511, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1523, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1459, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1523, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1511, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1523, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1532 - 1) by norm_num) hp1
  · exact ⟨1523, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1531, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1483, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1531, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1523, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1531, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1487, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, 51, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1531, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1447, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1544 - 1) by norm_num) hp1
  · exact ⟨1531, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1543, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1487, 15, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1543, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1550 - 1) by norm_num) hp1
  · exact ⟨1499, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1549, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1554 - 1) by norm_num) hp1
  · exact ⟨1487, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1553, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1543, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1553, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1560 - 1) by norm_num) hp1
  · exact ⟨1543, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1559, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1553, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1559, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1543, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1559, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1568 - 1) by norm_num) hp1
  · exact ⟨1559, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1567, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1572 - 1) by norm_num) hp1
  · exact ⟨1559, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1571, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1553, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1571, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1567, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1571, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1580 - 1) by norm_num) hp1
  · exact ⟨1571, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1579, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1584 - 1) by norm_num) hp1
  · exact ⟨1571, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1583, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1511, 17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1583, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1579, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1583, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1531, 15, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1559, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1583, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1567, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1543, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1511, 18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1598 - 1) by norm_num) hp1
  · exact ⟨1531, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1597, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1602 - 1) by norm_num) hp1
  · exact ⟨1543, 15, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1601, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1583, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1601, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1608 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1610 - 1) by norm_num) hp1
  · exact ⟨1601, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1609, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1614 - 1) by norm_num) hp1
  · exact ⟨1601, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1613, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1607, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1613, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1620 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1622 - 1) by norm_num) hp1
  · exact ⟨1613, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1621, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1607, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1621, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1628 - 1) by norm_num) hp1
  · exact ⟨1619, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1627, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1621, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1627, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1619, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1627, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1621, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1609, 10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1638 - 1) by norm_num) hp1
  · exact ⟨1621, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1627, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1621, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1627, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1619, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1621, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1627, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1447, 28, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1619, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1601, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1627, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1571, 18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1658 - 1) by norm_num) hp1
  · exact ⟨1637, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1657, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1609, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1657, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1664 - 1) by norm_num) hp1
  · exact ⟨1613, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1663, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1668 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1670 - 1) by norm_num) hp1
  · exact ⟨1657, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1669, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1663, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1669, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1657, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1669, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1667, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1583, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1669, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1229, 42, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1667, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1669, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1657, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1667, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1601, 18, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1669, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1583, 20, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1667, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1663, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1669, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1607, 18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1694 - 1) by norm_num) hp1
  · exact ⟨1627, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1693, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1698 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1700 - 1) by norm_num) hp1
  · exact ⟨1453, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1699, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1693, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1699, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1699, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1697, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1669, 12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1710 - 1) by norm_num) hp1
  · exact ⟨1697, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1709, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1699, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1709, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1697, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1709, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1699, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1613, 20, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1709, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1693, 10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1722 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1724 - 1) by norm_num) hp1
  · exact ⟨1657, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1723, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1709, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1723, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1669, 15, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1723, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1721, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1699, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1734 - 1) by norm_num) hp1
  · exact ⟨1721, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1733, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1723, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1733, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1721, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1733, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1742 - 1) by norm_num) hp1
  · exact ⟨1733, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1741, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1723, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1741, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1748 - 1) by norm_num) hp1
  · exact ⟨1697, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1747, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1741, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1747, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1754 - 1) by norm_num) hp1
  · exact ⟨1741, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1753, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1747, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1753, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1760 - 1) by norm_num) hp1
  · exact ⟨1747, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1759, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1753, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1759, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1747, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1759, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1753, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1741, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1759, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1567, 28, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1753, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1733, 12, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1759, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1747, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1753, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1601, 26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1778 - 1) by norm_num) hp1
  · exact ⟨1531, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1777, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1759, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1777, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1784 - 1) by norm_num) hp1
  · exact ⟨1733, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1783, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1788 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1790 - 1) by norm_num) hp1
  · exact ⟨1777, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1789, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1783, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1789, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1777, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1789, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1787, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1759, 12, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1789, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1597, 28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1802 - 1) by norm_num) hp1
  · exact ⟨1789, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1801, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1787, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1801, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1789, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1801, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1787, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1783, 10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1812 - 1) by norm_num) hp1
  · exact ⟨1753, 15, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1811, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1801, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1811, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1741, 17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1811, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1801, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1787, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1811, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1789, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1824 - 1) by norm_num) hp1
  · exact ⟨1811, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1823, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1759, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1823, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1811, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1823, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1832 - 1) by norm_num) hp1
  · exact ⟨1823, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1783, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1823, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1787, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1801, 12, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1747, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1783, 15, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1811, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1801, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1848 - 1) by norm_num) hp1
  · exact ⟨1831, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1847, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1783, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1847, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1847, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1787, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1823, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1847, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1783, 17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1657, 28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1862 - 1) by norm_num) hp1
  · exact ⟨1811, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1861, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1847, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1861, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1868 - 1) by norm_num) hp1
  · exact ⟨1847, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1867, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1872 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1874 - 1) by norm_num) hp1
  · exact ⟨1861, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1873, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1878 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1880 - 1) by norm_num) hp1
  · exact ⟨1871, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1879, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1873, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1879, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1871, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1879, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1877, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1861, 10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1890 - 1) by norm_num) hp1
  · exact ⟨1877, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1889, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1879, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1889, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1877, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1889, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1879, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1871, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1889, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1873, 10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1902 - 1) by norm_num) hp1
  · exact ⟨1889, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1901, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1657, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1901, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1908 - 1) by norm_num) hp1
  · exact ⟨1783, 22, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1907, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1901, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1907, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1914 - 1) by norm_num) hp1
  · exact ⟨1901, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1913, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1907, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1913, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1901, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1913, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1907, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1889, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1913, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1879, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1907, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1913, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1901, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1907, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1741, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1932 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1934 - 1) by norm_num) hp1
  · exact ⟨1913, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1933, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1877, 15, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1933, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1879, 15, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1933, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1931, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1847, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1933, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1741, 28, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1931, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1913, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1933, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1759, 27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1950 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1952 - 1) by norm_num) hp1
  · exact ⟨1931, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1951, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1933, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1951, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1889, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1951, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1949, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1933, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1951, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1877, 18, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1949, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1931, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1951, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1933, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1949, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1873, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1951, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1931, 12, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1949, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1933, 12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1974 - 1) by norm_num) hp1
  · exact ⟨1907, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1973, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1901, 17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1973, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1980 - 1) by norm_num) hp1
  · exact ⟨1913, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1979, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1973, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1979, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1933, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1979, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1988 - 1) by norm_num) hp1
  · exact ⟨1979, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1987, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1973, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1987, 4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1994 - 1) by norm_num) hp1
  · exact ⟨1973, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1993, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (1998 - 1) by norm_num) hp1
  · exact absurd (by norm_num) hp
  · exact absurd (show Nat.Prime (2000 - 1) by norm_num) hp1
