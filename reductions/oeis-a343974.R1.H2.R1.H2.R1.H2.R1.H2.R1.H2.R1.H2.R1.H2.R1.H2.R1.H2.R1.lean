import OMAReductions.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a343974.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1250 (cases in [1101, 1250]). -/

namespace OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1101 (hnp : ¬ (6 * 1101 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1101 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 (hnp : ¬ (6 * 1102 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1102 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1103 (hnp : ¬ (6 * 1103 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1103 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (hnp : ¬ (6 * 1104 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1104 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 1093, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 (hnp : ¬ (6 * 1105 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1105 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1106 (hnp : ¬ (6 * 1106 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1106 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨32, 1074, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 (hnp : ¬ (6 * 1107 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1107 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 1096, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 (hnp : ¬ (6 * 1108 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1108 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 (hnp : ¬ (6 * 1109 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1109 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1110 (hnp : ¬ (6 * 1110 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1110 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 (hnp : ¬ (6 * 1111 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1111 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1112 (hnp : ¬ (6 * 1112 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1112 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1113 (hnp : ¬ (6 * 1113 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1113 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 (hnp : ¬ (6 * 1114 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1114 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1115 (hnp : ¬ (6 * 1115 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1115 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1114, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 (hnp : ¬ (6 * 1116 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1116 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1117 (hnp : ¬ (6 * 1117 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1117 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1118 (hnp : ¬ (6 * 1118 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1118 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1116, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 (hnp : ¬ (6 * 1119 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1119 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1119, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 (hnp : ¬ (6 * 1120 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1120 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1119, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 (hnp : ¬ (6 * 1121 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1121 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1122 (hnp : ¬ (6 * 1122 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1122 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1122, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 (hnp : ¬ (6 * 1123 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1123 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1122, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 (hnp : ¬ (6 * 1124 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1124 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1122, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 (hnp : ¬ (6 * 1125 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1125 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 1119, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 (hnp : ¬ (6 * 1126 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1126 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1127 (hnp : ¬ (6 * 1127 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1127 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1126, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 (hnp : ¬ (6 * 1128 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1128 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1126, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 (hnp : ¬ (6 * 1129 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1129 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1130 (hnp : ¬ (6 * 1130 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1130 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 (hnp : ¬ (6 * 1131 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1131 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1132 (hnp : ¬ (6 * 1132 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1132 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 (hnp : ¬ (6 * 1133 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1133 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 (hnp : ¬ (6 * 1134 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1134 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 (hnp : ¬ (6 * 1135 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1135 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 (hnp : ¬ (6 * 1136 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1136 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1137 (hnp : ¬ (6 * 1137 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1137 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1138 (hnp : ¬ (6 * 1138 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1138 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 (hnp : ¬ (6 * 1139 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1139 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1140 (hnp : ¬ (6 * 1140 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1140 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 (hnp : ¬ (6 * 1141 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1141 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 (hnp : ¬ (6 * 1142 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1142 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1142, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 (hnp : ¬ (6 * 1143 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1143 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 (hnp : ¬ (6 * 1144 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1144 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1145 (hnp : ¬ (6 * 1145 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1145 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1144, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 (hnp : ¬ (6 * 1146 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1146 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1147 (hnp : ¬ (6 * 1147 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1147 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 (hnp : ¬ (6 * 1148 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1148 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1144, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 (hnp : ¬ (6 * 1149 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1149 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 (hnp : ¬ (6 * 1150 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1150 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1151 (hnp : ¬ (6 * 1151 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1151 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (hnp : ¬ (6 * 1152 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1152 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1152, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 (hnp : ¬ (6 * 1153 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1153 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1152, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 (hnp : ¬ (6 * 1154 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1154 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1152, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 (hnp : ¬ (6 * 1155 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1155 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 (hnp : ¬ (6 * 1156 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1156 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1152, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 (hnp : ¬ (6 * 1157 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1157 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1158 (hnp : ¬ (6 * 1158 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1158 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 (hnp : ¬ (6 * 1159 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1159 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1160 (hnp : ¬ (6 * 1160 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1160 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1161 (hnp : ¬ (6 * 1161 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1161 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1161, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 (hnp : ¬ (6 * 1162 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1162 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1162, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 (hnp : ¬ (6 * 1163 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1163 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 (hnp : ¬ (6 * 1164 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1164 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1165 (hnp : ¬ (6 * 1165 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1165 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1166 (hnp : ¬ (6 * 1166 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1166 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1166, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 (hnp : ¬ (6 * 1167 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1167 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1166, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 (hnp : ¬ (6 * 1168 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1168 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1168, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 (hnp : ¬ (6 * 1169 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1169 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1169, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 (hnp : ¬ (6 * 1170 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1170 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1171 (hnp : ¬ (6 * 1171 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1171 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1169, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 (hnp : ¬ (6 * 1172 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1172 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1173 (hnp : ¬ (6 * 1173 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1173 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 (hnp : ¬ (6 * 1174 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1174 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 (hnp : ¬ (6 * 1175 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1175 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1176 (hnp : ¬ (6 * 1176 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1176 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨17, 1159, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 (hnp : ¬ (6 * 1177 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1177 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1178 (hnp : ¬ (6 * 1178 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1178 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 1169, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 (hnp : ¬ (6 * 1179 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1179 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 (hnp : ¬ (6 * 1180 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1180 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 (hnp : ¬ (6 * 1181 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1181 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 (hnp : ¬ (6 * 1182 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1182 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 1173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 (hnp : ¬ (6 * 1183 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1183 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1183, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 (hnp : ¬ (6 * 1184 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1184 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1184, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 (hnp : ¬ (6 * 1185 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1185 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1184, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 (hnp : ¬ (6 * 1186 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1186 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1186, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 (hnp : ¬ (6 * 1187 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1187 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1188 (hnp : ¬ (6 * 1188 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1188 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1187, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 (hnp : ¬ (6 * 1189 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1189 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1187, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 (hnp : ¬ (6 * 1190 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1190 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1186, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 (hnp : ¬ (6 * 1191 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1191 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 (hnp : ¬ (6 * 1192 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1192 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1193 (hnp : ¬ (6 * 1193 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1193 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 (hnp : ¬ (6 * 1194 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1194 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 1183, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 (hnp : ¬ (6 * 1195 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1195 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1196 (hnp : ¬ (6 * 1196 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1196 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 1187, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 (hnp : ¬ (6 * 1197 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1197 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 (hnp : ¬ (6 * 1198 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1198 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1198, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 (hnp : ¬ (6 * 1199 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1199 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1198, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 (hnp : ¬ (6 * 1200 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1200 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1201 (hnp : ¬ (6 * 1201 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1201 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1202 (hnp : ¬ (6 * 1202 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1202 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1203 (hnp : ¬ (6 * 1203 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1203 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 (hnp : ¬ (6 * 1204 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1204 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1204, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 (hnp : ¬ (6 * 1205 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1205 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1206 (hnp : ¬ (6 * 1206 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1206 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1207 (hnp : ¬ (6 * 1207 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1207 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1207, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 (hnp : ¬ (6 * 1208 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1208 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1208, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 (hnp : ¬ (6 * 1209 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1209 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1208, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 (hnp : ¬ (6 * 1210 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1210 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1208, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 (hnp : ¬ (6 * 1211 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1211 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1207, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 (hnp : ¬ (6 * 1212 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1212 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1208, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 (hnp : ¬ (6 * 1213 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1213 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1213, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 (hnp : ¬ (6 * 1214 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1214 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1213, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 (hnp : ¬ (6 * 1215 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1215 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1216 (hnp : ¬ (6 * 1216 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1216 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 1207, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 (hnp : ¬ (6 * 1217 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1217 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1218 (hnp : ¬ (6 * 1218 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1218 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 (hnp : ¬ (6 * 1219 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1219 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1220 (hnp : ¬ (6 * 1220 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1220 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨16, 1204, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 (hnp : ¬ (6 * 1221 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1221 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1222 (hnp : ¬ (6 * 1222 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1222 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 (hnp : ¬ (6 * 1223 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1223 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 (hnp : ¬ (6 * 1224 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1224 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1225 (hnp : ¬ (6 * 1225 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1225 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1224, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 (hnp : ¬ (6 * 1226 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1226 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1224, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 (hnp : ¬ (6 * 1227 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1227 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1228 (hnp : ¬ (6 * 1228 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1228 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1224, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 (hnp : ¬ (6 * 1229 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1229 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨16, 1213, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 (hnp : ¬ (6 * 1230 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1230 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 1224, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 (hnp : ¬ (6 * 1231 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1231 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1232 (hnp : ¬ (6 * 1232 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1232 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 1221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 (hnp : ¬ (6 * 1233 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1233 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 1224, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 (hnp : ¬ (6 * 1234 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1234 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1235 (hnp : ¬ (6 * 1235 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1235 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1236 (hnp : ¬ (6 * 1236 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1236 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨29, 1207, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 (hnp : ¬ (6 * 1237 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1237 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨16, 1221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 (hnp : ¬ (6 * 1238 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1238 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1238, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 (hnp : ¬ (6 * 1239 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1239 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1238, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 (hnp : ¬ (6 * 1240 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1240 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1238, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 (hnp : ¬ (6 * 1241 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1241 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1241, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 (hnp : ¬ (6 * 1242 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1242 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1243 (hnp : ¬ (6 * 1243 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1243 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1242, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 (hnp : ¬ (6 * 1244 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1244 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1242, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 (hnp : ¬ (6 * 1245 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1245 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1246 (hnp : ¬ (6 * 1246 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1246 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1246, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 (hnp : ¬ (6 * 1247 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1247 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1248 (hnp : ¬ (6 * 1248 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1248 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1247, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 (hnp : ¬ (6 * 1249 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1249 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 (hnp : ¬ (6 * 1250 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1250 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp

private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_1101 h0
  · exact exists_1102 h0
  · exact exists_1103 h0
  · exact exists_1104 h0
  · exact exists_1105 h0
  · exact exists_1106 h0
  · exact exists_1107 h0
  · exact exists_1108 h0
  · exact exists_1109 h0
  · exact exists_1110 h0
  · exact exists_1111 h0
  · exact exists_1112 h0
  · exact exists_1113 h0
  · exact exists_1114 h0
  · exact exists_1115 h0
  · exact exists_1116 h0
  · exact exists_1117 h0
  · exact exists_1118 h0
  · exact exists_1119 h0
  · exact exists_1120 h0
  · exact exists_1121 h0
  · exact exists_1122 h0
  · exact exists_1123 h0
  · exact exists_1124 h0
  · exact exists_1125 h0
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_1126 h0
  · exact exists_1127 h0
  · exact exists_1128 h0
  · exact exists_1129 h0
  · exact exists_1130 h0
  · exact exists_1131 h0
  · exact exists_1132 h0
  · exact exists_1133 h0
  · exact exists_1134 h0
  · exact exists_1135 h0
  · exact exists_1136 h0
  · exact exists_1137 h0
  · exact exists_1138 h0
  · exact exists_1139 h0
  · exact exists_1140 h0
  · exact exists_1141 h0
  · exact exists_1142 h0
  · exact exists_1143 h0
  · exact exists_1144 h0
  · exact exists_1145 h0
  · exact exists_1146 h0
  · exact exists_1147 h0
  · exact exists_1148 h0
  · exact exists_1149 h0
  · exact exists_1150 h0
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_1151 h0
  · exact exists_1152 h0
  · exact exists_1153 h0
  · exact exists_1154 h0
  · exact exists_1155 h0
  · exact exists_1156 h0
  · exact exists_1157 h0
  · exact exists_1158 h0
  · exact exists_1159 h0
  · exact exists_1160 h0
  · exact exists_1161 h0
  · exact exists_1162 h0
  · exact exists_1163 h0
  · exact exists_1164 h0
  · exact exists_1165 h0
  · exact exists_1166 h0
  · exact exists_1167 h0
  · exact exists_1168 h0
  · exact exists_1169 h0
  · exact exists_1170 h0
  · exact exists_1171 h0
  · exact exists_1172 h0
  · exact exists_1173 h0
  · exact exists_1174 h0
  · exact exists_1175 h0
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_1176 h0
  · exact exists_1177 h0
  · exact exists_1178 h0
  · exact exists_1179 h0
  · exact exists_1180 h0
  · exact exists_1181 h0
  · exact exists_1182 h0
  · exact exists_1183 h0
  · exact exists_1184 h0
  · exact exists_1185 h0
  · exact exists_1186 h0
  · exact exists_1187 h0
  · exact exists_1188 h0
  · exact exists_1189 h0
  · exact exists_1190 h0
  · exact exists_1191 h0
  · exact exists_1192 h0
  · exact exists_1193 h0
  · exact exists_1194 h0
  · exact exists_1195 h0
  · exact exists_1196 h0
  · exact exists_1197 h0
  · exact exists_1198 h0
  · exact exists_1199 h0
  · exact exists_1200 h0
private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_1201 h0
  · exact exists_1202 h0
  · exact exists_1203 h0
  · exact exists_1204 h0
  · exact exists_1205 h0
  · exact exists_1206 h0
  · exact exists_1207 h0
  · exact exists_1208 h0
  · exact exists_1209 h0
  · exact exists_1210 h0
  · exact exists_1211 h0
  · exact exists_1212 h0
  · exact exists_1213 h0
  · exact exists_1214 h0
  · exact exists_1215 h0
  · exact exists_1216 h0
  · exact exists_1217 h0
  · exact exists_1218 h0
  · exact exists_1219 h0
  · exact exists_1220 h0
  · exact exists_1221 h0
  · exact exists_1222 h0
  · exact exists_1223 h0
  · exact exists_1224 h0
  · exact exists_1225 h0
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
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
  · exact exists_1247 h0
  · exact exists_1248 h0
  · exact exists_1249 h0
  · exact exists_1250 h0

private theorem of_range (n : ℕ) (hlo : 1101 ≤ n) (hN : n ≤ 1250) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n hlo (Nat.lt_succ_iff.mp h1126) h0
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151) h0
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176) h0
  rcases Nat.lt_or_ge n 1201 with h1201 | h1201
  · exact block_1176_1200 n h1176 (Nat.lt_succ_iff.mp h1201) h0
  rcases Nat.lt_or_ge n 1226 with h1226 | h1226
  · exact block_1201_1225 n h1201 (Nat.lt_succ_iff.mp h1226) h0
  exact block_1226_1250 n h1226 hN h0

def H1 : Prop := ∀ n : ℕ, 1100 < n → n ≤ 1250 → ¬ (6 * n + 7).Prime → ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime

def H2 : Prop := ∀ n : ℕ, 1250 < n → ¬ (6 * n + 7).Prime → ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1101 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1250
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
