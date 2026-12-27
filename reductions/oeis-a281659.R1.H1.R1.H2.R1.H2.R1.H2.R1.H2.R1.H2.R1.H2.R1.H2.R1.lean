import OMAReductions.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a281659.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at core = 1285 (cases in [1136, 1285]). -/

namespace OMA.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a281659

private theorem exists_1136 (hp1 : Odd 1136) (hp2 : Squarefree 1136) (hp3 : (∀ first second : ℕ, 1136 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1136) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1137 (hp1 : Odd 1137) (hp2 : Squarefree 1137) (hp3 : (∀ first second : ℕ, 1137 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1137) x y z w :=
  by exact ⟨1, 67, 7, 3, ⟨271, by decide⟩, by decide⟩
private theorem exists_1138 (hp1 : Odd 1138) (hp2 : Squarefree 1138) (hp3 : (∀ first second : ℕ, 1138 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1138) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1139 (hp1 : Odd 1139) (hp2 : Squarefree 1139) (hp3 : (∀ first second : ℕ, 1139 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1139) x y z w :=
  by exact ⟨3, 21, 25, 59, ⟨435, by decide⟩, by decide⟩
private theorem exists_1140 (hp1 : Odd 1140) (hp2 : Squarefree 1140) (hp3 : (∀ first second : ℕ, 1140 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1140) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1141 (hp1 : Odd 1141) (hp2 : Squarefree 1141) (hp3 : (∀ first second : ℕ, 1141 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1141) x y z w :=
  by exact ⟨1, 13, 65, 13, ⟨335, by decide⟩, by decide⟩
private theorem exists_1142 (hp1 : Odd 1142) (hp2 : Squarefree 1142) (hp3 : (∀ first second : ℕ, 1142 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1142) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1143 (hp1 : Odd 1143) (hp2 : Squarefree 1143) (hp3 : (∀ first second : ℕ, 1143 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1143) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1144 (hp1 : Odd 1144) (hp2 : Squarefree 1144) (hp3 : (∀ first second : ℕ, 1144 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1144) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1145 (hp1 : Odd 1145) (hp2 : Squarefree 1145) (hp3 : (∀ first second : ℕ, 1145 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1145) x y z w :=
  by exact ⟨3, 15, 65, 11, ⟨333, by decide⟩, by decide⟩
private theorem exists_1146 (hp1 : Odd 1146) (hp2 : Squarefree 1146) (hp3 : (∀ first second : ℕ, 1146 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1146) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1147 (hp1 : Odd 1147) (hp2 : Squarefree 1147) (hp3 : (∀ first second : ℕ, 1147 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1147) x y z w :=
  by exact ⟨2, 22, 64, 2, ⟨326, by decide⟩, by decide⟩
private theorem exists_1148 (hp1 : Odd 1148) (hp2 : Squarefree 1148) (hp3 : (∀ first second : ℕ, 1148 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1148) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1149 (hp1 : Odd 1149) (hp2 : Squarefree 1149) (hp3 : (∀ first second : ℕ, 1149 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1149) x y z w :=
  by exact ⟨5, 5, 39, 55, ⟨427, by decide⟩, by decide⟩
private theorem exists_1150 (hp1 : Odd 1150) (hp2 : Squarefree 1150) (hp3 : (∀ first second : ℕ, 1150 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1150) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1151 (hp1 : Odd 1151) (hp2 : Squarefree 1151) (hp3 : (∀ first second : ℕ, 1151 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1151) x y z w :=
  by exact ⟨3, 13, 49, 45, ⟨397, by decide⟩, by decide⟩
private theorem exists_1152 (hp1 : Odd 1152) (hp2 : Squarefree 1152) (hp3 : (∀ first second : ℕ, 1152 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1152) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1153 (hp1 : Odd 1153) (hp2 : Squarefree 1153) (hp3 : (∀ first second : ℕ, 1153 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1153) x y z w :=
  by exact ⟨1, 1, 67, 11, ⟨337, by decide⟩, by decide⟩
private theorem exists_1154 (hp1 : Odd 1154) (hp2 : Squarefree 1154) (hp3 : (∀ first second : ℕ, 1154 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1154) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1155 (hp1 : Odd 1155) (hp2 : Squarefree 1155) (hp3 : (∀ first second : ℕ, 1155 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1155) x y z w :=
  by exact ⟨1, 63, 11, 23, ⟨303, by decide⟩, by decide⟩
private theorem exists_1156 (hp1 : Odd 1156) (hp2 : Squarefree 1156) (hp3 : (∀ first second : ℕ, 1156 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1156) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1157 (hp1 : Odd 1157) (hp2 : Squarefree 1157) (hp3 : (∀ first second : ℕ, 1157 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1157) x y z w :=
  by exact ⟨8, 44, 48, 18, ⟨320, by decide⟩, by decide⟩
private theorem exists_1158 (hp1 : Odd 1158) (hp2 : Squarefree 1158) (hp3 : (∀ first second : ℕ, 1158 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1158) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1159 (hp1 : Odd 1159) (hp2 : Squarefree 1159) (hp3 : (∀ first second : ℕ, 1159 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1159) x y z w :=
  by exact ⟨19, 41, 37, 35, ⟨349, by decide⟩, by decide⟩
private theorem exists_1160 (hp1 : Odd 1160) (hp2 : Squarefree 1160) (hp3 : (∀ first second : ℕ, 1160 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1160) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1161 (hp1 : Odd 1161) (hp2 : Squarefree 1161) (hp3 : (∀ first second : ℕ, 1161 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1161) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1162 (hp1 : Odd 1162) (hp2 : Squarefree 1162) (hp3 : (∀ first second : ℕ, 1162 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1162) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1163 (hp1 : Odd 1163) (hp2 : Squarefree 1163) (hp3 : (∀ first second : ℕ, 1163 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1163) x y z w :=
  by exact ⟨3, 57, 13, 35, ⟨339, by decide⟩, by decide⟩
private theorem exists_1164 (hp1 : Odd 1164) (hp2 : Squarefree 1164) (hp3 : (∀ first second : ℕ, 1164 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1164) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1165 (hp1 : Odd 1165) (hp2 : Squarefree 1165) (hp3 : (∀ first second : ℕ, 1165 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1165) x y z w :=
  by exact ⟨0, 40, 36, 42, ⟨376, by decide⟩, by decide⟩
private theorem exists_1166 (hp1 : Odd 1166) (hp2 : Squarefree 1166) (hp3 : (∀ first second : ℕ, 1166 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1166) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1167 (hp1 : Odd 1167) (hp2 : Squarefree 1167) (hp3 : (∀ first second : ℕ, 1167 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1167) x y z w :=
  by exact ⟨1, 29, 51, 35, ⟨367, by decide⟩, by decide⟩
private theorem exists_1168 (hp1 : Odd 1168) (hp2 : Squarefree 1168) (hp3 : (∀ first second : ℕ, 1168 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1168) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1169 (hp1 : Odd 1169) (hp2 : Squarefree 1169) (hp3 : (∀ first second : ℕ, 1169 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1169) x y z w :=
  by exact ⟨0, 18, 16, 64, ⟨456, by decide⟩, by decide⟩
private theorem exists_1170 (hp1 : Odd 1170) (hp2 : Squarefree 1170) (hp3 : (∀ first second : ℕ, 1170 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1170) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1171 (hp1 : Odd 1171) (hp2 : Squarefree 1171) (hp3 : (∀ first second : ℕ, 1171 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1171) x y z w :=
  by exact ⟨2, 64, 10, 22, ⟨302, by decide⟩, by decide⟩
private theorem exists_1172 (hp1 : Odd 1172) (hp2 : Squarefree 1172) (hp3 : (∀ first second : ℕ, 1172 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1172) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1173 (hp1 : Odd 1173) (hp2 : Squarefree 1173) (hp3 : (∀ first second : ℕ, 1173 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1173) x y z w :=
  by exact ⟨1, 11, 67, 9, ⟨337, by decide⟩, by decide⟩
private theorem exists_1174 (hp1 : Odd 1174) (hp2 : Squarefree 1174) (hp3 : (∀ first second : ℕ, 1174 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1174) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1175 (hp1 : Odd 1175) (hp2 : Squarefree 1175) (hp3 : (∀ first second : ℕ, 1175 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1175) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_1176 (hp1 : Odd 1176) (hp2 : Squarefree 1176) (hp3 : (∀ first second : ℕ, 1176 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1176) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1177 (hp1 : Odd 1177) (hp2 : Squarefree 1177) (hp3 : (∀ first second : ℕ, 1177 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1177) x y z w :=
  by exact ⟨1, 45, 9, 51, ⟨399, by decide⟩, by decide⟩
private theorem exists_1178 (hp1 : Odd 1178) (hp2 : Squarefree 1178) (hp3 : (∀ first second : ℕ, 1178 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1178) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1179 (hp1 : Odd 1179) (hp2 : Squarefree 1179) (hp3 : (∀ first second : ℕ, 1179 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1179) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1180 (hp1 : Odd 1180) (hp2 : Squarefree 1180) (hp3 : (∀ first second : ℕ, 1180 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1180) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1181 (hp1 : Odd 1181) (hp2 : Squarefree 1181) (hp3 : (∀ first second : ℕ, 1181 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1181) x y z w :=
  by exact ⟨0, 8, 36, 58, ⟨440, by decide⟩, by decide⟩
private theorem exists_1182 (hp1 : Odd 1182) (hp2 : Squarefree 1182) (hp3 : (∀ first second : ℕ, 1182 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1182) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1183 (hp1 : Odd 1183) (hp2 : Squarefree 1183) (hp3 : (∀ first second : ℕ, 1183 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1183) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 13 (by decide))
private theorem exists_1184 (hp1 : Odd 1184) (hp2 : Squarefree 1184) (hp3 : (∀ first second : ℕ, 1184 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1184) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1185 (hp1 : Odd 1185) (hp2 : Squarefree 1185) (hp3 : (∀ first second : ℕ, 1185 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1185) x y z w :=
  by exact ⟨1, 23, 31, 57, ⟨433, by decide⟩, by decide⟩
private theorem exists_1186 (hp1 : Odd 1186) (hp2 : Squarefree 1186) (hp3 : (∀ first second : ℕ, 1186 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1186) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1187 (hp1 : Odd 1187) (hp2 : Squarefree 1187) (hp3 : (∀ first second : ℕ, 1187 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1187) x y z w :=
  by exact ⟨3, 27, 61, 17, ⟨339, by decide⟩, by decide⟩
private theorem exists_1188 (hp1 : Odd 1188) (hp2 : Squarefree 1188) (hp3 : (∀ first second : ℕ, 1188 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1188) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1189 (hp1 : Odd 1189) (hp2 : Squarefree 1189) (hp3 : (∀ first second : ℕ, 1189 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1189) x y z w :=
  by exact ⟨1, 65, 1, 23, ⟨305, by decide⟩, by decide⟩
private theorem exists_1190 (hp1 : Odd 1190) (hp2 : Squarefree 1190) (hp3 : (∀ first second : ℕ, 1190 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1190) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1191 (hp1 : Odd 1191) (hp2 : Squarefree 1191) (hp3 : (∀ first second : ℕ, 1191 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1191) x y z w :=
  by exact ⟨2, 52, 34, 30, ⟨338, by decide⟩, by decide⟩
private theorem exists_1192 (hp1 : Odd 1192) (hp2 : Squarefree 1192) (hp3 : (∀ first second : ℕ, 1192 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1192) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1193 (hp1 : Odd 1193) (hp2 : Squarefree 1193) (hp3 : (∀ first second : ℕ, 1193 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1193) x y z w :=
  by exact ⟨0, 54, 16, 40, ⟨360, by decide⟩, by decide⟩
private theorem exists_1194 (hp1 : Odd 1194) (hp2 : Squarefree 1194) (hp3 : (∀ first second : ℕ, 1194 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1194) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1195 (hp1 : Odd 1195) (hp2 : Squarefree 1195) (hp3 : (∀ first second : ℕ, 1195 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1195) x y z w :=
  by exact ⟨2, 14, 38, 56, ⟨434, by decide⟩, by decide⟩
private theorem exists_1196 (hp1 : Odd 1196) (hp2 : Squarefree 1196) (hp3 : (∀ first second : ℕ, 1196 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1196) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1197 (hp1 : Odd 1197) (hp2 : Squarefree 1197) (hp3 : (∀ first second : ℕ, 1197 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1197) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1198 (hp1 : Odd 1198) (hp2 : Squarefree 1198) (hp3 : (∀ first second : ℕ, 1198 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1198) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1199 (hp1 : Odd 1199) (hp2 : Squarefree 1199) (hp3 : (∀ first second : ℕ, 1199 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1199) x y z w :=
  by exact ⟨3, 61, 29, 15, ⟨301, by decide⟩, by decide⟩
private theorem exists_1200 (hp1 : Odd 1200) (hp2 : Squarefree 1200) (hp3 : (∀ first second : ℕ, 1200 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1200) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1201 (hp1 : Odd 1201) (hp2 : Squarefree 1201) (hp3 : (∀ first second : ℕ, 1201 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1201) x y z w :=
  by exact ⟨1, 17, 17, 65, ⟨463, by decide⟩, by decide⟩
private theorem exists_1202 (hp1 : Odd 1202) (hp2 : Squarefree 1202) (hp3 : (∀ first second : ℕ, 1202 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1202) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1203 (hp1 : Odd 1203) (hp2 : Squarefree 1203) (hp3 : (∀ first second : ℕ, 1203 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1203) x y z w :=
  by exact ⟨2, 6, 26, 64, ⟨462, by decide⟩, by decide⟩
private theorem exists_1204 (hp1 : Odd 1204) (hp2 : Squarefree 1204) (hp3 : (∀ first second : ℕ, 1204 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1204) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1205 (hp1 : Odd 1205) (hp2 : Squarefree 1205) (hp3 : (∀ first second : ℕ, 1205 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1205) x y z w :=
  by exact ⟨0, 0, 52, 46, ⟨408, by decide⟩, by decide⟩
private theorem exists_1206 (hp1 : Odd 1206) (hp2 : Squarefree 1206) (hp3 : (∀ first second : ℕ, 1206 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1206) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1207 (hp1 : Odd 1207) (hp2 : Squarefree 1207) (hp3 : (∀ first second : ℕ, 1207 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1207) x y z w :=
  by exact ⟨1, 11, 41, 55, ⟨433, by decide⟩, by decide⟩
private theorem exists_1208 (hp1 : Odd 1208) (hp2 : Squarefree 1208) (hp3 : (∀ first second : ℕ, 1208 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1208) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1209 (hp1 : Odd 1209) (hp2 : Squarefree 1209) (hp3 : (∀ first second : ℕ, 1209 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1209) x y z w :=
  by exact ⟨0, 10, 56, 40, ⟨392, by decide⟩, by decide⟩
private theorem exists_1210 (hp1 : Odd 1210) (hp2 : Squarefree 1210) (hp3 : (∀ first second : ℕ, 1210 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1210) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1211 (hp1 : Odd 1211) (hp2 : Squarefree 1211) (hp3 : (∀ first second : ℕ, 1211 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1211) x y z w :=
  by exact ⟨3, 39, 55, 17, ⟨333, by decide⟩, by decide⟩
private theorem exists_1212 (hp1 : Odd 1212) (hp2 : Squarefree 1212) (hp3 : (∀ first second : ℕ, 1212 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1212) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1213 (hp1 : Odd 1213) (hp2 : Squarefree 1213) (hp3 : (∀ first second : ℕ, 1213 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1213) x y z w :=
  by exact ⟨1, 19, 67, 1, ⟨337, by decide⟩, by decide⟩
private theorem exists_1214 (hp1 : Odd 1214) (hp2 : Squarefree 1214) (hp3 : (∀ first second : ℕ, 1214 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1214) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1215 (hp1 : Odd 1215) (hp2 : Squarefree 1215) (hp3 : (∀ first second : ℕ, 1215 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1215) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1216 (hp1 : Odd 1216) (hp2 : Squarefree 1216) (hp3 : (∀ first second : ℕ, 1216 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1216) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1217 (hp1 : Odd 1217) (hp2 : Squarefree 1217) (hp3 : (∀ first second : ℕ, 1217 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1217) x y z w :=
  by exact ⟨3, 33, 59, 17, ⟨339, by decide⟩, by decide⟩
private theorem exists_1218 (hp1 : Odd 1218) (hp2 : Squarefree 1218) (hp3 : (∀ first second : ℕ, 1218 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1218) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1219 (hp1 : Odd 1219) (hp2 : Squarefree 1219) (hp3 : (∀ first second : ℕ, 1219 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1219) x y z w :=
  by exact ⟨5, 63, 21, 21, ⟨309, by decide⟩, by decide⟩
private theorem exists_1220 (hp1 : Odd 1220) (hp2 : Squarefree 1220) (hp3 : (∀ first second : ℕ, 1220 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1220) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1221 (hp1 : Odd 1221) (hp2 : Squarefree 1221) (hp3 : (∀ first second : ℕ, 1221 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1221) x y z w :=
  by exact ⟨2, 32, 16, 60, ⟨442, by decide⟩, by decide⟩
private theorem exists_1222 (hp1 : Odd 1222) (hp2 : Squarefree 1222) (hp3 : (∀ first second : ℕ, 1222 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1222) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1223 (hp1 : Odd 1223) (hp2 : Squarefree 1223) (hp3 : (∀ first second : ℕ, 1223 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1223) x y z w :=
  by exact ⟨6, 6, 46, 52, ⟨426, by decide⟩, by decide⟩
private theorem exists_1224 (hp1 : Odd 1224) (hp2 : Squarefree 1224) (hp3 : (∀ first second : ℕ, 1224 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1224) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1225 (hp1 : Odd 1225) (hp2 : Squarefree 1225) (hp3 : (∀ first second : ℕ, 1225 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1225) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_1226 (hp1 : Odd 1226) (hp2 : Squarefree 1226) (hp3 : (∀ first second : ℕ, 1226 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1226) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1227 (hp1 : Odd 1227) (hp2 : Squarefree 1227) (hp3 : (∀ first second : ℕ, 1227 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1227) x y z w :=
  by exact ⟨1, 19, 39, 55, ⟨433, by decide⟩, by decide⟩
private theorem exists_1228 (hp1 : Odd 1228) (hp2 : Squarefree 1228) (hp3 : (∀ first second : ℕ, 1228 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1228) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1229 (hp1 : Odd 1229) (hp2 : Squarefree 1229) (hp3 : (∀ first second : ℕ, 1229 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1229) x y z w :=
  by exact ⟨9, 27, 25, 59, ⟨441, by decide⟩, by decide⟩
private theorem exists_1230 (hp1 : Odd 1230) (hp2 : Squarefree 1230) (hp3 : (∀ first second : ℕ, 1230 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1230) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1231 (hp1 : Odd 1231) (hp2 : Squarefree 1231) (hp3 : (∀ first second : ℕ, 1231 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1231) x y z w :=
  by exact ⟨1, 63, 27, 15, ⟨303, by decide⟩, by decide⟩
private theorem exists_1232 (hp1 : Odd 1232) (hp2 : Squarefree 1232) (hp3 : (∀ first second : ℕ, 1232 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1232) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1233 (hp1 : Odd 1233) (hp2 : Squarefree 1233) (hp3 : (∀ first second : ℕ, 1233 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1233) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1234 (hp1 : Odd 1234) (hp2 : Squarefree 1234) (hp3 : (∀ first second : ℕ, 1234 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1234) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1235 (hp1 : Odd 1235) (hp2 : Squarefree 1235) (hp3 : (∀ first second : ℕ, 1235 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1235) x y z w :=
  by exact ⟨3, 11, 63, 29, ⟨371, by decide⟩, by decide⟩
private theorem exists_1236 (hp1 : Odd 1236) (hp2 : Squarefree 1236) (hp3 : (∀ first second : ℕ, 1236 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1236) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1237 (hp1 : Odd 1237) (hp2 : Squarefree 1237) (hp3 : (∀ first second : ℕ, 1237 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1237) x y z w :=
  by exact ⟨0, 32, 60, 18, ⟨344, by decide⟩, by decide⟩
private theorem exists_1238 (hp1 : Odd 1238) (hp2 : Squarefree 1238) (hp3 : (∀ first second : ℕ, 1238 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1238) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1239 (hp1 : Odd 1239) (hp2 : Squarefree 1239) (hp3 : (∀ first second : ℕ, 1239 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1239) x y z w :=
  by exact ⟨1, 39, 47, 35, ⟨369, by decide⟩, by decide⟩
private theorem exists_1240 (hp1 : Odd 1240) (hp2 : Squarefree 1240) (hp3 : (∀ first second : ℕ, 1240 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1240) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1241 (hp1 : Odd 1241) (hp2 : Squarefree 1241) (hp3 : (∀ first second : ℕ, 1241 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1241) x y z w :=
  by exact ⟨3, 17, 21, 65, ⟨467, by decide⟩, by decide⟩
private theorem exists_1242 (hp1 : Odd 1242) (hp2 : Squarefree 1242) (hp3 : (∀ first second : ℕ, 1242 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1242) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1243 (hp1 : Odd 1243) (hp2 : Squarefree 1243) (hp3 : (∀ first second : ℕ, 1243 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1243) x y z w :=
  by exact ⟨2, 64, 26, 14, ⟨302, by decide⟩, by decide⟩
private theorem exists_1244 (hp1 : Odd 1244) (hp2 : Squarefree 1244) (hp3 : (∀ first second : ℕ, 1244 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1244) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1245 (hp1 : Odd 1245) (hp2 : Squarefree 1245) (hp3 : (∀ first second : ℕ, 1245 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1245) x y z w :=
  by exact ⟨0, 40, 44, 38, ⟨376, by decide⟩, by decide⟩
private theorem exists_1246 (hp1 : Odd 1246) (hp2 : Squarefree 1246) (hp3 : (∀ first second : ℕ, 1246 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1246) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1247 (hp1 : Odd 1247) (hp2 : Squarefree 1247) (hp3 : (∀ first second : ℕ, 1247 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1247) x y z w :=
  by exact ⟨3, 33, 61, 13, ⟨339, by decide⟩, by decide⟩
private theorem exists_1248 (hp1 : Odd 1248) (hp2 : Squarefree 1248) (hp3 : (∀ first second : ℕ, 1248 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1248) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1249 (hp1 : Odd 1249) (hp2 : Squarefree 1249) (hp3 : (∀ first second : ℕ, 1249 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1249) x y z w :=
  by exact ⟨5, 11, 25, 65, ⟨469, by decide⟩, by decide⟩
private theorem exists_1250 (hp1 : Odd 1250) (hp2 : Squarefree 1250) (hp3 : (∀ first second : ℕ, 1250 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1250) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1251 (hp1 : Odd 1251) (hp2 : Squarefree 1251) (hp3 : (∀ first second : ℕ, 1251 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1251) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1252 (hp1 : Odd 1252) (hp2 : Squarefree 1252) (hp3 : (∀ first second : ℕ, 1252 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1252) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1253 (hp1 : Odd 1253) (hp2 : Squarefree 1253) (hp3 : (∀ first second : ℕ, 1253 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1253) x y z w :=
  by exact ⟨0, 16, 20, 66, ⟨472, by decide⟩, by decide⟩
private theorem exists_1254 (hp1 : Odd 1254) (hp2 : Squarefree 1254) (hp3 : (∀ first second : ℕ, 1254 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1254) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1255 (hp1 : Odd 1255) (hp2 : Squarefree 1255) (hp3 : (∀ first second : ℕ, 1255 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1255) x y z w :=
  by exact ⟨1, 37, 59, 13, ⟨337, by decide⟩, by decide⟩
private theorem exists_1256 (hp1 : Odd 1256) (hp2 : Squarefree 1256) (hp3 : (∀ first second : ℕ, 1256 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1256) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1257 (hp1 : Odd 1257) (hp2 : Squarefree 1257) (hp3 : (∀ first second : ℕ, 1257 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1257) x y z w :=
  by exact ⟨3, 1, 67, 23, ⟨365, by decide⟩, by decide⟩
private theorem exists_1258 (hp1 : Odd 1258) (hp2 : Squarefree 1258) (hp3 : (∀ first second : ℕ, 1258 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1258) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1259 (hp1 : Odd 1259) (hp2 : Squarefree 1259) (hp3 : (∀ first second : ℕ, 1259 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1259) x y z w :=
  by exact ⟨6, 16, 62, 30, ⟨374, by decide⟩, by decide⟩
private theorem exists_1260 (hp1 : Odd 1260) (hp2 : Squarefree 1260) (hp3 : (∀ first second : ℕ, 1260 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1260) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1261 (hp1 : Odd 1261) (hp2 : Squarefree 1261) (hp3 : (∀ first second : ℕ, 1261 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1261) x y z w :=
  by exact ⟨5, 37, 25, 55, ⟨427, by decide⟩, by decide⟩
private theorem exists_1262 (hp1 : Odd 1262) (hp2 : Squarefree 1262) (hp3 : (∀ first second : ℕ, 1262 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1262) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1263 (hp1 : Odd 1263) (hp2 : Squarefree 1263) (hp3 : (∀ first second : ℕ, 1263 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1263) x y z w :=
  by exact ⟨1, 41, 11, 57, ⟨431, by decide⟩, by decide⟩
private theorem exists_1264 (hp1 : Odd 1264) (hp2 : Squarefree 1264) (hp3 : (∀ first second : ℕ, 1264 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1264) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1265 (hp1 : Odd 1265) (hp2 : Squarefree 1265) (hp3 : (∀ first second : ℕ, 1265 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1265) x y z w :=
  by exact ⟨0, 50, 48, 16, ⟨328, by decide⟩, by decide⟩
private theorem exists_1266 (hp1 : Odd 1266) (hp2 : Squarefree 1266) (hp3 : (∀ first second : ℕ, 1266 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1266) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1267 (hp1 : Odd 1267) (hp2 : Squarefree 1267) (hp3 : (∀ first second : ℕ, 1267 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1267) x y z w :=
  by exact ⟨10, 8, 70, 2, ⟨346, by decide⟩, by decide⟩
private theorem exists_1268 (hp1 : Odd 1268) (hp2 : Squarefree 1268) (hp3 : (∀ first second : ℕ, 1268 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1268) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1269 (hp1 : Odd 1269) (hp2 : Squarefree 1269) (hp3 : (∀ first second : ℕ, 1269 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1269) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1270 (hp1 : Odd 1270) (hp2 : Squarefree 1270) (hp3 : (∀ first second : ℕ, 1270 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1270) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1271 (hp1 : Odd 1271) (hp2 : Squarefree 1271) (hp3 : (∀ first second : ℕ, 1271 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1271) x y z w :=
  by exact ⟨7, 61, 15, 33, ⟨343, by decide⟩, by decide⟩
private theorem exists_1272 (hp1 : Odd 1272) (hp2 : Squarefree 1272) (hp3 : (∀ first second : ℕ, 1272 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1272) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1273 (hp1 : Odd 1273) (hp2 : Squarefree 1273) (hp3 : (∀ first second : ℕ, 1273 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1273) x y z w :=
  by exact ⟨2, 40, 52, 28, ⟨358, by decide⟩, by decide⟩
private theorem exists_1274 (hp1 : Odd 1274) (hp2 : Squarefree 1274) (hp3 : (∀ first second : ℕ, 1274 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1274) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1275 (hp1 : Odd 1275) (hp2 : Squarefree 1275) (hp3 : (∀ first second : ℕ, 1275 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1275) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_1276 (hp1 : Odd 1276) (hp2 : Squarefree 1276) (hp3 : (∀ first second : ℕ, 1276 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1276) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1277 (hp1 : Odd 1277) (hp2 : Squarefree 1277) (hp3 : (∀ first second : ℕ, 1277 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1277) x y z w :=
  by exact ⟨1, 43, 3, 57, ⟨431, by decide⟩, by decide⟩
private theorem exists_1278 (hp1 : Odd 1278) (hp2 : Squarefree 1278) (hp3 : (∀ first second : ℕ, 1278 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1278) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1279 (hp1 : Odd 1279) (hp2 : Squarefree 1279) (hp3 : (∀ first second : ℕ, 1279 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1279) x y z w :=
  by exact ⟨2, 36, 54, 30, ⟨366, by decide⟩, by decide⟩
private theorem exists_1280 (hp1 : Odd 1280) (hp2 : Squarefree 1280) (hp3 : (∀ first second : ℕ, 1280 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1280) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1281 (hp1 : Odd 1281) (hp2 : Squarefree 1281) (hp3 : (∀ first second : ℕ, 1281 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1281) x y z w :=
  by exact ⟨0, 50, 32, 40, ⟨376, by decide⟩, by decide⟩
private theorem exists_1282 (hp1 : Odd 1282) (hp2 : Squarefree 1282) (hp3 : (∀ first second : ℕ, 1282 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1282) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1283 (hp1 : Odd 1283) (hp2 : Squarefree 1283) (hp3 : (∀ first second : ℕ, 1283 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1283) x y z w :=
  by exact ⟨2, 50, 18, 48, ⟨398, by decide⟩, by decide⟩
private theorem exists_1284 (hp1 : Odd 1284) (hp2 : Squarefree 1284) (hp3 : (∀ first second : ℕ, 1284 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1284) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1285 (hp1 : Odd 1285) (hp2 : Squarefree 1285) (hp3 : (∀ first second : ℕ, 1285 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1285) x y z w :=
  by exact ⟨1, 37, 61, 7, ⟨337, by decide⟩, by decide⟩

private theorem block_1136_1160 (core : ℕ) (hlo : 1136 ≤ core) (hhi : core ≤ 1160) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_1136 h0 h1 h2
  · exact exists_1137 h0 h1 h2
  · exact exists_1138 h0 h1 h2
  · exact exists_1139 h0 h1 h2
  · exact exists_1140 h0 h1 h2
  · exact exists_1141 h0 h1 h2
  · exact exists_1142 h0 h1 h2
  · exact exists_1143 h0 h1 h2
  · exact exists_1144 h0 h1 h2
  · exact exists_1145 h0 h1 h2
  · exact exists_1146 h0 h1 h2
  · exact exists_1147 h0 h1 h2
  · exact exists_1148 h0 h1 h2
  · exact exists_1149 h0 h1 h2
  · exact exists_1150 h0 h1 h2
  · exact exists_1151 h0 h1 h2
  · exact exists_1152 h0 h1 h2
  · exact exists_1153 h0 h1 h2
  · exact exists_1154 h0 h1 h2
  · exact exists_1155 h0 h1 h2
  · exact exists_1156 h0 h1 h2
  · exact exists_1157 h0 h1 h2
  · exact exists_1158 h0 h1 h2
  · exact exists_1159 h0 h1 h2
  · exact exists_1160 h0 h1 h2
private theorem block_1161_1185 (core : ℕ) (hlo : 1161 ≤ core) (hhi : core ≤ 1185) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_1161 h0 h1 h2
  · exact exists_1162 h0 h1 h2
  · exact exists_1163 h0 h1 h2
  · exact exists_1164 h0 h1 h2
  · exact exists_1165 h0 h1 h2
  · exact exists_1166 h0 h1 h2
  · exact exists_1167 h0 h1 h2
  · exact exists_1168 h0 h1 h2
  · exact exists_1169 h0 h1 h2
  · exact exists_1170 h0 h1 h2
  · exact exists_1171 h0 h1 h2
  · exact exists_1172 h0 h1 h2
  · exact exists_1173 h0 h1 h2
  · exact exists_1174 h0 h1 h2
  · exact exists_1175 h0 h1 h2
  · exact exists_1176 h0 h1 h2
  · exact exists_1177 h0 h1 h2
  · exact exists_1178 h0 h1 h2
  · exact exists_1179 h0 h1 h2
  · exact exists_1180 h0 h1 h2
  · exact exists_1181 h0 h1 h2
  · exact exists_1182 h0 h1 h2
  · exact exists_1183 h0 h1 h2
  · exact exists_1184 h0 h1 h2
  · exact exists_1185 h0 h1 h2
private theorem block_1186_1210 (core : ℕ) (hlo : 1186 ≤ core) (hhi : core ≤ 1210) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_1186 h0 h1 h2
  · exact exists_1187 h0 h1 h2
  · exact exists_1188 h0 h1 h2
  · exact exists_1189 h0 h1 h2
  · exact exists_1190 h0 h1 h2
  · exact exists_1191 h0 h1 h2
  · exact exists_1192 h0 h1 h2
  · exact exists_1193 h0 h1 h2
  · exact exists_1194 h0 h1 h2
  · exact exists_1195 h0 h1 h2
  · exact exists_1196 h0 h1 h2
  · exact exists_1197 h0 h1 h2
  · exact exists_1198 h0 h1 h2
  · exact exists_1199 h0 h1 h2
  · exact exists_1200 h0 h1 h2
  · exact exists_1201 h0 h1 h2
  · exact exists_1202 h0 h1 h2
  · exact exists_1203 h0 h1 h2
  · exact exists_1204 h0 h1 h2
  · exact exists_1205 h0 h1 h2
  · exact exists_1206 h0 h1 h2
  · exact exists_1207 h0 h1 h2
  · exact exists_1208 h0 h1 h2
  · exact exists_1209 h0 h1 h2
  · exact exists_1210 h0 h1 h2
private theorem block_1211_1235 (core : ℕ) (hlo : 1211 ≤ core) (hhi : core ≤ 1235) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_1211 h0 h1 h2
  · exact exists_1212 h0 h1 h2
  · exact exists_1213 h0 h1 h2
  · exact exists_1214 h0 h1 h2
  · exact exists_1215 h0 h1 h2
  · exact exists_1216 h0 h1 h2
  · exact exists_1217 h0 h1 h2
  · exact exists_1218 h0 h1 h2
  · exact exists_1219 h0 h1 h2
  · exact exists_1220 h0 h1 h2
  · exact exists_1221 h0 h1 h2
  · exact exists_1222 h0 h1 h2
  · exact exists_1223 h0 h1 h2
  · exact exists_1224 h0 h1 h2
  · exact exists_1225 h0 h1 h2
  · exact exists_1226 h0 h1 h2
  · exact exists_1227 h0 h1 h2
  · exact exists_1228 h0 h1 h2
  · exact exists_1229 h0 h1 h2
  · exact exists_1230 h0 h1 h2
  · exact exists_1231 h0 h1 h2
  · exact exists_1232 h0 h1 h2
  · exact exists_1233 h0 h1 h2
  · exact exists_1234 h0 h1 h2
  · exact exists_1235 h0 h1 h2
private theorem block_1236_1260 (core : ℕ) (hlo : 1236 ≤ core) (hhi : core ≤ 1260) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_1236 h0 h1 h2
  · exact exists_1237 h0 h1 h2
  · exact exists_1238 h0 h1 h2
  · exact exists_1239 h0 h1 h2
  · exact exists_1240 h0 h1 h2
  · exact exists_1241 h0 h1 h2
  · exact exists_1242 h0 h1 h2
  · exact exists_1243 h0 h1 h2
  · exact exists_1244 h0 h1 h2
  · exact exists_1245 h0 h1 h2
  · exact exists_1246 h0 h1 h2
  · exact exists_1247 h0 h1 h2
  · exact exists_1248 h0 h1 h2
  · exact exists_1249 h0 h1 h2
  · exact exists_1250 h0 h1 h2
  · exact exists_1251 h0 h1 h2
  · exact exists_1252 h0 h1 h2
  · exact exists_1253 h0 h1 h2
  · exact exists_1254 h0 h1 h2
  · exact exists_1255 h0 h1 h2
  · exact exists_1256 h0 h1 h2
  · exact exists_1257 h0 h1 h2
  · exact exists_1258 h0 h1 h2
  · exact exists_1259 h0 h1 h2
  · exact exists_1260 h0 h1 h2
private theorem block_1261_1285 (core : ℕ) (hlo : 1261 ≤ core) (hhi : core ≤ 1285) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_1261 h0 h1 h2
  · exact exists_1262 h0 h1 h2
  · exact exists_1263 h0 h1 h2
  · exact exists_1264 h0 h1 h2
  · exact exists_1265 h0 h1 h2
  · exact exists_1266 h0 h1 h2
  · exact exists_1267 h0 h1 h2
  · exact exists_1268 h0 h1 h2
  · exact exists_1269 h0 h1 h2
  · exact exists_1270 h0 h1 h2
  · exact exists_1271 h0 h1 h2
  · exact exists_1272 h0 h1 h2
  · exact exists_1273 h0 h1 h2
  · exact exists_1274 h0 h1 h2
  · exact exists_1275 h0 h1 h2
  · exact exists_1276 h0 h1 h2
  · exact exists_1277 h0 h1 h2
  · exact exists_1278 h0 h1 h2
  · exact exists_1279 h0 h1 h2
  · exact exists_1280 h0 h1 h2
  · exact exists_1281 h0 h1 h2
  · exact exists_1282 h0 h1 h2
  · exact exists_1283 h0 h1 h2
  · exact exists_1284 h0 h1 h2
  · exact exists_1285 h0 h1 h2

private theorem of_range (core : ℕ) (hlo : 1136 ≤ core) (hN : core ≤ 1285) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  rcases Nat.lt_or_ge core 1161 with h1161 | h1161
  · exact block_1136_1160 core hlo (Nat.lt_succ_iff.mp h1161) h0 h1 h2
  rcases Nat.lt_or_ge core 1186 with h1186 | h1186
  · exact block_1161_1185 core h1161 (Nat.lt_succ_iff.mp h1186) h0 h1 h2
  rcases Nat.lt_or_ge core 1211 with h1211 | h1211
  · exact block_1186_1210 core h1186 (Nat.lt_succ_iff.mp h1211) h0 h1 h2
  rcases Nat.lt_or_ge core 1236 with h1236 | h1236
  · exact block_1211_1235 core h1211 (Nat.lt_succ_iff.mp h1236) h0 h1 h2
  rcases Nat.lt_or_ge core 1261 with h1261 | h1261
  · exact block_1236_1260 core h1236 (Nat.lt_succ_iff.mp h1261) h0 h1 h2
  exact block_1261_1285 core h1261 hN h0 h1 h2

def H1 : Prop := ∀ core : ℕ, 1135 < core → core ≤ 1285 → Odd core → Squarefree core → (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4) → ∃ x y z w : ℕ, P (4 * core) x y z w

def H2 : Prop := ∀ core : ℕ, 1285 < core → Odd core → Squarefree core → (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4) → ∃ x y z w : ℕ, P (4 * core) x y z w

theorem H1_holds : H1 := by
  intro core hlo hhi h0 h1 h2
  have hl : 1136 ≤ core := by omega
  exact of_range core hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 core hlo a0 a1 a2
  by_cases hle : core ≤ 1285
  · exact h1 core hlo hle a0 a1 a2
  · exact h2 core (by omega) a0 a1 a2

end OMA.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
