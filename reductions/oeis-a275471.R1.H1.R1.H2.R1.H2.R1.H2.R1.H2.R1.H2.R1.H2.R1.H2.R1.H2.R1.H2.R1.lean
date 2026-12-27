import OMAReductions.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275471.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at b = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1051 (hs : ¬ (∃ u v : ℕ, 1051 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1051 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1051 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 64, 31, by decide⟩ hb
private theorem exists_1052 (hs : ¬ (∃ u v : ℕ, 1052 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1052 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1052 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨34, 55, 31, by decide⟩ hb
private theorem exists_1053 (hs : ¬ (∃ u v : ℕ, 1053 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1053 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1053 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 27, by decide⟩ hs
private theorem exists_1054 (hs : ¬ (∃ u v : ℕ, 1054 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1054 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1054 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨36, 54, 15, by decide⟩ hb
private theorem exists_1055 (hs : ¬ (∃ u v : ℕ, 1055 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1055 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1055 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨28, 58, 49, by decide⟩ hb
private theorem exists_1056 (hs : ¬ (∃ u v : ℕ, 1056 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1056 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1056 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 61, 111, by decide⟩ hb
private theorem exists_1057 (hs : ¬ (∃ u v : ℕ, 1057 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1057 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1057 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨40, 51, 31, by decide⟩ hb
private theorem exists_1058 (hs : ¬ (∃ u v : ℕ, 1058 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1058 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1058 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨23, 23, by decide⟩ hs
private theorem exists_1059 (hs : ¬ (∃ u v : ℕ, 1059 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1059 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1059 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨46, 46, 15, by decide⟩ hb
private theorem exists_1060 (hs : ¬ (∃ u v : ℕ, 1060 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1060 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1060 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 32, by decide⟩ hs
private theorem exists_1061 (hs : ¬ (∃ u v : ℕ, 1061 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1061 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1061 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 31, by decide⟩ hs
private theorem exists_1062 (hs : ¬ (∃ u v : ℕ, 1062 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1062 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1062 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 62, 15, by decide⟩ hb
private theorem exists_1063 (hs : ¬ (∃ u v : ℕ, 1063 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1063 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1063 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 65, 31, by decide⟩ hb
private theorem exists_1064 (hs : ¬ (∃ u v : ℕ, 1064 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1064 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1064 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 65, 17, by decide⟩ hb
private theorem exists_1065 (hs : ¬ (∃ u v : ℕ, 1065 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1065 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1065 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 65, 33, by decide⟩ hb
private theorem exists_1066 (hs : ¬ (∃ u v : ℕ, 1066 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1066 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1066 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 29, by decide⟩ hs
private theorem exists_1067 (hs : ¬ (∃ u v : ℕ, 1067 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1067 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1067 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨30, 58, 15, by decide⟩ hb
private theorem exists_1068 (hs : ¬ (∃ u v : ℕ, 1068 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1068 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1068 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 65, 33, by decide⟩ hb
private theorem exists_1069 (hs : ¬ (∃ u v : ℕ, 1069 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1069 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1069 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 30, by decide⟩ hs
private theorem exists_1070 (hs : ¬ (∃ u v : ℕ, 1070 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1070 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1070 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨26, 60, 15, by decide⟩ hb
private theorem exists_1071 (hs : ¬ (∃ u v : ℕ, 1071 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1071 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1071 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨38, 53, 33, by decide⟩ hb
private theorem exists_1072 (hs : ¬ (∃ u v : ℕ, 1072 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1072 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1072 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨41, 51, 17, by decide⟩ hb
private theorem exists_1073 (hs : ¬ (∃ u v : ℕ, 1073 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1073 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1073 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 32, by decide⟩ hs
private theorem exists_1074 (hs : ¬ (∃ u v : ℕ, 1074 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1074 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1074 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 64, 15, by decide⟩ hb
private theorem exists_1075 (hs : ¬ (∃ u v : ℕ, 1075 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1075 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1075 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨32, 57, 31, by decide⟩ hb
private theorem exists_1076 (hs : ¬ (∃ u v : ℕ, 1076 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1076 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1076 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 26, by decide⟩ hs
private theorem exists_1077 (hs : ¬ (∃ u v : ℕ, 1077 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1077 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1077 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨40, 52, 15, by decide⟩ hb
private theorem exists_1078 (hs : ¬ (∃ u v : ℕ, 1078 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1078 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1078 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 65, 17, by decide⟩ hb
private theorem exists_1079 (hs : ¬ (∃ u v : ℕ, 1079 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1079 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1079 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 65, 31, by decide⟩ hb
private theorem exists_1080 (hs : ¬ (∃ u v : ℕ, 1080 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1080 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1080 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 63, 31, by decide⟩ hb
private theorem exists_1081 (hs : ¬ (∃ u v : ℕ, 1081 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1081 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1081 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨24, 61, 31, by decide⟩ hb
private theorem exists_1082 (hs : ¬ (∃ u v : ℕ, 1082 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1082 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1082 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 31, by decide⟩ hs
private theorem exists_1083 (hs : ¬ (∃ u v : ℕ, 1083 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1083 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1083 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨22, 62, 15, by decide⟩ hb
private theorem exists_1084 (hs : ¬ (∃ u v : ℕ, 1084 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1084 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1084 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨19, 63, 17, by decide⟩ hb
private theorem exists_1085 (hs : ¬ (∃ u v : ℕ, 1085 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1085 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1085 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 65, 47, by decide⟩ hb
private theorem exists_1086 (hs : ¬ (∃ u v : ℕ, 1086 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1086 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1086 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨33, 57, 17, by decide⟩ hb
private theorem exists_1087 (hs : ¬ (∃ u v : ℕ, 1087 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1087 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1087 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 64, 31, by decide⟩ hb
private theorem exists_1088 (hs : ¬ (∃ u v : ℕ, 1088 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1088 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1088 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 32, by decide⟩ hs
private theorem exists_1089 (hs : ¬ (∃ u v : ℕ, 1089 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1089 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1089 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 33, by decide⟩ hs
private theorem exists_1090 (hs : ¬ (∃ u v : ℕ, 1090 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1090 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1090 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 33, by decide⟩ hs
private theorem exists_1091 (hs : ¬ (∃ u v : ℕ, 1091 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1091 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1091 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 66, 15, by decide⟩ hb
private theorem exists_1092 (hs : ¬ (∃ u v : ℕ, 1092 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1092 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1092 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨44, 49, 33, by decide⟩ hb
private theorem exists_1093 (hs : ¬ (∃ u v : ℕ, 1093 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1093 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1093 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 33, by decide⟩ hs
private theorem exists_1094 (hs : ¬ (∃ u v : ℕ, 1094 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1094 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1094 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 66, 15, by decide⟩ hb
private theorem exists_1095 (hs : ¬ (∃ u v : ℕ, 1095 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1095 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1095 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨43, 50, 33, by decide⟩ hb
private theorem exists_1096 (hs : ¬ (∃ u v : ℕ, 1096 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1096 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1096 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 30, by decide⟩ hs
private theorem exists_1097 (hs : ¬ (∃ u v : ℕ, 1097 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1097 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1097 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 29, by decide⟩ hs
private theorem exists_1098 (hs : ¬ (∃ u v : ℕ, 1098 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1098 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1098 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 33, by decide⟩ hs
private theorem exists_1099 (hs : ¬ (∃ u v : ℕ, 1099 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1099 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1099 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 66, 15, by decide⟩ hb
private theorem exists_1100 (hs : ¬ (∃ u v : ℕ, 1100 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1100 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1100 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 65, 17, by decide⟩ hb
private theorem exists_1101 (hs : ¬ (∃ u v : ℕ, 1101 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1101 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1101 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨23, 62, 33, by decide⟩ hb
private theorem exists_1102 (hs : ¬ (∃ u v : ℕ, 1102 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1102 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1102 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 66, 31, by decide⟩ hb
private theorem exists_1103 (hs : ¬ (∃ u v : ℕ, 1103 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1103 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1103 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 64, 31, by decide⟩ hb
private theorem exists_1104 (hs : ¬ (∃ u v : ℕ, 1104 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1104 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1104 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨21, 63, 17, by decide⟩ hb
private theorem exists_1105 (hs : ¬ (∃ u v : ℕ, 1105 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1105 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1105 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 33, by decide⟩ hs
private theorem exists_1106 (hs : ¬ (∃ u v : ℕ, 1106 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1106 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1106 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 66, 15, by decide⟩ hb
private theorem exists_1107 (hs : ¬ (∃ u v : ℕ, 1107 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1107 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1107 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨26, 61, 33, by decide⟩ hb
private theorem exists_1108 (hs : ¬ (∃ u v : ℕ, 1108 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1108 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1108 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 28, by decide⟩ hs
private theorem exists_1109 (hs : ¬ (∃ u v : ℕ, 1109 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1109 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1109 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨22, 25, by decide⟩ hs
private theorem exists_1110 (hs : ¬ (∃ u v : ℕ, 1110 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1110 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1110 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨44, 50, 15, by decide⟩ hb
private theorem exists_1111 (hs : ¬ (∃ u v : ℕ, 1111 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1111 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1111 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 66, 49, by decide⟩ hb
private theorem exists_1112 (hs : ¬ (∃ u v : ℕ, 1112 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1112 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1112 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨31, 59, 17, by decide⟩ hb
private theorem exists_1113 (hs : ¬ (∃ u v : ℕ, 1113 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1113 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1113 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 65, 33, by decide⟩ hb
private theorem exists_1114 (hs : ¬ (∃ u v : ℕ, 1114 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1114 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1114 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 33, by decide⟩ hs
private theorem exists_1115 (hs : ¬ (∃ u v : ℕ, 1115 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1115 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1115 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 66, 15, by decide⟩ hb
private theorem exists_1116 (hs : ¬ (∃ u v : ℕ, 1116 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1116 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1116 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 66, 31, by decide⟩ hb
private theorem exists_1117 (hs : ¬ (∃ u v : ℕ, 1117 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1117 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1117 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨21, 26, by decide⟩ hs
private theorem exists_1118 (hs : ¬ (∃ u v : ℕ, 1118 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1118 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1118 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨42, 52, 15, by decide⟩ hb
private theorem exists_1119 (hs : ¬ (∃ u v : ℕ, 1119 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1119 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1119 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨21, 63, 47, by decide⟩ hb
private theorem exists_1120 (hs : ¬ (∃ u v : ℕ, 1120 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1120 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1120 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨35, 57, 17, by decide⟩ hb
private theorem exists_1121 (hs : ¬ (∃ u v : ℕ, 1121 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1121 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1121 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨19, 64, 31, by decide⟩ hb
private theorem exists_1122 (hs : ¬ (∃ u v : ℕ, 1122 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1122 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1122 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨19, 64, 33, by decide⟩ hb
private theorem exists_1123 (hs : ¬ (∃ u v : ℕ, 1123 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1123 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1123 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨45, 49, 47, by decide⟩ hb
private theorem exists_1124 (hs : ¬ (∃ u v : ℕ, 1124 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1124 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1124 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 32, by decide⟩ hs
private theorem exists_1125 (hs : ¬ (∃ u v : ℕ, 1125 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1125 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1125 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 33, by decide⟩ hs
private theorem exists_1126 (hs : ¬ (∃ u v : ℕ, 1126 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1126 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1126 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 66, 15, by decide⟩ hb
private theorem exists_1127 (hs : ¬ (∃ u v : ℕ, 1127 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1127 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1127 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 65, 31, by decide⟩ hb
private theorem exists_1128 (hs : ¬ (∃ u v : ℕ, 1128 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1128 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1128 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 65, 33, by decide⟩ hb
private theorem exists_1129 (hs : ¬ (∃ u v : ℕ, 1129 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1129 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1129 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 27, by decide⟩ hs
private theorem exists_1130 (hs : ¬ (∃ u v : ℕ, 1130 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1130 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1130 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 31, by decide⟩ hs
private theorem exists_1131 (hs : ¬ (∃ u v : ℕ, 1131 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1131 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1131 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨26, 62, 15, by decide⟩ hb
private theorem exists_1132 (hs : ¬ (∃ u v : ℕ, 1132 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1132 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1132 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 66, 49, by decide⟩ hb
private theorem exists_1133 (hs : ¬ (∃ u v : ℕ, 1133 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1133 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1133 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 67, 31, by decide⟩ hb
private theorem exists_1134 (hs : ¬ (∃ u v : ℕ, 1134 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1134 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1134 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 67, 33, by decide⟩ hb
private theorem exists_1135 (hs : ¬ (∃ u v : ℕ, 1135 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1135 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1135 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨47, 48, 31, by decide⟩ hb
private theorem exists_1136 (hs : ¬ (∃ u v : ℕ, 1136 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1136 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1136 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 67, 17, by decide⟩ hb
private theorem exists_1137 (hs : ¬ (∃ u v : ℕ, 1137 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1137 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1137 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨46, 49, 33, by decide⟩ hb
private theorem exists_1138 (hs : ¬ (∃ u v : ℕ, 1138 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1138 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1138 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 33, by decide⟩ hs
private theorem exists_1139 (hs : ¬ (∃ u v : ℕ, 1139 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1139 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1139 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 66, 15, by decide⟩ hb
private theorem exists_1140 (hs : ¬ (∃ u v : ℕ, 1140 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1140 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1140 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨37, 53, 111, by decide⟩ hb
private theorem exists_1141 (hs : ¬ (∃ u v : ℕ, 1141 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1141 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1141 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨21, 64, 31, by decide⟩ hb
private theorem exists_1142 (hs : ¬ (∃ u v : ℕ, 1142 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1142 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1142 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨29, 61, 17, by decide⟩ hb
private theorem exists_1143 (hs : ¬ (∃ u v : ℕ, 1143 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1143 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1143 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨24, 63, 31, by decide⟩ hb
private theorem exists_1144 (hs : ¬ (∃ u v : ℕ, 1144 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1144 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1144 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 67, 17, by decide⟩ hb
private theorem exists_1145 (hs : ¬ (∃ u v : ℕ, 1145 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1145 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1145 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 32, by decide⟩ hs
private theorem exists_1146 (hs : ¬ (∃ u v : ℕ, 1146 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1146 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1146 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨22, 64, 15, by decide⟩ hb
private theorem exists_1147 (hs : ¬ (∃ u v : ℕ, 1147 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1147 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1147 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨31, 60, 31, by decide⟩ hb
private theorem exists_1148 (hs : ¬ (∃ u v : ℕ, 1148 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1148 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1148 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨19, 65, 17, by decide⟩ hb
private theorem exists_1149 (hs : ¬ (∃ u v : ℕ, 1149 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1149 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1149 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 65, 81, by decide⟩ hb
private theorem exists_1150 (hs : ¬ (∃ u v : ℕ, 1150 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1150 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1150 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨25, 63, 17, by decide⟩ hb
private theorem exists_1151 (hs : ¬ (∃ u v : ℕ, 1151 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1151 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1151 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨27, 62, 33, by decide⟩ hb
private theorem exists_1152 (hs : ¬ (∃ u v : ℕ, 1152 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1152 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1152 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨24, 24, by decide⟩ hs
private theorem exists_1153 (hs : ¬ (∃ u v : ℕ, 1153 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1153 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1153 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 33, by decide⟩ hs
private theorem exists_1154 (hs : ¬ (∃ u v : ℕ, 1154 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1154 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1154 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨23, 25, by decide⟩ hs
private theorem exists_1155 (hs : ¬ (∃ u v : ℕ, 1155 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1155 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1155 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨46, 50, 15, by decide⟩ hb
private theorem exists_1156 (hs : ¬ (∃ u v : ℕ, 1156 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1156 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1156 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 34, by decide⟩ hs
private theorem exists_1157 (hs : ¬ (∃ u v : ℕ, 1157 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1157 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1157 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 34, by decide⟩ hs
private theorem exists_1158 (hs : ¬ (∃ u v : ℕ, 1158 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1158 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1158 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 68, 15, by decide⟩ hb
private theorem exists_1159 (hs : ¬ (∃ u v : ℕ, 1159 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1159 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1159 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 67, 47, by decide⟩ hb
private theorem exists_1160 (hs : ¬ (∃ u v : ℕ, 1160 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1160 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1160 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 34, by decide⟩ hs
private theorem exists_1161 (hs : ¬ (∃ u v : ℕ, 1161 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1161 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1161 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 68, 15, by decide⟩ hb
private theorem exists_1162 (hs : ¬ (∃ u v : ℕ, 1162 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1162 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1162 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨30, 61, 31, by decide⟩ hb
private theorem exists_1163 (hs : ¬ (∃ u v : ℕ, 1163 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1163 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1163 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 68, 31, by decide⟩ hb
private theorem exists_1164 (hs : ¬ (∃ u v : ℕ, 1164 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1164 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1164 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 68, 33, by decide⟩ hb
private theorem exists_1165 (hs : ¬ (∃ u v : ℕ, 1165 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1165 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1165 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 34, by decide⟩ hs
private theorem exists_1166 (hs : ¬ (∃ u v : ℕ, 1166 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1166 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1166 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 68, 15, by decide⟩ hb
private theorem exists_1167 (hs : ¬ (∃ u v : ℕ, 1167 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1167 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1167 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨34, 59, 33, by decide⟩ hb
private theorem exists_1168 (hs : ¬ (∃ u v : ℕ, 1168 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1168 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1168 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 32, by decide⟩ hs
private theorem exists_1169 (hs : ¬ (∃ u v : ℕ, 1169 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1169 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1169 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨24, 64, 15, by decide⟩ hb
private theorem exists_1170 (hs : ¬ (∃ u v : ℕ, 1170 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1170 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1170 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 33, by decide⟩ hs
private theorem exists_1171 (hs : ¬ (∃ u v : ℕ, 1171 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1171 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1171 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 66, 15, by decide⟩ hb
private theorem exists_1172 (hs : ¬ (∃ u v : ℕ, 1172 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1172 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1172 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 34, by decide⟩ hs
private theorem exists_1173 (hs : ¬ (∃ u v : ℕ, 1173 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1173 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1173 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 68, 15, by decide⟩ hb
private theorem exists_1174 (hs : ¬ (∃ u v : ℕ, 1174 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1174 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1174 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 68, 49, by decide⟩ hb
private theorem exists_1175 (hs : ¬ (∃ u v : ℕ, 1175 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1175 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1175 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 68, 31, by decide⟩ hb
private theorem exists_1176 (hs : ¬ (∃ u v : ℕ, 1176 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1176 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1176 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨27, 63, 17, by decide⟩ hb
private theorem exists_1177 (hs : ¬ (∃ u v : ℕ, 1177 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1177 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1177 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨40, 54, 79, by decide⟩ hb
private theorem exists_1178 (hs : ¬ (∃ u v : ℕ, 1178 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1178 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1178 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨35, 59, 17, by decide⟩ hb
private theorem exists_1179 (hs : ¬ (∃ u v : ℕ, 1179 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1179 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1179 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨33, 60, 31, by decide⟩ hb
private theorem exists_1180 (hs : ¬ (∃ u v : ℕ, 1180 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1180 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1180 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 67, 17, by decide⟩ hb
private theorem exists_1181 (hs : ¬ (∃ u v : ℕ, 1181 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1181 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1181 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 34, by decide⟩ hs
private theorem exists_1182 (hs : ¬ (∃ u v : ℕ, 1182 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1182 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1182 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 68, 15, by decide⟩ hb
private theorem exists_1183 (hs : ¬ (∃ u v : ℕ, 1183 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1183 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1183 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 68, 31, by decide⟩ hb
private theorem exists_1184 (hs : ¬ (∃ u v : ℕ, 1184 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1184 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1184 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 28, by decide⟩ hs
private theorem exists_1185 (hs : ¬ (∃ u v : ℕ, 1185 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1185 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1185 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨40, 56, 15, by decide⟩ hb
private theorem exists_1186 (hs : ¬ (∃ u v : ℕ, 1186 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1186 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1186 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 31, by decide⟩ hs
private theorem exists_1187 (hs : ¬ (∃ u v : ℕ, 1187 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1187 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1187 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨30, 62, 15, by decide⟩ hb
private theorem exists_1188 (hs : ¬ (∃ u v : ℕ, 1188 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1188 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1188 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨25, 64, 33, by decide⟩ hb
private theorem exists_1189 (hs : ¬ (∃ u v : ℕ, 1189 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1189 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1189 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 33, by decide⟩ hs
private theorem exists_1190 (hs : ¬ (∃ u v : ℕ, 1190 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1190 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1190 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 66, 15, by decide⟩ hb
private theorem exists_1191 (hs : ¬ (∃ u v : ℕ, 1191 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1191 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1191 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨37, 58, 33, by decide⟩ hb
private theorem exists_1192 (hs : ¬ (∃ u v : ℕ, 1192 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1192 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1192 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 34, by decide⟩ hs
private theorem exists_1193 (hs : ¬ (∃ u v : ℕ, 1193 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1193 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1193 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 32, by decide⟩ hs
private theorem exists_1194 (hs : ¬ (∃ u v : ℕ, 1194 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1194 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1194 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨26, 64, 15, by decide⟩ hb
private theorem exists_1195 (hs : ¬ (∃ u v : ℕ, 1195 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1195 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1195 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨28, 63, 31, by decide⟩ hb
private theorem exists_1196 (hs : ¬ (∃ u v : ℕ, 1196 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1196 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1196 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 67, 17, by decide⟩ hb
private theorem exists_1197 (hs : ¬ (∃ u v : ℕ, 1197 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1197 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1197 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 69, 31, by decide⟩ hb
private theorem exists_1198 (hs : ¬ (∃ u v : ℕ, 1198 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1198 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1198 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 69, 17, by decide⟩ hb
private theorem exists_1199 (hs : ¬ (∃ u v : ℕ, 1199 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1199 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1199 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 69, 33, by decide⟩ hb
private theorem exists_1200 (hs : ¬ (∃ u v : ℕ, 1200 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1200 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 1200 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨48, 48, 79, by decide⟩ hb

private theorem block_1051_1075 (b : ℕ) (hlo : 1051 ≤ b) (hhi : b ≤ 1075) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_1051 h0 h1
  · exact exists_1052 h0 h1
  · exact exists_1053 h0 h1
  · exact exists_1054 h0 h1
  · exact exists_1055 h0 h1
  · exact exists_1056 h0 h1
  · exact exists_1057 h0 h1
  · exact exists_1058 h0 h1
  · exact exists_1059 h0 h1
  · exact exists_1060 h0 h1
  · exact exists_1061 h0 h1
  · exact exists_1062 h0 h1
  · exact exists_1063 h0 h1
  · exact exists_1064 h0 h1
  · exact exists_1065 h0 h1
  · exact exists_1066 h0 h1
  · exact exists_1067 h0 h1
  · exact exists_1068 h0 h1
  · exact exists_1069 h0 h1
  · exact exists_1070 h0 h1
  · exact exists_1071 h0 h1
  · exact exists_1072 h0 h1
  · exact exists_1073 h0 h1
  · exact exists_1074 h0 h1
  · exact exists_1075 h0 h1
private theorem block_1076_1100 (b : ℕ) (hlo : 1076 ≤ b) (hhi : b ≤ 1100) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_1076 h0 h1
  · exact exists_1077 h0 h1
  · exact exists_1078 h0 h1
  · exact exists_1079 h0 h1
  · exact exists_1080 h0 h1
  · exact exists_1081 h0 h1
  · exact exists_1082 h0 h1
  · exact exists_1083 h0 h1
  · exact exists_1084 h0 h1
  · exact exists_1085 h0 h1
  · exact exists_1086 h0 h1
  · exact exists_1087 h0 h1
  · exact exists_1088 h0 h1
  · exact exists_1089 h0 h1
  · exact exists_1090 h0 h1
  · exact exists_1091 h0 h1
  · exact exists_1092 h0 h1
  · exact exists_1093 h0 h1
  · exact exists_1094 h0 h1
  · exact exists_1095 h0 h1
  · exact exists_1096 h0 h1
  · exact exists_1097 h0 h1
  · exact exists_1098 h0 h1
  · exact exists_1099 h0 h1
  · exact exists_1100 h0 h1
private theorem block_1101_1125 (b : ℕ) (hlo : 1101 ≤ b) (hhi : b ≤ 1125) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_1101 h0 h1
  · exact exists_1102 h0 h1
  · exact exists_1103 h0 h1
  · exact exists_1104 h0 h1
  · exact exists_1105 h0 h1
  · exact exists_1106 h0 h1
  · exact exists_1107 h0 h1
  · exact exists_1108 h0 h1
  · exact exists_1109 h0 h1
  · exact exists_1110 h0 h1
  · exact exists_1111 h0 h1
  · exact exists_1112 h0 h1
  · exact exists_1113 h0 h1
  · exact exists_1114 h0 h1
  · exact exists_1115 h0 h1
  · exact exists_1116 h0 h1
  · exact exists_1117 h0 h1
  · exact exists_1118 h0 h1
  · exact exists_1119 h0 h1
  · exact exists_1120 h0 h1
  · exact exists_1121 h0 h1
  · exact exists_1122 h0 h1
  · exact exists_1123 h0 h1
  · exact exists_1124 h0 h1
  · exact exists_1125 h0 h1
private theorem block_1126_1150 (b : ℕ) (hlo : 1126 ≤ b) (hhi : b ≤ 1150) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_1126 h0 h1
  · exact exists_1127 h0 h1
  · exact exists_1128 h0 h1
  · exact exists_1129 h0 h1
  · exact exists_1130 h0 h1
  · exact exists_1131 h0 h1
  · exact exists_1132 h0 h1
  · exact exists_1133 h0 h1
  · exact exists_1134 h0 h1
  · exact exists_1135 h0 h1
  · exact exists_1136 h0 h1
  · exact exists_1137 h0 h1
  · exact exists_1138 h0 h1
  · exact exists_1139 h0 h1
  · exact exists_1140 h0 h1
  · exact exists_1141 h0 h1
  · exact exists_1142 h0 h1
  · exact exists_1143 h0 h1
  · exact exists_1144 h0 h1
  · exact exists_1145 h0 h1
  · exact exists_1146 h0 h1
  · exact exists_1147 h0 h1
  · exact exists_1148 h0 h1
  · exact exists_1149 h0 h1
  · exact exists_1150 h0 h1
private theorem block_1151_1175 (b : ℕ) (hlo : 1151 ≤ b) (hhi : b ≤ 1175) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_1151 h0 h1
  · exact exists_1152 h0 h1
  · exact exists_1153 h0 h1
  · exact exists_1154 h0 h1
  · exact exists_1155 h0 h1
  · exact exists_1156 h0 h1
  · exact exists_1157 h0 h1
  · exact exists_1158 h0 h1
  · exact exists_1159 h0 h1
  · exact exists_1160 h0 h1
  · exact exists_1161 h0 h1
  · exact exists_1162 h0 h1
  · exact exists_1163 h0 h1
  · exact exists_1164 h0 h1
  · exact exists_1165 h0 h1
  · exact exists_1166 h0 h1
  · exact exists_1167 h0 h1
  · exact exists_1168 h0 h1
  · exact exists_1169 h0 h1
  · exact exists_1170 h0 h1
  · exact exists_1171 h0 h1
  · exact exists_1172 h0 h1
  · exact exists_1173 h0 h1
  · exact exists_1174 h0 h1
  · exact exists_1175 h0 h1
private theorem block_1176_1200 (b : ℕ) (hlo : 1176 ≤ b) (hhi : b ≤ 1200) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_1176 h0 h1
  · exact exists_1177 h0 h1
  · exact exists_1178 h0 h1
  · exact exists_1179 h0 h1
  · exact exists_1180 h0 h1
  · exact exists_1181 h0 h1
  · exact exists_1182 h0 h1
  · exact exists_1183 h0 h1
  · exact exists_1184 h0 h1
  · exact exists_1185 h0 h1
  · exact exists_1186 h0 h1
  · exact exists_1187 h0 h1
  · exact exists_1188 h0 h1
  · exact exists_1189 h0 h1
  · exact exists_1190 h0 h1
  · exact exists_1191 h0 h1
  · exact exists_1192 h0 h1
  · exact exists_1193 h0 h1
  · exact exists_1194 h0 h1
  · exact exists_1195 h0 h1
  · exact exists_1196 h0 h1
  · exact exists_1197 h0 h1
  · exact exists_1198 h0 h1
  · exact exists_1199 h0 h1
  · exact exists_1200 h0 h1

private theorem of_range (b : ℕ) (hlo : 1051 ≤ b) (hN : b ≤ 1200) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  rcases Nat.lt_or_ge b 1076 with h1076 | h1076
  · exact block_1051_1075 b hlo (Nat.lt_succ_iff.mp h1076) h0 h1
  rcases Nat.lt_or_ge b 1101 with h1101 | h1101
  · exact block_1076_1100 b h1076 (Nat.lt_succ_iff.mp h1101) h0 h1
  rcases Nat.lt_or_ge b 1126 with h1126 | h1126
  · exact block_1101_1125 b h1101 (Nat.lt_succ_iff.mp h1126) h0 h1
  rcases Nat.lt_or_ge b 1151 with h1151 | h1151
  · exact block_1126_1150 b h1126 (Nat.lt_succ_iff.mp h1151) h0 h1
  rcases Nat.lt_or_ge b 1176 with h1176 | h1176
  · exact block_1151_1175 b h1151 (Nat.lt_succ_iff.mp h1176) h0 h1
  exact block_1176_1200 b h1176 hN h0 h1

def H1 : Prop := ∀ b : ℕ, 1050 < b → b ≤ 1200 → ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2) → ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2)) → ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2))

def H2 : Prop := ∀ b : ℕ, 1200 < b → ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2) → ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2)) → ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2))

theorem H1_holds : H1 := by
  intro b hlo hhi h0 h1
  have hl : 1051 ≤ b := by omega
  exact of_range b hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 b hlo a0 a1
  by_cases hle : b ≤ 1200
  · exact h1 b hlo hle a0 a1
  · exact h2 b (by omega) a0 a1

end OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
